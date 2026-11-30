#!/usr/bin/env python3
"""deskjson.py [--fresh] [--ttl SECONDS] [--find ID] [--quiet]: the one cached copy of the desk's public gaps.json
(https://data.pequalnp.com/data/desk/gaps.json, about 13.6 MB of JSON served gzip with ETag and Last-Modified).
Every consumer uses this module; nobody downloads the file itself.

  - one file for the whole host ($PNP_RUN/cache/gaps.json), one request at a time (flock), so two parallel callers
    cause one download and the others wait for it;
  - a conditional GET (If-None-Match, If-Modified-Since): an unchanged list answers 304 and moves no bytes, and the
    file's mtime is set to the time the desk confirmed it, so it is "fresh" without being re-downloaded;
  - --compressed: the transfer is about 1.6 MB instead of 10.5 MB, and curl decompresses it;
  - TTL 600 s (the desk sends max-age=30; the list is a posted-units list, not a state the desk acts on), --fresh to
    ask anyway, --ttl to override for one call;
  - downloaded to a temporary file, checked to be a JSON object with a non-empty gaps list, then moved into place
    (os.replace): a truncated or error-page answer never replaces a good file, and a failed GET keeps what is there;
  - --find ID: print the path and exit 0 only if that step is in the list; if it is missing, refresh once (cheap: 304
    when the list really is unchanged) and look again, so a step missing from a stale copy is not read as withdrawn.

Python callers: import deskjson; path(fresh=False), load(), gaps(), gap(id), age().
Printed last line is the path; notes go to stderr (--quiet drops them).
PNP_GAPS_URL exists only for the offline tests, like PNP_DESK in tools/pnp.sh: only a loopback address is taken, so
an exported variable can never send a request to another host.
"""
import fcntl, json, os, re, subprocess, sys, time

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools')]
from pnp_config import RUN

URL = 'https://data.pequalnp.com/data/desk/gaps.json'
DEFAULT_TTL = 600          # seconds a copy stays good without asking the desk
DIR = RUN + '/cache'       # the path $PNP_TOOLS/localcheck.sh and the t2 jobs already shared
PATH = DIR + '/gaps.json'
META = DIR + '/gaps.meta.json'
LOCK = DIR + '/gaps.lock'
QUIET = False


def url():
    u = os.environ.get('PNP_GAPS_URL') or URL
    if u != URL and not re.match(r'^http://127\.0\.0\.1:[0-9]{1,5}/', u):
        sys.exit('PNP_GAPS_URL is set but is not a loopback test address (http://127.0.0.1:<port>); refusing')
    return u


def age():
    """seconds since the desk last confirmed the cached list, or None when there is no copy."""
    try:
        return max(0.0, time.time() - os.path.getmtime(PATH))
    except OSError:
        return None


def _note(*a):
    if not QUIET:
        print('deskjson:', *a, file=sys.stderr, flush=True)


def _meta():
    try:
        d = json.load(open(META))
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def _put_meta(**kw):
    d = _meta()
    d.update(kw, url=url())
    tmp = META + '.tmp.' + str(os.getpid())
    try:
        json.dump(d, open(tmp, 'w'))
        os.replace(tmp, META)
    except OSError:
        pass


def _valid(p):
    """a usable copy: a JSON object with a gaps list (an error page, a proxy notice or half a file is not one). An
    empty list is accepted: if the desk ever posts nothing, that is its answer and not a reason to keep an old list."""
    try:
        d = json.load(open(p, encoding='utf-8'))
    except (OSError, ValueError):
        return False
    return isinstance(d, dict) and isinstance(d.get('gaps'), list)


def _fetch():
    """one conditional GET; returns '304', '200' or an error string. Caller holds the lock."""
    os.makedirs(DIR, exist_ok=True)
    m = _meta()
    tmp = PATH + '.tmp.' + str(os.getpid())
    head = tmp + '.head'
    proto = '=https' if url() == URL else '=http'      # only the loopback test URL may be plain http
    cmd = ['curl', '-sS', '--proto', proto, '--compressed', '-m', '180', '-D', head, '-o', tmp, '-w', '%{http_code}']
    for k, h in (('etag', 'If-None-Match'), ('last_modified', 'If-Modified-Since')):
        if m.get(k) and m.get('url', url()) == url():
            cmd += ['-H', '%s: %s' % (h, m[k])]
    r = subprocess.run(cmd + [url()], capture_output=True, text=True)
    code = (r.stdout or '').strip()[-3:]
    try:
        if r.returncode != 0 or code not in ('200', '304'):
            return 'curl rc %d, HTTP %s: %s' % (r.returncode, code or '?', (r.stderr or '').strip()[:200])
        if code == '304':
            if not os.path.exists(PATH):       # its ETag is ours but the file is gone: only a new GET can help
                return 'the desk answered 304, so the copy here is current, but there is no file at ' + PATH
            os.utime(PATH)                     # confirmed current: the TTL runs from now, nothing was transferred
            _put_meta(validated=int(time.time()))
            return '304'
        if not _valid(tmp):
            return 'the answer is not a gaps.json object; kept the copy already here'
        hd = {}
        for line in open(head, encoding='utf-8', errors='replace'):
            k, sep, v = line.partition(':')
            if sep:
                hd[k.strip().lower()] = v.strip()
        os.replace(tmp, PATH)                  # atomic: a reader sees either the old file or the whole new one
        _put_meta(etag=hd.get('etag'), last_modified=hd.get('last-modified'),
                  validated=int(time.time()), bytes=os.path.getsize(PATH))
        return '200'
    finally:
        for p in (tmp, head):
            try:
                os.remove(p)
            except OSError:
                pass


def _refresh(ttl):
    """make the copy good for ttl seconds if it is not already; every caller passes through the same lock."""
    if age() is not None and age() <= ttl:
        return PATH
    os.makedirs(DIR, exist_ok=True)
    with open(LOCK, 'w') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        if age() is None or age() > ttl:        # another caller may have refreshed it while we waited
            why = _fetch()
            if why == '304':
                _note('unchanged (304), the copy here is current')
            elif why == '200':
                _note('downloaded %d bytes' % os.path.getsize(PATH))
            elif os.path.exists(PATH) and _valid(PATH):
                _note(why + '; using the copy here, %d s old' % (age() or 0))
            else:
                raise SystemExit('deskjson: no usable gaps.json: ' + why)
    return PATH


def path(fresh=False, ttl=None):
    """the local gaps.json, refreshed when it is older than ttl (default 600 s) or fresh=True. Raises SystemExit
    when neither the desk nor an earlier copy can supply one."""
    return _refresh(-1 if fresh else (DEFAULT_TTL if ttl is None else int(ttl)))


def load(fresh=False, ttl=None):
    return json.load(open(path(fresh=fresh, ttl=ttl), encoding='utf-8'))


def gaps(fresh=False, ttl=None):
    return load(fresh=fresh, ttl=ttl).get('gaps') or []


def gap(gid, fresh=False):
    """the posted step with this id, or None. A step missing from the copy here triggers one forced refresh, so a
    slightly stale list never reads as 'withdrawn'."""
    for f in ((True,) if fresh else (False, True)):
        g = next((x for x in gaps(fresh=f) if x.get('id') == gid), None)
        if g is not None:
            return g
    return None


def main(argv):
    global QUIET
    fresh, ttl, find = False, None, None
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == '--fresh':
            fresh = True
        elif a == '--quiet':
            QUIET = True
        elif a in ('--ttl', '--find') and i + 1 < len(argv):
            i += 1
            if a == '--ttl':
                ttl = int(argv[i])
            else:
                find = argv[i]
        elif a in ('-h', '--help'):
            print(__doc__.strip())
            return 0
        else:
            print('usage: deskjson.py [--fresh] [--ttl SECONDS] [--find ID] [--quiet]', file=sys.stderr)
            return 2
        i += 1
    p = path(fresh=fresh, ttl=ttl)
    if find is not None:
        if gap(find, fresh=fresh) is None:
            _note('%s is not in the posted list' % find)
            print(p)
            return 1
    print(p)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
