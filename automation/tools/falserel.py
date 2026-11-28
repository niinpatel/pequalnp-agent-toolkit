#!/usr/bin/env python3
"""falserel.py END_HHMM: every 10 min until END (UTC), for each family-A step (6-input, 9 gates, one-input NOT)
proved UNSAT by nprobe.py (probe2.txt and nprobe/run.log), when the desk says it is open: GET /desk/next?gap=<id>
(no have=proof: we do not have a proof). If the desk hands over that step, release it at once with reason
statement_seems_false. If it hands over a different step, release that one with reason other and STOP (the desk
does not honour gap= without have=proof; at most one stray lease). Serialised with lease.sh/release.sh (desk.lock)
and nrun.sh sends (send.lock). Log: scratch/nprobe/falserel.log; also actions.log."""
import json, os, re, subprocess, sys, time, fcntl, urllib.parse
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN as P, GH_USER; N = P + '/scratch/nprobe'; DESK = 'https://pequalnp.com/desk'
END = sys.argv[1]; HANDLE = GH_USER; done = set()
if not HANDLE: sys.exit('GitHub handle unknown: set PNP_GH_USER (or give the clone an origin remote on github.com)')
def log(m):
    t = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    open(N + '/falserel.log', 'a').write(f'{t} {m}\n')
def curl(*a):
    r = subprocess.run(['curl', '--proto', '=https', '-sS', '-m', '20', *a], capture_output=True, text=True)
    return r.stdout
def false_ids():
    ids = set()
    for f in (N + '/probe2.txt', N + '/run.log'):
        if os.path.exists(f):
            for l in open(f):
                m = re.search(r'(L-meta-160(8[4-9]|9[0-3])) A k 9 UNSAT', l)
                if m: ids.add(m.group(1))
    return sorted(ids - done)
while time.strftime('%H%M', time.gmtime()) < END:
    for gid in false_ids():
        st = subprocess.run([P + '/scratch/tools/deskget.sh', gid], capture_output=True, text=True).stdout.split()
        if not st or st[0] != 'open': continue
        L1 = open(P + '/scratch/t2/send.lock', 'w'); fcntl.flock(L1, fcntl.LOCK_EX)
        L2 = open(P + '/desk.lock', 'w'); fcntl.flock(L2, fcntl.LOCK_EX)
        try:
            ans = curl('-G', DESK + '/next', '--data-urlencode', 'handle=' + HANDLE, '--data-urlencode', 'gap=' + gid)
            try: d = json.loads(ans)
            except Exception: log(f'{gid} next: unreadable answer {ans[:200]!r}'); continue
            g = (d.get('gap') or {}).get('id'); lid = (d.get('lease') or {}).get('id')
            if not g or not lid: log(f'{gid} next: no lease ({ans[:200]!r})'); continue
            if not re.fullmatch(r'[A-Za-z0-9-]{1,64}', lid): log('odd lease id; stop'); sys.exit(1)
            reason = 'statement_seems_false' if g == gid else 'other'
            rr = curl('-X', 'POST', f'{DESK}/release?lease={lid}&reason={reason}')
            open(P + '/actions.log', 'a').write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} RELEASE {g} {reason} (falserel)\n")
            log(f'{gid}: desk gave {g}; released {reason}: {rr[:200]!r}')
            if g != gid: log('desk does not honour gap= without have=proof; STOP'); sys.exit(0)
            done.add(gid)
        finally:
            L2.close(); L1.close()
    time.sleep(600)
log('end')
