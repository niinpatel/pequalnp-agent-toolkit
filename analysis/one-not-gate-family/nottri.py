#!/usr/bin/env python3
"""nottri.py <gap id> [--dp-only] -- triage a held "one NOT gate" unit in one command.

Reads $PNP_RUN/pequalnp-proofs/.pnp/<id>.json (data only, no desk traffic), pulls the graph's edge list out of the
posted statement, and runs biclique_dp.py on it, so the exact biclique-DNF size and a verified circuit come back in
about half a minute for graphs with up to ~20 edges.

Why it exists: every unit of this family is a statement about AND/OR/NOT circuits on a small graph, and the useful
number is the monotone optimum -- a refute needs a one-NOT circuit *strictly* under it, and the positive twin needs
"one NOT never wins", which is the same lower bound.  See README.md.
"""
import json, os, re, subprocess, sys

# Paths come from the $PNP_* constants (automation/tools/pnp_config.sh); the fallbacks below are only a guess for a
# single-directory setup, so export PNP_RUN / PNP_CLONE (or source pnp_config.sh) when yours differ.
ROOT = os.environ.get('PNP_RUN') or os.path.expanduser('~/pequalnp-agent-toolkit')
CLONE = os.environ.get('PNP_CLONE') or os.path.join(ROOT, 'pequalnp-proofs')
HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    if len(sys.argv) < 2:
        print(__doc__); return 2
    gid = sys.argv[1]
    path = os.path.join(CLONE, '.pnp', gid + '.json')
    if not os.path.exists(path):
        print('no gap file at', path, '- lease the unit first'); return 1
    g = json.load(open(path))
    g = g.get('gap', g)
    stmt = g.get('statement') or ''
    lists = re.findall(r'\[([0-9,\s]+)\]', stmt)
    if not lists:
        print('statement has no integer list; is it really a graph unit?'); return 1
    raw = max(lists, key=lambda l: len([x for x in l.split(',') if x.strip()]))
    ep = [int(x) for x in raw.split(',') if x.strip()]
    edges = {(min(ep[2*i], ep[2*i+1]), max(ep[2*i], ep[2*i+1])) for i in range(len(ep)//2)}
    verts = 1 + max(max(e) for e in edges)
    print('%s: title %s' % (gid, (g.get('title') or '')[:110]))
    print('%s: %d vertices, %d distinct edges' % (gid, verts, len(edges)))
    dp = os.path.join(HERE, 'biclique_dp.py')
    out = subprocess.run([sys.executable, '-u', dp, ','.join(map(str, ep))],
                         capture_output=True, text=True, timeout=1800)
    print((out.stdout or out.stderr).strip())
    return 0

if __name__ == '__main__':
    sys.exit(main())
