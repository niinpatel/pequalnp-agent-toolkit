#!/usr/bin/env python3
"""Scan Table-2 family steps (pr_open 0 in gaps.json; gaps.json refreshed when older than MAXAGE s, default 1200)
for their desk state, newest id first, one desk request per 2.2 s (deskget.sh).
Usage: t2scan.py [--forever END_HHMM] [--no-desk]
  once: prints 'id state reason' lines and a last line 'OPEN: ...'
  --forever: repeats passes until END (UTC HHMM), appending 'epoch id state reason since prs' to scratch/t2/scan.txt;
             steps seen settled (pr_open, checked, closed, withdrawn) or listed in tried.txt are not asked again."""
import sys, os, re, json, time, subprocess
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN as P; G = P + '/cache/gaps.json'; D = P + '/scratch/t2'
HERE = os.path.dirname(os.path.abspath(__file__))
age = int(os.environ.get('MAXAGE', '180'))
pat = re.compile(r'^Table \d+: (for the monotone six-input f|six-input monotone f symmetric)')
def cands():
    if not os.path.exists(G) or time.time() - os.path.getmtime(G) > age:
        tmp = G + '.t2tmp'
        if subprocess.run(['curl', '-sSf', '--proto', '=https', '-m', '60', '-o', tmp,
                           'https://data.pequalnp.com/data/desk/gaps.json']).returncode == 0: os.replace(tmp, G)
    fam = [g['id'] for g in json.load(open(G))['gaps'] if pat.match(g.get('title', '')) and g.get('pr_open', 0) == 0]
    return sorted(fam, key=lambda i: -int(i.split('-')[-1]))
def ask(i):
    r = subprocess.run([HERE + '/deskget.sh', i], capture_output=True, text=True)
    return (r.stdout.split() + ['error', '-', '-', '-'])[:4]
if '--forever' in sys.argv:
    end = sys.argv[sys.argv.index('--forever') + 1]
    settled = set()
    if os.path.exists(D + '/scan.txt'):
        for l in open(D + '/scan.txt'):
            w = l.split()
            if len(w) >= 3 and w[2] in ('pr_open', 'checked', 'closed', 'withdrawn'): settled.add(w[1])
    while time.strftime('%H%M', time.gmtime()) < end:
        tried = set(open(D + '/tried.txt').read().split()) if os.path.exists(D + '/tried.txt') else set()
        todo = [i for i in cands() if i not in settled and i not in tried]
        with open(D + '/scan.txt', 'a') as f: f.write('%d PASS %d\n' % (time.time(), len(todo)))
        tp = time.time()
        if not todo: time.sleep(60)
        for i in todo:
            if time.strftime('%H%M', time.gmtime()) >= end: break
            if os.path.exists(D + '/tried.txt') and i in open(D + '/tried.txt').read().split(): continue
            s, why, since, prs = ask(i)
            if s in ('pr_open', 'checked', 'closed', 'withdrawn') or prs != '-': settled.add(i)
            with open(D + '/scan.txt', 'a') as f: f.write('%d %s %s %s %s %s\n' % (time.time(), i, s, why, since, prs))
            if time.time() - os.path.getmtime(G) > age: break  # refresh the list
        time.sleep(max(0, 45 - (time.time() - tp)))
    sys.exit(0)
op = []
c = cands(); print('family steps with pr_open 0:', len(c), flush=True)
for i in c:
    if '--no-desk' in sys.argv: print(i); continue
    s, why, since, prs = ask(i); print(i, s, why, since, prs, flush=True)
    if s == 'open': op.append(i)
print('OPEN:', ' '.join(op))
