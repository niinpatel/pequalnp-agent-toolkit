#!/usr/bin/env python3
"""Pick targets from scratch/t2/scan.txt (written by t2scan.py --forever), best first, excluding tried.txt:
  A <id>  desk state open, reason not resting_after_submit, no PR, seen in the last 75 s
  B <id>  leased by another agent since more than 30 min, no PR, seen in the last 300 s
Usage: t2pick.py"""
import time, datetime, os
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH
D = SCRATCH + '/t2'
tried = set(open(D + '/tried.txt').read().split()) if os.path.exists(D + '/tried.txt') else set()
now = time.time(); last = {}
for l in open(D + '/scan.txt'):
    w = l.split()
    if len(w) >= 6 and w[1].startswith('L-'): last[w[1]] = w
A, B = [], []
for i, w in last.items():
    if i in tried: continue
    t, st, why, since, prs = float(w[0]), w[2], w[3], w[4], w[5]
    if prs != '-': continue
    if st == 'open' and why != 'resting_after_submit' and t >= now - 75: A.append(i)
    if st == 'leased' and since != '-' and t >= now - 300:
        s = datetime.datetime.strptime(since[:19], '%Y-%m-%dT%H:%M:%S').replace(tzinfo=datetime.timezone.utc).timestamp()
        if now - s > 1800: B.append(i)
key = lambda i: -int(i.split('-')[-1])
for i in sorted(A, key=key): print('A', i)
for i in sorted(B, key=key): print('B', i)
