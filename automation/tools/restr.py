#!/usr/bin/env python3
"""Exact NOT-sizes of all single-input restrictions of an n-input table. Usage: restr.py n TT [maxs]"""
import sys, subprocess, os
from concurrent.futures import ThreadPoolExecutor
n = int(sys.argv[1]); T0 = int(eval(sys.argv[2])); mx = sys.argv[3] if len(sys.argv) > 3 else '9'
R = 1 << n; here = os.path.dirname(os.path.abspath(__file__))
def fix(T, p, b):
    out = 0
    for r in range(R):
        q = (r | (1 << p)) if b else (r & ~(1 << p))
        if (T >> q) & 1: out |= 1 << r
    return out
jobs = [(p, b, fix(T0, p, b)) for p in range(n) for b in (0, 1) if fix(T0, p, 0) != fix(T0, p, 1)]
def run(j):
    p, b, T = j
    return p, b, T, subprocess.run([sys.executable, os.path.join(here, 'exactsize.py'), str(n), str(T), '', mx, '300'], capture_output=True, text=True).stdout.strip()
with ThreadPoolExecutor(10) as ex:
    for p, b, T, o in ex.map(run, jobs): print(p, b, T, o, flush=True)
