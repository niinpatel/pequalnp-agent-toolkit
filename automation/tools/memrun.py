#!/usr/bin/env python3
"""Compile one Lean file with lake env lean; print wall time and peak RSS. Usage: memrun.py file.lean"""
import subprocess, resource, time, sys, os
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import CLONE
os.chdir(CLONE + '/lean')
t = time.time()
r = subprocess.run(['lake', 'env', 'lean', sys.argv[1]], capture_output=True, text=True)
errs = [l for l in r.stdout.split('\n') if 'error' in l]
print(sys.argv[1], 'wall %.0f' % (time.time() - t), 'maxrss GB %.2f' % (resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1e6), 'errors', len(errs), errs[:3])
