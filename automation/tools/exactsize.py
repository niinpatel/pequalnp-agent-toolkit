#!/usr/bin/env python3
"""Exact AND/OR/NOT (or mono) fan-in-2 size of an n-input truth table via gentt.py + cadical.
Usage: exactsize.py n TT [mono] [maxs] [timeout]"""
import sys, os, subprocess, tempfile
n = int(sys.argv[1]); TT = int(eval(sys.argv[2])); mode = sys.argv[3] if len(sys.argv) > 3 else ''
mx = int(sys.argv[4]) if len(sys.argv) > 4 else 12; to = int(sys.argv[5]) if len(sys.argv) > 5 else 300
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import CADICAL as CAD
here = os.path.dirname(os.path.abspath(__file__))
def size():
    for s in range(1, mx + 1):
        fd, f = tempfile.mkstemp(suffix='.cnf'); os.close(fd)
        subprocess.run([sys.executable, os.path.join(here, 'gentt.py'), str(n), str(s), str(TT), f, mode], check=True, stderr=subprocess.DEVNULL)
        try:
            r = subprocess.run(['timeout', str(to), CAD, '-q', f], stdout=subprocess.DEVNULL).returncode
        finally: os.unlink(f)
        if r == 10: return s
        if r != 20: return f'>={s} (timeout)'
    return f'>{mx}'
print(size())
