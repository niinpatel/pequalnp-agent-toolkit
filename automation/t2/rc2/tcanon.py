import sys, random, json, runpy
sys.argv = ['x', '6', '16908975910558941184', '0', '-', '/dev/null']
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('../../tools',)]
from pnp_config import SCRATCH
try: g = runpy.run_path(SCRATCH + '/tools/runcert2.py')
except SystemExit as e: print('exit', e); raise
