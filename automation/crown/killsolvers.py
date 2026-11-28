#!/usr/bin/env python3
"""killsolvers.py [--dry] [--only SUBSTR ...]: kill this directory's solver processes (cadical, its `timeout` wrapper, t2syn.py /
crownsyn.py drivers) by reading /proc/<pid>/cmdline.  Matches on argv, never on a shell's command text, so it
cannot hit the calling shell (pkill -f / grep patterns can)."""
import os, sys, signal
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH
D = SCRATCH + '/crown/'
me = {os.getpid(), os.getppid()}
hits = []
for p in os.listdir('/proc'):
    if not p.isdigit() or int(p) in me: continue
    try: argv = open(f'/proc/{p}/cmdline', 'rb').read().split(b'\0')
    except OSError: continue
    argv = [a.decode(errors='replace') for a in argv if a]
    if not argv: continue
    exe = os.path.basename(argv[0])
    solver = exe == 'cadical' or (exe == 'timeout' and len(argv) > 2 and os.path.basename(argv[2]) == 'cadical')
    driver = exe.startswith('python') and len(argv) > 1 and os.path.basename(argv[1]) in ('t2syn.py', 'crownsyn.py')
    only = [a for i, a in enumerate(sys.argv) if i > 0 and sys.argv[i - 1] == '--only']
    if only and not any(o in ' '.join(argv) for o in only): continue
    if (solver and any(D in a for a in argv)) or driver: hits.append((int(p), ' '.join(argv)[:120]))
for pid, a in hits:
    print(pid, a)
    if '--dry' not in sys.argv:
        try: os.kill(pid, signal.SIGTERM)
        except ProcessLookupError: pass
print(len(hits), 'matched')
