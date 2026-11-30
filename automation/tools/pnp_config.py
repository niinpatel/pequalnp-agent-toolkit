"""pnp_config.py: the one place that says where things live (Python twin of pnp_config.sh; keep the defaults equal).
Each value can be overridden by an environment variable of the same name. Scripts find this module with
    sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                    for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
which works both in the repo (automation/, analysis/, tools/) and in the running copies under $PNP_SCRATCH."""
import os, re, subprocess

_here = os.path.dirname(os.path.abspath(__file__))
_e = os.environ.get

if _e('PNP_REPO'): REPO = _e('PNP_REPO')
elif os.path.isfile(os.path.join(_here, '..', '..', 'AGENTS.md')): REPO = os.path.realpath(os.path.join(_here, '..', '..'))
else: REPO = os.path.expanduser('~/pequalnp-agent-toolkit')
DATA = _e('PNP_DATA', '/mnt/data')                       # data disk: runtime folder, caches, node, python libs
RUN = _e('PNP_RUN', DATA + '/pequalnp-agent-toolkit')          # runtime folder: state, logs, locks, scratch
CLONE = _e('PNP_CLONE', RUN + '/pequalnp-proofs')        # clone of the fork
SCRATCH = _e('PNP_SCRATCH', RUN + '/scratch')            # running copies of automation/, per-step scratch
CACHE = _e('PNP_CACHE', DATA + '/cache')                 # XDG_CACHE_HOME for lake / Mathlib
NODE_BIN = _e('PNP_NODE_BIN', DATA + '/tools/node/bin')  # node v22 for the project's checker scripts
PYLIB = _e('PNP_PYLIB', DATA + '/tools/pylib')           # python-sat (pip --target)
LEAN_BIN = _e('PNP_LEAN_BIN', (_e('ELAN_HOME') or os.path.expanduser('~/.elan'))
              + '/toolchains/leanprover--lean4---v4.36.0/bin')
CADICAL = _e('PNP_CADICAL', LEAN_BIN + '/cadical')       # cadical 2.1.2 (LRAT), ships with the Lean toolchain
TOOLS = REPO + '/tools'                                  # this repo's tools/ (lease, localcheck, submit, release)

def _gh_user():   # GitHub handle that owns the fork: default = the owner in the clone's origin URL
    try: url = subprocess.run(['git', '-C', CLONE, 'remote', 'get-url', 'origin'], capture_output=True, text=True).stdout
    except OSError: return ''
    m = re.match(r'(?:git@github\.com:|https://github\.com/)([^/]+)/', url.strip()); return m.group(1) if m else ''
GH_USER = _e('PNP_GH_USER') or _gh_user()
