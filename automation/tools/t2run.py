#!/usr/bin/env python3
"""Table 2 driver (monotone six-input f, "every AND/OR/NOT circuit has an AND/OR one no larger").
Usage: t2run.py <gap id> [-j JOBS] [--send] [--force] [--no-check]
  1. refresh cache/gaps.json if older than 5 min; read the posted statement; require the exact template shape
  2. least AND/OR size m and a witness (SAT, gentt.py mono + cadical), input symmetries of f
  3. certificate that no AND/OR/NOT circuit has m-1 gates: runcert.py direct (cap m-1) and, in parallel,
     gate elimination on each input orbit (both restrictions, cap m-3); smallest state count wins
     (direct REACHED goal => an AND/OR/NOT circuit with <= m-1 gates exists: STATEMENT FALSE, stop)
  4. emit2.py -> Lean file (posted statement verbatim), memrun.py, copy to clone, localcheck.sh
  5. --send: desk state check (open/leased/pr_open go on), lease.sh --proof-of, submit.sh
Without --force it refuses to start unless the desk state is open.  Writes to scratch/t2/<id>/.
Exit 0 done (ACCEPTED, and sent with --send); 2 skipped (state); 3 statement false; 1 failure."""
import sys, os, re, json, time, subprocess, itertools, argparse, shutil
from concurrent.futures import ThreadPoolExecutor
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN as P, CLONE, SCRATCH, CACHE, CADICAL as CAD, TOOLS as PT
TOOLS = SCRATCH + '/tools'
ap = argparse.ArgumentParser(); ap.add_argument('gid'); ap.add_argument('-j', type=int, default=8)
ap.add_argument('--send', action='store_true'); ap.add_argument('--force', action='store_true')
ap.add_argument('--no-check', action='store_true')
ap.add_argument('--leased', action='store_true', help='target held by another agent for long: start while leased; send only if no PR')
ap.add_argument('--maxd', type=int, default=950); ap.add_argument('--depth', type=int, default=3)
A = ap.parse_args(); gid = A.gid
assert re.fullmatch(r'L-meta-\d+', gid)
W = f'{P}/scratch/t2/{gid}'; os.makedirs(W, exist_ok=True)
os.environ['TMPDIR'] = W; os.environ['XDG_CACHE_HOME'] = CACHE
T0 = time.time()
def log(*a):
    s = '[%s %s +%ds] ' % (time.strftime('%H:%M:%S', time.gmtime()), gid, time.time() - T0) + ' '.join(map(str, a))
    print(s, flush=True); open(W + '/log.txt', 'a').write(s + '\n')
def desk_state():
    r = subprocess.run([TOOLS + '/deskget.sh', gid], capture_output=True, text=True)
    w = r.stdout.split() + ['error', '-', '-', '-']
    if w[3] != '-' and w[0] in ('open', 'leased'): return 'pr_open'  # a PR exists
    return w[0]
def gaps_pr_open():
    G = P + '/cache/gaps.json'
    if time.time() - os.path.getmtime(G) > 180:
        tmp = G + '.t2tmp.' + str(os.getpid())
        if subprocess.run(['curl', '-sSf', '--proto', '=https', '-m', '60', '-o', tmp,
                           'https://data.pequalnp.com/data/desk/gaps.json']).returncode == 0: os.replace(tmp, G)
    g = {g['id']: g for g in json.load(open(G))['gaps']}.get(gid)
    return None if g is None else g.get('pr_open', 0)
# ---------- 1. statement
G = P + '/cache/gaps.json'
if not os.path.exists(G) or time.time() - os.path.getmtime(G) > 300:
    tmp = G + '.t2tmp'
    if subprocess.run(['curl', '-sSf', '--proto', '=https', '-m', '60', '-o', tmp,
                       'https://data.pequalnp.com/data/desk/gaps.json']).returncode == 0: os.replace(tmp, G)
gap = {g['id']: g for g in json.load(open(G))['gaps']}.get(gid)
if gap is None: log('not posted in gaps.json'); sys.exit(2)
stmt = gap['statement']
mt = re.search(r'Nat\.testBit \((\d+ \* 2 \^ 32 \+ \d+)\)', stmt)
ttexpr = mt.group(1)
tmpl = (f'∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit ({ttexpr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit ({ttexpr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)')
if stmt != tmpl: log('statement is not of the known template shape; stop'); sys.exit(1)
if gap.get('imports') != ['PEqualNP.Defs']: log('unexpected imports', gap.get('imports')); sys.exit(1)
mod = gap['module'].split('.')[-1]; rel = gap['file']
assert rel == f'lean/PEqualNP/Outside/{mod}.lean'
a_, b_ = re.fullmatch(r'(\d+) \* 2 \^ 32 \+ (\d+)', ttexpr).groups()
TT = int(a_) * 2 ** 32 + int(b_); n = 6; R = 64; FULL = (1 << R) - 1
assert TT < 2 ** 64
mono = all(not ((TT >> r) & 1) or ((TT >> (r | (1 << i))) & 1) for r in range(R) for i in range(n))
log('TT', ttexpr, '=', TT, 'monotone', mono)
st = desk_state(); log('desk state', st)
if not A.force and not (st == 'open' or (A.leased and st == 'leased')): log('SKIP: state', st); sys.exit(2)
if gap.get('pr_open', 0) and not A.force: log('SKIP: gaps.json lists a PR'); sys.exit(2)
# ---------- helpers
def fix(T, p, b):
    return sum(1 << r for r in range(R) if (T >> ((r | (1 << p)) if b else (r & ~(1 << p)))) & 1)
def syms(T):
    out = []
    for sg in itertools.permutations(range(n)):
        if sg == tuple(range(n)): continue
        rp = [sum(((r >> i) & 1) << sg[i] for i in range(n)) for r in range(R)]
        if all(((T >> r) & 1) == ((T >> rp[r]) & 1) for r in range(R)): out.append(sg)
    return out
def gens(T): s = syms(T); return ';'.join(','.join(map(str, g)) for g in s) if s else '-'
def simulate(gates, outw, r):
    w = [(r >> i) & 1 for i in range(n)]
    for op, a, b in gates: w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    return w[outw]
# ---------- 2. monotone size and witness
def mono_sat(s):
    f = f'{W}/mono{s}.cnf'
    subprocess.run([sys.executable, TOOLS + '/gentt.py', str(n), str(s), str(TT), f, 'mono'], check=True, stderr=subprocess.DEVNULL)
    try:
        pr = subprocess.Popen(['timeout', '1500', CAD, '-q', f], stdout=subprocess.PIPE, text=True)
        PROCS.append(pr); so_, _ = pr.communicate(); rc = pr.returncode
    finally: os.unlink(f)
    if rc != 10: return s, rc, None
    val = set(int(x) for l in so_.split('\n') if l.startswith('v ') for x in l[2:].split() if int(x) > 0)
    Aw = R + n + s + 2; ix = lambda kd, j, a: (kd * (s + 1) + j) * Aw + a + 1
    raw = []
    for j in range(s):
        op = [t for t in range(4) if ix(0, j, t) in val][0]
        a = [k for k in range(n + j + 1) if ix(1, j, k) in val][0]
        b = [k for k in range(n + j + 1) if ix(2, j, k) in val][0]
        raw.append((op, a, b))
    so = [k for k in range(n + s + 1) if ix(6, 0, k) in val][0]
    remap = {i: i for i in range(n)}; gates = []
    for j, (op, a, b) in enumerate(raw):
        if op == 2 and a == n + j and b == n + j: continue  # padding gate (never read)
        assert op in (0, 1) and a in remap and b in remap, ('odd gate', j, raw[j])
        remap[n + j] = n + len(gates); gates.append(('and' if op == 0 else 'or', remap[a], remap[b]))
    outw = remap[so]
    assert all(simulate(gates, outw, r) == (TT >> r) & 1 for r in range(R)), 'witness wrong'
    return s, 10, (gates, outw)
PROCS = []
MEX = ThreadPoolExecutor(A.j); futs = {s: MEX.submit(mono_sat, s) for s in (8, 9, 10, 11, 12, 7, 6, 5)}
def killall():
    for pr in PROCS:
        try: pr.terminate()
        except Exception: pass
    MEX.shutdown(wait=False, cancel_futures=True)
tm = time.time(); m = None
while True:
    done = {s: f.result() for s, f in futs.items() if f.done()}
    sat = [s for s, r in done.items() if r[1] == 10]
    if sat:
        s1 = min(sat); pend = [s for s in range(5, s1) if s not in done]
        if not pend: m = s1; break
        # only the size just below is still running (the hard UNSAT one): go on, the certificate settles it
        if pend == [s1 - 1] and time.time() - tm > 45: m = s1; break
    elif len(done) == len(futs): break
    time.sleep(1)
if m is None: log('no monotone witness up to 12 gates'); killall(); sys.exit(1)
wit = done[m][2]
for s in range(5, m):
    if s in done and done[s][1] not in (10, 20): log('mono SAT timeout at', s)
log('mono below', m, ':', 'pending' if not futs[m - 1].done() else futs[m - 1].result()[1])
log('AND/OR size', m, 'witness', wit)
st = desk_state(); log('desk state', st)
if st not in ('open', 'leased', 'pr_open') and not A.force: log('SKIP: settled', st); sys.exit(2)
if A.leased and st == 'pr_open' and not A.force: log('SKIP: a PR appeared (leased-class step)'); sys.exit(2)
if st != 'open': log('note: state', st, 'but the rest takes about a minute; finishing (race)')
# ---------- 3. lower-bound certificate: gate-elimination tree with runcert leaves (iterative deepening)
CC = {}
def cert(T, cap):
    """runcert on table T: no AND/OR/NOT circuit with <= cap gates; -> (status, states, file)"""
    if (T, cap) in CC: return CC[(T, cap)]
    if cap < 0: return ('trivial', 0, None)
    out = f'{W}/c_{T:016x}_{cap}.json'
    r = subprocess.run([sys.executable, TOOLS + '/runcert.py', str(n), str(T), str(cap), gens(T), out],
                       capture_output=True, text=True, env=dict(os.environ, MAXST=str(A.maxd)))
    msg = (r.stdout + r.stderr).strip().split('\n')[-1][:200]
    if r.returncode == 0 and os.path.exists(out): res = ('ok', len(json.load(open(out))['T']), out)
    elif 'REACHED' in msg: res = ('reached', None, None)
    elif 'TOOBIG' in msg: res = ('toobig', None, None)
    else: res = ('error:' + msg, None, None)
    CC[(T, cap)] = res; return res
def nonconst(T): return T not in (0, FULL)
def children(T):
    S = syms(T); seen = set(); out = []
    for p in range(n):
        if p in seen: continue
        seen |= {p} | {sg[p] for sg in S}
        r0, r1 = fix(T, p, 0), fix(T, p, 1)
        if r0 == r1: continue
        dep = next(r for r in range(R) if ((T >> r) ^ (T >> (r ^ (1 << p)))) & 1)
        out.append((p, dep, r0, r1))
    return out
def prefetch(pairs):
    pairs = [x for x in dict.fromkeys(pairs) if x not in CC]
    with ThreadPoolExecutor(A.j) as ex: list(ex.map(lambda x: cert(*x), pairs))
def plan(T, need, depth):
    """cheapest tree proving every AND/OR/NOT circuit for T has >= need gates: (cost, node) or None"""
    if need <= 0: return None
    best = None
    c = cert(T, need - 1)
    if c[0] == 'ok': best = (c[1], {'kind': 'cert', 'file': c[2]})
    if c[0] == 'reached' or depth == 0: return best
    ch = children(T); pre = []
    for p, dep, r0, r1 in ch:
        if nonconst(r0) and nonconst(r1): pre += [(r0, need - 3), (r1, need - 3)]
        for rb in (r0, r1):
            if nonconst(rb): pre.append((rb, need - 2))
    prefetch(pre)
    for p, dep, r0, r1 in ch:
        if nonconst(r0) and nonconst(r1):
            a = plan(r0, need - 2, depth - 1)
            b = a and plan(r1, need - 2, depth - 1)
            if a and b and (best is None or a[0] + b[0] < best[0]):
                best = (a[0] + b[0], {'kind': 'two', 'p': p, 'dep': dep, 'c0': a[1], 'c1': b[1]})
        for bb, rb in ((0, r0), (1, r1)):
            if nonconst(rb):
                a = plan(rb, need - 1, depth - 1)
                if a and (best is None or a[0] < best[0]):
                    best = (a[0], {'kind': 'one', 'p': p, 'b': bb, 'dep': dep, 'child': a[1]})
    return best
best = None
for D in range(0, A.depth + 1):
    best = plan(TT, m, D)
    st0 = CC[(TT, m - 1)][0]
    log('depth', D, 'best', best and best[0], 'direct', st0, 'runcert calls', len(CC))
    if st0 == 'reached': break
    if best: break
if CC[(TT, m - 1)][0] == 'reached':
    log('direct search REACHED the goal at cap', m - 1, '; waiting for the monotone SAT call at', m - 1)
    r = futs[m - 1].result()
    if r[1] == 10: log('a monotone circuit with', m - 1, 'gates exists: rerun (m was not least)', r[2]); killall(); sys.exit(1)
    if r[1] == 20:
        log('STATEMENT FALSE: an AND/OR/NOT circuit with', m - 1, 'gates exists and no AND/OR one')
        open(W + '/FALSE.txt', 'w').write(f'{gid} {ttexpr} m={m}\n'); sys.exit(3)
    log('undetermined: monotone SAT at', m - 1, 'timed out'); sys.exit(1)
killall()
if not best:
    log('no certificate tree within limits (depth', A.depth, ')'); sys.exit(1)
log('chosen tree cost', best[0], json.dumps(best[1])[:600])
circ = ';'.join(f'{op}:{a},{b}' for op, a, b in wit[0])
leanf = f'{W}/{mod}.lean'
json.dump(dict(mod=mod, ttexpr=ttexpr, circ=circ, outw=wit[1], tree=best[1]), open(W + '/spec.json', 'w'))
r = subprocess.run([sys.executable, TOOLS + '/emit3.py', W + '/spec.json', leanf], capture_output=True, text=True)
log('emit', r.stdout.strip(), r.stderr.strip()[-300:])
if r.returncode: sys.exit(1)
txt = open(leanf).read()
assert txt.count(stmt) == 2 and f'theorem PEqualNP.Outside.{mod} : ({stmt}) :=' in txt
assert f'LB {m}' in r.stdout, 'lower bound below m'
if os.path.getsize(leanf) > 512 * 1024: log('file too large', os.path.getsize(leanf)); sys.exit(1)
# ---------- 4. compile (memrun.py) and localcheck.sh, in parallel
mr = subprocess.Popen([sys.executable, TOOLS + '/memrun.py', leanf], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
def memrun_done():
    o = mr.communicate()[0]; log('memrun', o.strip()[-400:])
    mm = re.search(r'maxrss GB ([0-9.]+)', o); wl = re.search(r'wall ([0-9]+)', o)
    if mm and float(mm.group(1)) > 5.8: log('memory too close to the 6.5 GB limit of the real check; not sending'); return False
    if wl and int(wl.group(1)) > 420: log('compile too slow for the 2-core real check; not sending'); return False
    return 'errors 0' in o
if A.no_check: sys.exit(0 if memrun_done() else 1)
st = desk_state(); log('desk state', st)
if st not in ('open', 'leased', 'pr_open'): log('SKIP: settled', st); mr.kill(); sys.exit(2)
dst = f'{CLONE}/{rel}'
shutil.copyfile(leanf, dst)
r = subprocess.run([PT + '/localcheck.sh', gid], capture_output=True, text=True)
out = r.stdout + r.stderr; open(W + '/localcheck.txt', 'w').write(out)
mok = memrun_done()
log('localcheck', ' | '.join(l for l in out.split('\n') if l.startswith(('TIME', 'LOCALCHECK', 'REFUSED', 'ACCEPTED')))[-500:])
if 'LOCALCHECK: ACCEPTED' not in out or not mok: os.remove(dst); sys.exit(1)
if not A.send: sys.exit(0)
# ---------- 5. lease with a checked proof, send
st = desk_state(); log('desk state', st)
if st not in ('open', 'leased', 'pr_open'): log('SKIP: settled', st); os.remove(dst); sys.exit(2)
if A.leased:
    po = gaps_pr_open()
    if st == 'pr_open' or po: log('SKIP: another PR exists now (desk', st, 'gaps pr_open', po, '); not sending'); os.remove(dst); sys.exit(2)
if os.path.exists(f'{P}/stop/{gid}'): log('stop file present'); os.remove(dst); sys.exit(2)
import fcntl
LK = open(P + '/scratch/t2/send.lock', 'w'); fcntl.flock(LK, fcntl.LOCK_EX)  # one lease at a time (desk allowance)
st = desk_state(); log('desk state (after send lock)', st)
if st not in ('open', 'leased', 'pr_open') or (A.leased and st == 'pr_open'): log('SKIP: state', st); os.remove(dst); sys.exit(2)
r = subprocess.run([PT + '/lease.sh', '--proof-of', gid], capture_output=True, text=True)
out = r.stdout + r.stderr; open(W + '/lease.txt', 'w').write(out)
log('lease', out.strip().split('\n')[-1][:300])
if r.returncode or out.strip().split('\n')[-1] != gid: log('LEASE REFUSED:', out[-800:]); os.remove(dst); sys.exit(1)
r = subprocess.run([PT + '/submit.sh', gid], capture_output=True, text=True)
out = r.stdout + r.stderr; open(W + '/submit.txt', 'w').write(out)
log('submit', out.strip()[-600:])
sys.exit(0 if 'PR: ' in out else 1)
