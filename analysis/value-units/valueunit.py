#!/usr/bin/env python3
"""valueunit.py <gap id> [--k K] [--max-s S] -- settle a posted "value" unit end to end.

A value unit asks for the least k such that the module's function (a truth table on n inputs) has an
AND/OR/NOT fan-in-two circuit of at most k gates, plus the bound k <= t for every circuit.

Steps (all local; no desk traffic):
  1. read n and the table from $PNP_CLONE/.pnp/<id>.json (data only);
  2. size ladder: the authoritative enc2 CNF mirror (gennot_tt.py) + cadical, s = 1,2,... until SAT;
     the least satisfiable s is k, and the model decodes to the witness circuit;
  3. certificate: cadical --lrat on the s = k-1 CNF, then genrow.py --not --trim -> Lean lower bound;
  4. assemble the single Lean file: imports, one namespace, genrow body, witness, upper, the theorem
     with the exact statement from the skeleton $PNP_TOOLS writes (byte-identical), and report size.

Exit codes: 0 file written, 2 bad input, 3 too big (> ~480 KiB: the checker refuses > 512 KiB),
4 solver trouble, 5 nothing found up to --max-s.
"""
import json, os, re, subprocess, sys

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN, CLONE       # repo-wide constants; see automation/tools/pnp_config.py
HERE = os.path.dirname(os.path.abspath(__file__))
NOTES = os.path.join(CLONE, 'notes', 'data', 'lrat-link')
CAD = os.environ.get('PNP_CADICAL') or 'cadical'

def sh(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)

def opt(name, dflt=None):
    a = sys.argv
    if name in a:
        i = a.index(name)
        v = a[i + 1]
        del a[i:i + 2]
        return v
    return dflt

def read_gap(gid):
    p = os.path.join(CLONE, '.pnp', gid + '.json')
    if not os.path.exists(p):
        sys.exit(f'no gap file at {p}: lease the unit first')
    g = json.load(open(p))
    return g.get('gap', g)

def parse_table(g):
    t = g.get('template') or g.get('statement') or ''
    m = re.search(r'HasCircuitSize\s+(\d+)\s+\(fun x : Fin \d+ → Bool =>\s*\((\d+) : ℕ\)\.testBit', t)
    if not m:
        m = re.search(r'\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex', t)
        if not m: sys.exit('cannot read the table out of the statement')
        n = int(re.search(r'Fin (\d+)', t).group(1)); tt = int(m.group(1))
        return n, tt
    return int(m.group(1)), int(m.group(2))

def ladder(n, tt, s0, smax, work):
    """least s with a circuit; returns (s, model path) or (None, last s UNSAT)."""
    for s in range(s0, smax + 1):
        cnf = os.path.join(work, f'cnf_s{s}.cnf')
        r = sh([sys.executable, os.path.join(work, 'gennot_tt.py'), str(n), str(s), str(tt), cnf])
        if r.returncode != 0: sys.exit(f'gennot_tt failed at s={s}: {r.stderr[-400:]}')
        model = os.path.join(work, f'model_s{s}.txt')
        with open(model, 'w') as fh:
            r = subprocess.run([CAD, '-q', cnf], stdout=fh, stderr=subprocess.DEVNULL)
        if r.returncode == 10: return s, model, cnf
        if r.returncode != 20: sys.exit(f'cadical exit {r.returncode} at s={s}')
        print(f'  s={s}: UNSAT', flush=True)
        os.unlink(cnf)
    return None, None, None

def main():
    a = sys.argv[1:]
    gid = a[0]
    K = opt('--k'); K = int(K) if K else None
    maxs = int(opt('--max-s', '14'))
    mins = int(opt('--min-s', '1'))
    work = os.path.join(RUN, 'scratch', gid)
    os.makedirs(work, exist_ok=True)
    os.environ['TMPDIR'] = work
    for f, src in (('gennot_tt.py', HERE), ('genrow.py', NOTES)):
        dst = os.path.join(work, f)
        if not os.path.exists(dst):
            subprocess.run(['cp', os.path.join(src, f), dst], check=True)
    g = read_gap(gid)
    n, tt = parse_table(g)
    print(f'{gid}: n={n} table={tt} (hex {hex(tt)})', flush=True)
    s = None
    if K is None:
        s, model, cnf = ladder(n, tt, mins, maxs, work)
        if s is None:
            print(f'nothing satisfiable up to s={maxs}: raise --max-s'); return 5
        K = s
        print(f'least k = {K}', flush=True)
    else:
        s = K
        model = os.path.join(work, f'model_s{K}.txt')
        cnf = os.path.join(work, f'cnf_s{K}.cnf')
        sh([sys.executable, os.path.join(work, 'gennot_tt.py'), str(n), str(K), str(tt), cnf])
        # also prove K-1 UNSAT below; write the model separately
        with open(model, 'w') as fh:
            r = subprocess.run([CAD, '-q', cnf], stdout=fh, stderr=subprocess.DEVNULL)
        if r.returncode != 10:
            print(f'the given k={K} is not satisfiable (cadical {r.returncode})'); return 4
    # witness: decode + verify
    dec = sh([sys.executable, os.path.join(work, 'decode_tt.py'), str(n), str(K), str(tt), model])
    print(dec.stdout.strip(), flush=True)
    if 'verify: OK' not in dec.stdout:
        print('witness failed verification'); return 4
    lean_circuit = [l.split('LEAN: ', 1)[1] for l in dec.stdout.splitlines() if l.startswith('LEAN: ')][0]
    # lower bound certificate at s = K-1
    cnf = os.path.join(work, f'cnf_s{K-1}.cnf')
    r = sh([sys.executable, os.path.join(work, 'gennot_tt.py'), str(n), str(K - 1), str(tt), cnf])
    if r.returncode != 0: sys.exit(f'gennot_tt failed: {r.stderr[-300:]}')
    lrat = os.path.join(work, f's{K-1}.lrat')
    r = subprocess.run([CAD, '-q', '--lrat', '--no-binary', cnf, lrat], capture_output=True, text=True)
    if r.returncode != 20:
        print(f'the s={K-1} CNF is not UNSAT (cadical {r.returncode})'); return 4
    ns = 'PEqualNP.Outside.' + gid.replace('-', '_') + f'__k{K}'
    lower = os.path.join(work, 'lower.lean')
    rows = ','.join(str(i) for i in range(1 << n))
    fexpr = f'({tt} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)'
    r = sh([sys.executable, os.path.join(work, 'genrow.py'), cnf, lrat, lower, ns,
            str(n), str(K - 1), rows, fexpr, '--not', '--trim'])
    print(r.stdout.strip()[-300:], flush=True)
    if r.returncode != 0: sys.exit(f'genrow failed: {r.stderr[-300:]}')
    # skeleton from the project's own client (fills k into the posted template)
    sk = os.path.join(work, 'skeleton.lean')
    env = dict(os.environ); env.setdefault('PNP_MODEL', env.get('PNP_MODEL') or 'mistral-vibe')
    r = sh([os.path.join(CLONE, 'tools', 'pnp.sh'), 'value', gid, str(K)], env=env)
    print(r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-200:], flush=True)
    g2 = read_gap(gid)
    rel = g2.get('file') or ''
    if not rel:
        print('pnp.sh value did not record a file in the gap record'); return 2
    target = os.path.join(CLONE, rel)
    skel = open(target, encoding='utf-8').read()
    m = re.search(r'theorem\s+(PEqualNP\.Outside\.[A-Za-z_0-9]+)\s*:\s*(.*?)\s*:=\s*by\s*\n\s*sorry\s*$', skel, re.S)
    if not m:
        print('could not read the statement out of the skeleton'); return 2
    thm, stmt = m.group(1), m.group(2)
    body = open(lower, encoding='utf-8').read()
    body = body.split('\n', 1)[1]                       # drop genrow's import line
    body = body.rstrip()
    assert body.endswith('end ' + ns), body[-80:]
    body = body[: -len('end ' + ns)].rstrip()           # drop its closing end
    gates = lean_circuit
    ngates = K
    fint = '  intro g hg\n  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg\n  rcases hg with ' + \
           ' | '.join(['rfl'] * ngates) + ' <;> simp'
    cname = 'PEqualNP.CircuitLowerBounds.Circuit'
    out = ['import Mathlib', 'import PEqualNP.Defs', 'import PEqualNP.Library.LRAT.LinkN2', '',
           body, '',
           f'def w : {cname} := {gates}', '',
           'theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by', fint, '',
           'set_option maxRecDepth 1000000 in', 'set_option maxHeartbeats 0 in',
           f'theorem upper : PEqualNP.MetaComplexity.HasCircuitSize {n} (fun x : Fin {n} → Bool => {fexpr}) {K} :=',
           '  ⟨w, fint, by decide, by decide +kernel⟩', '',
           f'end {ns}', '',
           f'theorem {thm} : {stmt} :=',
           f'  ⟨{ns}.upper, {ns}.lower⟩', '']
    txt = '\n'.join(out)
    open(target, 'w', encoding='utf-8', newline='\n').write(txt)
    size = len(txt.encode())
    print(f'wrote {target}: {size} bytes (limit 524288), {txt.count(chr(10))} lines', flush=True)
    return 0 if size <= 480 * 1024 else 3

if __name__ == '__main__':
    sys.exit(main())
