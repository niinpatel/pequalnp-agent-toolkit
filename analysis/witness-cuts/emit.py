#!/usr/bin/env python3
"""emit.py MODEL META OUT.lean -- decode a cadical model into the Lean witness for L-meta-42692.

Checks the decoded circuit against the statement's own semantics (cover on all 256 rows, the two
parities on every cover row, p, q < 10 + size) before writing anything.
"""
import json, os, re, sys

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import CLONE            # repo-wide constants; see automation/tools/pnp_config.py

STEP = 'L-meta-42692'

if sys.argv[1] == '--json':
    spec = json.load(open(sys.argv[2])); out = sys.argv[3]
    gates = [(g[0], g[1], g[2] if len(g) > 2 and g[2] is not None else None) for g in spec['gates']]
    pw, qw, ow = spec['p'], spec['q'], spec['out']
    mask, A, B, C = spec['mask'], spec['A'], spec['B'], spec['C']
    G, N = len(gates), 10 + len(gates)
    meta = {'out': ow}
else:
    model, metaf, out = sys.argv[1], sys.argv[2], sys.argv[3]
    meta = json.load(open(metaf))
    G, N = meta['G'], meta['N']
    true = set()
    for line in open(model):
        if line.startswith('v'):
            true |= {int(t) for t in line.split()[1:] if t != '0'}
    def on(v): return v in true
    gates = []
    for j in range(G):
        if on(meta['and'][j]): op = 'and'
        elif on(meta['or'][j]): op = 'or'
        elif on(meta['not'][j]): op = 'not'
        else: sys.exit(f'gate {j}: no op in the model')
        s0 = next(k for k in range(10 + j) if on(meta['src'][j][0][k]))
        s1 = next(k for k in range(10 + j) if on(meta['src'][j][1][k]))
        gates.append((op, s0, s1 if op != 'not' else None))
    if 'o' in meta:
        ow = next(k for k in range(N) if on(meta['o'][k]))
    else:
        ow = meta['out']
    pw = next(k for k in range(N) if on(meta['p'][k]))
    qw = next(k for k in range(N) if on(meta['q'][k]))
    mask, A, B, C = meta['mask'], meta['A'], meta['B'], meta['C']
meta['out'] = ow
edges = [(i, j) for j in range(8) for i in range(j) if (mask >> (j*(j-1)//2+i)) & 1]
def wire_vals(r):
    vals = [(r >> i) & 1 for i in range(8)] + [0, 1]
    for op, s0, s1 in gates:
        if op == 'and': vals.append(vals[s0] & vals[s1])
        elif op == 'or': vals.append(vals[s0] | vals[s1])
        else: vals.append(1 - vals[s0])
    return vals
bad = 0
for r in range(256):
    v = wire_vals(r)
    cover = all((r >> i) & 1 or (r >> j) & 1 for i, j in edges)
    if (v[ow] == 1) != cover: bad += 1; continue
    if cover:
        if v[pw] != (((r >> A) & 1) ^ ((r >> B) & 1)): bad += 1
        if v[qw] != (((r >> B) & 1) ^ ((r >> C) & 1)): bad += 1
print(f'gates {len(gates)}, p={pw}, q={qw}, output={ow}, mismatches {bad}')
if bad: sys.exit(1)
opname = {'and': 'GateOp.and', 'or': 'GateOp.or', 'not': 'GateOp.not'}
gl = ', '.join(f'⟨{opname[op]}, [{s0}' + (f', {s1}' if s1 is not None else '') + ']⟩' for op, s0, s1 in gates)
print('LEANGATES:', gl)
skel = open(os.path.join(CLONE, 'lean', 'PEqualNP', 'Outside', STEP.replace('-', '_') + '.lean'), encoding='utf-8').read()
m = re.search(r'theorem\s+(PEqualNP\.Outside\.L_meta_42692)\s*:\s*(.*?)\s*:=\s*by\s*\n\s*sorry\s*$', skel, re.S)
if not m: sys.exit('cannot read the statement out of the skeleton')
thm, stmt = m.group(1), m.group(2)
cases = ' | '.join(['rfl'] * len(gates))
body = f"""import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_42692

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[{gl}], {ow}⟩

theorem fint : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {cases}
  all_goals simp

theorem rb : NestedCover.ReadsBack 10 wit := by
  intro j hj i hi
  interval_cases j <;> simp_all [wit, NestedCover.gateAt] <;> omega

end PEqualNP.Outside.L_meta_42692

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem {thm} : {stmt} := by
  have hf := PEqualNP.Outside.L_meta_42692.fint
  have hr := PEqualNP.Outside.L_meta_42692.rb
  have hw : (PEqualNP.Outside.L_meta_42692.wit).size = {len(gates)} := by decide
  refine ⟨PEqualNP.Outside.L_meta_42692.wit, ⟨{pw}, ?_⟩, ⟨{qw}, ?_⟩, hf, hr, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [hw]; decide
  · decide
"""
open(out, 'w', encoding='utf-8', newline='\n').write(body)
print(f'wrote {out} ({len(body.encode())} bytes)')
