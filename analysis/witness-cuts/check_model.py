#!/usr/bin/env python3
"""check_model.py CNF META -- read a hand circuit from argv-less constants; verify all clauses."""
import json, sys
cnf, metaf = sys.argv[1], sys.argv[2]
meta = json.load(open(metaf)); G = meta['G']
gates = [('or',0,4),('and',0,4),('not',11,None),('and',10,12),('or',4,1),('and',4,1),('not',15,None),('and',14,16),('or',8,8),('or',9,9)]
pw, qw = 13, 17
def wire_vals(r):
    vals = [(r>>i)&1 for i in range(8)] + [0,1]
    for op,s1,s2 in gates:
        vals.append(vals[s1]|vals[s2] if op=='or' else vals[s1]&vals[s2] if op=='and' else 1-vals[s1])
    return vals
asm = {}
def put(v, val): asm[v] = val
for j,(op,s1,s2) in enumerate(gates):
    for name, arr in (('and',meta['and']),('or',meta['or']),('not',meta['not'])):
        put(arr[j], name == op)
    s2b = s2 if s2 is not None else s1
    for k in range(10+j):
        put(meta['src'][j][0][k], k == s1); put(meta['src'][j][1][k], k == s2b)
for k in range(meta['N']):
    put(meta['p'][k], k == pw); put(meta['q'][k], k == qw)
for r in range(256):
    vals = wire_vals(r)
    for j in range(G):
        put(meta['w'][j][r], vals[10+j] == 1)
        for a in range(2):
            s = gates[j][1] if a == 0 else (gates[j][2] if gates[j][2] is not None else gates[j][1])
            put(meta['u'][j][a][r], vals[s] == 1)
bad = []
for line in open(cnf).read().split('\n')[1:]:
    if not line.strip(): continue
    lits = [int(t) for t in line.split()[:-1]]
    if not any(((l>0) == asm[abs(l)]) for l in lits if abs(l) in asm):
        bad.append(lits)
print('falsified', len(bad)); print(bad[:4])
