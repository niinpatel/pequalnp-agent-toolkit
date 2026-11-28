"""gen.py <out prefix> [--noshape] [--gates G]
CNF for L-meta-18791: a fan-in-two AND/OR/NOT circuit of exactly G (10) gates computing the 7-cycle edge function
f(x) = OR_i (x_i AND x_{i+1 mod 7}) on all 128 inputs (wire i = x i, gate j writes wire 7+j), with the shape:
  gate i is the ONLY gate reading wire 0, it is an OR reading [0, h] (h != 0, h an earlier wire);
  some AND gate k > i reads wire 7+i;  some input with x0 = x1 = x6 = false has wire h true.
Pruning (sound only because 10 gates is the least size for f, as the desk states and checked): an AND/OR reads two
different wires (stored in1 < in2), a NOT reads one wire (in2 = in1) that is not a NOT, the output is the last gate,
every other gate is read by a later gate. Writes <prefix>.cnf and <prefix>.map.json (variable numbers for decoding)."""
import json, sys
pre = sys.argv[1]; shape = '--noshape' not in sys.argv
G = int(sys.argv[sys.argv.index('--gates') + 1]) if '--gates' in sys.argv else 10
N = 7; R = 128; W = N + G
nv = 0; cl = []
def new():
    global nv; nv += 1; return nv
def exactly_one(xs):
    cl.append(list(xs))
    for a in range(len(xs)):
        for b in range(a + 1, len(xs)): cl.append([-xs[a], -xs[b]])
f = lambda r: any(((r >> i) & 1) and ((r >> ((i + 1) % 7)) & 1) for i in range(7))
isA = [new() for g in range(G)]; isO = [new() for g in range(G)]; isN = [new() for g in range(G)]
in1 = [{w: new() for w in range(N + g)} for g in range(G)]
in2 = [{w: new() for w in range(N + g)} for g in range(G)]
v = [[None] * W for r in range(R)]
for r in range(R):
    for w in range(W): v[r][w] = new()
a1 = [[new() for g in range(G)] for r in range(R)]; a2 = [[new() for g in range(G)] for r in range(R)]
for g in range(G):
    exactly_one([isA[g], isO[g], isN[g]]); exactly_one(list(in1[g].values())); exactly_one(list(in2[g].values()))
    for w1 in range(N + g):
        for w2 in range(N + g):
            if w2 < w1: cl.append([-in1[g][w1], -in2[g][w2]])                      # in1 <= in2
            if w2 == w1: cl.append([isN[g], -in1[g][w1], -in2[g][w2]])           # AND/OR: in1 != in2
            if w2 != w1: cl.append([-isN[g], -in1[g][w1], -in2[g][w2]])          # NOT: in2 = in1
    for w in range(N, N + g):                                                    # no NOT of a NOT
        cl.append([-isN[g], -in1[g][w], -isN[w - N]])
for r in range(R):
    for i in range(N): cl.append([v[r][i]] if (r >> i) & 1 else [-v[r][i]])
    for g in range(G):
        for w in range(N + g):
            cl += [[-in1[g][w], -a1[r][g], v[r][w]], [-in1[g][w], a1[r][g], -v[r][w]],
                   [-in2[g][w], -a2[r][g], v[r][w]], [-in2[g][w], a2[r][g], -v[r][w]]]
        o = v[r][N + g]
        cl += [[-isA[g], -o, a1[r][g]], [-isA[g], -o, a2[r][g]], [-isA[g], o, -a1[r][g], -a2[r][g]],
               [-isO[g], o, -a1[r][g]], [-isO[g], o, -a2[r][g]], [-isO[g], -o, a1[r][g], a2[r][g]],
               [-isN[g], o, a1[r][g]], [-isN[g], -o, -a1[r][g]]]
    cl.append([v[r][W - 1]] if f(r) else [-v[r][W - 1]])                         # output = last gate
for g in range(G - 1):                                                           # every gate but the last is read
    cl.append([x for h in range(g + 1, G) for x in (in1[h][N + g], in2[h][N + g])])
seli = [new() for g in range(G)]; selk = [new() for g in range(G)]
if shape:
    exactly_one(seli); exactly_one(selk)
    for g in range(G):
        cl += [[-seli[g], in1[g][0]], [seli[g], -in1[g][0]], [-seli[g], isO[g]]]  # gate i <-> reads wire 0 (as in1)
        for gk in range(G):
            if gk <= g: cl.append([-seli[g], -selk[gk]])
            else: cl += [[-seli[g], -selk[gk], isA[gk]], [-seli[g], -selk[gk], in1[gk][N + g], in2[gk][N + g]]]
    zs = []
    for r in range(R):
        if (r & 1) or (r >> 1) & 1 or (r >> 6) & 1: continue                     # x0 = x1 = x6 = false
        for g in range(G):
            z = new(); zs.append(z); cl += [[-z, seli[g]], [-z, a2[r][g]]]
    cl.append(zs)
with open(pre + '.cnf', 'w') as fh:
    fh.write(f'p cnf {nv} {len(cl)}\n')
    for c in cl: fh.write(' '.join(map(str, c)) + ' 0\n')
json.dump({'G': G, 'N': N, 'shape': shape, 'isA': isA, 'isO': isO, 'isN': isN,
           'in1': [{str(k): x for k, x in d.items()} for d in in1], 'in2': [{str(k): x for k, x in d.items()} for d in in2],
           'seli': seli, 'selk': selk}, open(pre + '.map.json', 'w'))
print(f'{pre}: {nv} vars, {len(cl)} clauses, shape={shape}, G={G}')
