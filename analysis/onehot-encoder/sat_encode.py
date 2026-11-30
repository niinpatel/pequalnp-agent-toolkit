import sys
from pysat.solvers import Solver
G = int(sys.argv[1]); NIN = 16; R = 16
lab = [[(p >> v) & 1 for p in range(R)] for v in range(4)]
inp = [tuple(1 if q == p else 0 for p in range(R)) for q in range(NIN)]
nv = [0]
def new():
    nv[0] += 1; return nv[0]
S = [[[None] * (NIN + j) for _ in range(2)] for j in range(G)]
for j in range(G):
    for k in range(2):
        for w in range(NIN + j): S[j][k][w] = new()
V = [[new() for _ in range(R)] for _ in range(G)]
OA = [new() for _ in range(G)]; OO = [new() for _ in range(G)]
U = [[[new() for _ in range(R)] for _ in range(2)] for j in range(G)]
C = []
def vv(w, r):
    if w < NIN: return ('c', 1 if inp[w][r] else -1)
    return ('v', V[w - NIN][r])
for j in range(G):
    for k in range(2):
        C.append([S[j][k][w] for w in range(NIN + j)])
        for w in range(NIN + j):
            for w2 in range(w + 1, NIN + j): C.append([-S[j][k][w], -S[j][k][w2]])
        for w in range(NIN + j):
            for r in range(R):
                kd, v = vv(w, r)
                if kd == 'c': C.append([-S[j][k][w], v * U[j][k][r]])
                else:
                    C.append([-S[j][k][w], -U[j][k][r], v]); C.append([-S[j][k][w], U[j][k][r], -v])
    C.append([OA[j], OO[j]]); C.append([-OA[j], -OO[j]])
    for r in range(R):
        u0, u1, v = U[j][0][r], U[j][1][r], V[j][r]
        C.append([-OO[j], -u0, v]); C.append([-OO[j], -u1, v]); C.append([-OO[j], -v, u0, u1])
        C.append([-OA[j], -u0, -u1, v]); C.append([-OA[j], -v, u0]); C.append([-OA[j], -v, u1])
NW = NIN + G
t = [[new() for _ in range(NW)] for _ in range(4)]
for v in range(4):
    for w in range(NW):
        for r in range(R):
            kd, val = vv(w, r)
            want = lab[v][r]
            if kd == 'c':
                if (val == 1) != bool(want): C.append([-t[v][w]])
            else:
                C.append([-t[v][w], val if want else -val])
    C.append([t[v][w] for w in range(NW)])
print(f'G={G} vars={nv[0]} clauses={len(C)}', flush=True)
model = None
with Solver(name='cadical195') as s:
    for c in C: s.add_clause(c)
    r = s.solve()
    if r: model = s.get_model()
print('SAT' if r else 'UNSAT', flush=True)
if r:
    m = set(l for l in model if l > 0)
    gates = []
    for j in range(G):
        a = [w for w in range(NIN + j) if S[j][0][w] in m][0]
        b = [w for w in range(NIN + j) if S[j][1][w] in m][0]
        op = 'and' if OA[j] in m else 'or'
        gates.append((op, a, b))
    vals = list(inp)
    for (op, a, b) in gates:
        vals.append(tuple((x & y) if op == 'and' else (x | y) for x, y in zip(vals[a], vals[b])))
    hit = []
    for v in range(4):
        ws = [w for w, val in enumerate(vals) if list(val) == lab[v]]
        hit.append(ws)
    print('gates:', ';'.join(f'{op}:{a},{b}' for op, a, b in gates))
    print('wires for bits 0..3:', hit)
    print('VERIFIED' if all(hit) else 'REPLAY FAILED')
