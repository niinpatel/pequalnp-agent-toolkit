import sys
from pysat.solvers import Solver
G = int(sys.argv[1]) if len(sys.argv) > 1 else 15
NIN = 8
ROWS = [(i, j) for i in range(4) for j in range(4)]
R = len(ROWS)
def T(i, j): return (1981 >> (4 * i + j)) & 1
lab = [T(i, j) for i, j in ROWS]
# input wire masks: 0..3 = u one-hot, 4..7 = v one-hot
inp = []
for w in range(NIN):
    inp.append(tuple(1 if (ROWS[r][0] if w < 4 else ROWS[r][1]) == (w if w < 4 else w - 4) else 0 for r in range(R)))
nv = [0]
def new():
    nv[0] += 1; return nv[0]
S = [[[None] * (NIN + g) for _ in range(2)] for g in range(G)]
for g in range(G):
    for k in range(2):
        for w in range(NIN + g): S[g][k][w] = new()
OA = [new() for _ in range(G)]; OO = [new() for _ in range(G)]
V = [[new() for _ in range(R)] for _ in range(G)]
U = [[[new() for _ in range(R)] for _ in range(2)] for _ in range(G)]
C = []
def valvar(w, r):
    if w < NIN: return ('c', 1 if inp[w][r] else -1)
    return ('v', V[w - NIN][r])
for g in range(G):
    for k in range(2):
        C.append([S[g][k][w] for w in range(NIN + g)])
        for w in range(NIN + g):
            for w2 in range(w + 1, NIN + g): C.append([-S[g][k][w], -S[g][k][w2]])
        for w in range(NIN + g):
            for r in range(R):
                kind, v = valvar(w, r)
                if kind == 'c': C.append([-S[g][k][w], v * U[g][k][r]])
                else:
                    C.append([-S[g][k][w], -U[g][k][r], v]); C.append([-S[g][k][w], U[g][k][r], -v])
    C.append([OA[g], OO[g]]); C.append([-OA[g], -OO[g]])
for g in range(G):
    for r in range(R):
        u0, u1, v = U[g][0][r], U[g][1][r], V[g][r]
        C.append([-OA[g], -u0, -u1, v]); C.append([-OA[g], -v, u0]); C.append([-OA[g], -v, u1])
        C.append([-OO[g], -u0, v]); C.append([-OO[g], -u1, v]); C.append([-OO[g], -v, u0, u1])
NW = NIN + G
t = [new() for _ in range(NW)]; nt = [new() for _ in range(NW)]
for w in range(NW):
    for r in range(R):
        kind, v = valvar(w, r)
        for tv, want in ((t[w], lab[r]), (nt[w], 1 - lab[r])):
            if kind == 'c':
                C.append([-tv, v if want else -v])
            else:
                C.append([-tv, v if want else -v])
C.append([t[w] for w in range(NW)])
C.append([nt[w] for w in range(NW)])
print(f'G={G} vars={nv[0]} clauses={len(C)}')
with Solver(name=(sys.argv[2] if len(sys.argv)>2 else 'cadical195')) as s:
    for c in C: s.add_clause(c)
    r = s.solve()
print('SAT' if r else 'UNSAT')
if r:
    m = set(l for l in s.get_model() if l > 0)
    gates = []
    for g in range(G):
        a = [w for w in range(NIN + g) if S[g][0][w] in m]
        b = [w for w in range(NIN + g) if S[g][1][w] in m]
        op = 'AND' if OA[g] in m else 'OR'
        gates.append((op, a[0], b[0]))
    def wirevals():
        vals = list(inp)
        for (op, a, b) in gates:
            A, B = vals[a], vals[b]
            vals.append(tuple((x & y) if op == 'AND' else (x | y) for x, y in zip(A, B)))
        return vals
    vals = wirevals()
    tw = [w for w in range(len(vals)) if list(vals[w]) == lab]
    nw = [w for w in range(len(vals)) if list(vals[w]) == [1 - x for x in lab]]
    print('gates:', gates)
    print('T wire:', tw, 'notT wire:', nw)
    print('VERIFIED' if tw and nw else 'REPLAY FAILED')
    open(f'/tmp/model_g{G}_' + str(sys.argv[2] if len(sys.argv)>2 else 'cad') + '.txt', 'w').write(repr({'gates': gates, 'T': tw, 'nT': nw}))
