import json, sys
T = 18383428765057216224
N = 6
gates = [tuple(g) for g in json.loads(open(sys.argv[1]).read())]
def evaluate(x):
    w = list(x)
    for (k, p, q) in gates:
        a = w[p] if p < len(w) else False
        b = w[q] if q < len(w) else False
        if k == 'and': w.append(a and b)
        elif k == 'or': w.append(a or b)
        else: w.append(not a)
    return w
bad = []
for r in range(64):
    x = [(r >> i) & 1 == 1 for i in range(N)]
    w = evaluate(x)
    out = w[(N + len(gates) - 1)]
    if bool(out) != bool((T >> r) & 1):
        bad.append(r)
print("gates:", len(gates), "mismatches:", len(bad), bad[:5])
# which gates are actually needed for the output wire?
out_wire = N + len(gates) - 1
needed = set()
stack = [out_wire]
while stack:
    i = stack.pop()
    if i in needed: continue
    needed.add(i)
    if i >= N:
        k, p, q = gates[i - N]
        stack += [p, q]
used = sorted(i for i in needed if i >= N)
print("wires needed from gates:", len(used), "-> gate idx", [i - N for i in used])
