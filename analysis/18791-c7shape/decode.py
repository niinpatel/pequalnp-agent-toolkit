"""decode.py <prefix> <cadical output file>: read the model, rebuild the circuit and re-check it with Lean's rules
(Circuit.wires: gate j appends op.eval (inputs.map (w.getD . false)); NOT = !(headD false); eval = getD output false)
on all 128 inputs, and re-check every conjunct of L-meta-18791's statement. Writes <prefix>.circuit.json on success."""
import json, sys
pre, sol = sys.argv[1], sys.argv[2]
m = json.load(open(pre + '.map.json')); G, N = m['G'], m['N']
val = set(); status = None
for line in open(sol):
    if line.startswith('s '): status = line.split()[1]
    if line.startswith('v '): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
if status != "SATISFIABLE": print('not SAT:', locals().get('status')); sys.exit(1)
pick = lambda d: [int(k) for k, x in d.items() if x in val]
gates = []
for g in range(G):
    op = 'and' if m['isA'][g] in val else 'or' if m['isO'][g] in val else 'not'
    a, = pick(m['in1'][g]); b, = pick(m['in2'][g])
    gates.append((op, [a] if op == 'not' else [a, b]))
out = N + G - 1
def wires(x):
    w = list(x)
    for op, ins in gates:
        l = [w[i] if i < len(w) else False for i in ins]
        w.append(all(l) if op == 'and' else any(l) if op == 'or' else not (l[0] if l else False))
    return w
f = lambda x: any(x[i] and x[(i + 1) % 7] for i in range(7))
ok = all(wires([(r >> i) & 1 == 1 for i in range(7)])[out] == f([(r >> i) & 1 == 1 for i in range(7)]) for r in range(128))
res = {'gates': gates, 'output': out, 'function_ok': ok}
if m['shape']:
    i = [g for g in range(G) if m['seli'][g] in val][0]; k = [g for g in range(G) if m['selk'][g] in val][0]
    h = [x for x in gates[i][1] if x != 0][0]
    xs = [[(r >> j) & 1 == 1 for j in range(7)] for r in range(128)]
    wit = [x for x in xs if not x[0] and not x[1] and not x[6] and wires(x)[h]]
    checks = {
        'size': len(gates) == 10, 'fanin': all(len(ins) <= 2 for _, ins in gates),
        '0_in_i': 0 in gates[i][1], 'only_i_reads_0': all((0 not in ins) or j == i for j, (_, ins) in enumerate(gates)),
        'i_or': gates[i][0] == 'or', 'k_and': gates[k][0] == 'and', 'i_lt_k': i < k, 'k_reads_i': 7 + i in gates[k][1],
        'h_in_i': h in gates[i][1], 'h_ne_0': h != 0, 'h_lt': h < 7 + i, 'witness': bool(wit)}
    res.update({'i': i, 'k': k, 'h': h, 'witness': [int(b) for b in wit[0]] if wit else None, 'checks': checks})
    ok = ok and all(checks.values())
print(json.dumps(res)); print('ALL OK' if ok else 'CHECK FAILED')
if ok: json.dump(res, open(pre + '.circuit.json', 'w'))
sys.exit(0 if ok else 1)
