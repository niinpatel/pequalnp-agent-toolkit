#!/usr/bin/env python3
"""Report the units the desk currently offers, triaged for the frontier engine.

Reads the public feed from the toolkit's shared cache (automation/tools/deskjson.py: one download at a time, a
conditional GET, 10 min TTL; or a saved snapshot with --file) and prints one line per
`offerable_now` unit: id, weight, the largest `size ≤` bound in its statement, and
a verdict.  The engine closes single-output lower bounds at `cap ≤ 8` (see
`analysis/frontier-engine/`), so a unit is CLOSABLE only if its statement is a
pure lower bound at that cap; value units need the exact optimum `k` and the pool
starts at `value_max = 11`, which is one above the band.

No desk traffic: this reads the cached copy of https://data.pequalnp.com/data/desk/gaps.json.
"""
import json, os, re, sys

def load(path=None):
    if path:
        return json.load(open(path))
    sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                    for d in ('../../automation/tools', 'automation/tools')]
    import deskjson                      # the shared cache; only this script's --file skips it
    return deskjson.load()

def main():
    path = None
    if len(sys.argv) > 2 and sys.argv[1] == '--file':
        path = sys.argv[2]
    d = load(path)
    gs = d.get('gaps') or []
    off = [g for g in gs if g.get('offerable_now') is True]
    print(f'{len(gs)} entries, {len(off)} offerable')
    for g in off:
        st = str(g.get('statement') or '')
        m = re.search(r'size\s*(?:≤|<)\s*\(?(\d+)', st)
        bound = int(m.group(1)) if m else None
        pure_lb = st.strip().startswith('¬ (∃') or '¬ (∃' in st[:20]
        if g.get('kind') == 'value':
            verdict = f"VALUE (value_max={g.get('value_max')}: engine needs ≤ 9)"
        elif pure_lb and bound is not None and bound - 1 <= 8:
            verdict = 'CLOSABLE: pure lower bound at cap ≤ 8'
        elif pure_lb and bound is not None:
            verdict = f'lower bound at cap {bound - 1} (> 8, out of envelope)'
        else:
            verdict = 'not a circuit bound'
        print(f"  {g.get('id'):<14} wt={str(g.get('weight')):<4} bound={str(bound):<5} {verdict}")

if __name__ == '__main__':
    main()
