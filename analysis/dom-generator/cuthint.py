#!/usr/bin/env python3
"""The three admissible refutation reasons of the sliced-domain framework, ported to Python.

`bar` refutes a bank by showing every predecessor is already dead, and the framework admits exactly three ways
to be dead at level `s`. `nexthop.py` could classify the first two and only *attribute* the rest, because the
predicate reaches into `runChoices` (a pool builder inside the Lean file) and into the symmetry
canonicalisation. This module ports all three, so a predecessor is confirmed rather than attributed:

  scr      the `value6` potential (`nexthop.py`; the pool code proves the bank's score is below the goal's)
  cutHitH  the bank's restriction to a smaller cofactor is already refuted there - `checkCutEntry` runs a
           p-gate program (`runChoices`, 10 bits per gate) from the sub-cofactor's roots and requires every
           wire of the bank to be available in that pool, under the level inequality
           `s + p < LSub + ws.countP (isConstB dSub)`
  foundH   the bank is a permutation of a state already listed at this level - the namespace's HT hash table
           is bisected for `hz seed ws`, then `isPerm` confirms it

Ported verbatim from the merged file, and two details have to be exact rather than plausible:

  * `ori` is not optional. `bar` evaluates both hint reasons on `cz = ori zs`, the symmetry image with the
    smallest hash, and `hk seed cz` is the key stored in the tables. Evaluating a raw predecessor against a
    canonical key silently loses hints - measured here: on `L_meta_10652` `S_79`, `S 6 0` has one predecessor
    that no raw-form test kills and that `foundH` kills exactly once `ori` is applied.
  * `bsr` is a *fixed-depth* bisection (`| 0, lo, _ => lo`), not a real search: `cidxH` gives it 4 levels, so
    the table lookup is approximate and the `chAt s i == h` equality is what rejects a wrong landing.
  * `hw256` is 32-bit hash arithmetic where Lean's `Nat` is unbounded, so the mask goes on *after* the sum of
    products, never between them.

Usage: cuthint.py FILE NAMESPACE [LEVEL [INDEX]]   (LEVEL/INDEX default to the deepest listed state, index 0)
Exit codes: 0 every predecessor confirmed dead, 1 one was not, 2 file or namespace not found.
"""
import os, re, sys, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('decode', os.path.join(HERE, 'decode.py'))
decode = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(decode)

M32 = (1 << 32) - 1
M52 = (1 << 52) - 1
M256 = (1 << 256) - 1


def fld(word, w, i):
    """`fld T w i`: the i-th w-bit field, with the framework's own masks."""
    mask = {32: M32, 52: M52, 256: M256}.get(w, (1 << w) - 1)
    return (word >> (w * i)) & mask


def bsr(read, h, f, lo, hi):
    """`bsr read h f lo hi`: f levels of bisection for the largest index with read i <= h, then lo."""
    while f > 0 and lo + 1 < hi:
        mid = (lo + hi) // 2
        if read(mid) <= h:
            lo, hi = mid, hi
        else:
            lo, hi = lo, mid
        f -= 1
    return lo


def hw256(seed, w):
    x = (((w & M32) ^ seed) * 2654435761 +
         (((w >> 32) & M32) ^ seed) * 2246822519 +
         (((w >> 64) & M32) ^ seed) * 3266489917 +
         (((w >> 96) & M32) ^ seed) * 668265263 +
         (((w >> 128) & M32) ^ seed) * 374761393 +
         (((w >> 160) & M32) ^ seed) * 1274126177 +
         (((w >> 192) & M32) ^ seed) * 2869860233 +
         (((w >> 224) & M32) ^ seed) * 1640531527) & M32
    y = ((x ^ (x >> 16)) * 2246822519) & M32
    return ((y ^ (y >> 13)) * 3266489917) & M32


def hz(seed, ws):
    """`hz seed ws`: the sum of the per-wire hashes, unmasked (it is masked once, by `hk`)."""
    return sum(hw256(seed, w) for w in ws)


def hk(seed, ws):
    return hz(seed, ws) & M32


def move_bits(tag, d, w):
    """`moveBits tag d w`: bits under `tag` move up by d, bits under `tag <<< d` move down by d."""
    return (((w & tag) << d) | ((w >> d) & tag) |
            (w ^ ((w & tag) | (w & (tag << d)))))


def apply_moves(ms, w):
    for tag, d in ms:
        w = move_bits(tag, d, w)
    return w


def ori(syms, ws):
    """`ori zs = pickMin 0 zs symsG zs (hk 0 zs)`: the symmetry image with the smallest hash, `zs` included."""
    best, best_h = list(ws), hk(0, ws)
    for ms in syms:
        img = [apply_moves(ms, w) for w in ws]
        h = hk(0, img)
        if h < best_h:
            best, best_h = img, h
    return best


def neg_d(d, a):
    return (a ^ M256) & d


def or_d(d, a, b):
    return (a | b) & d


def and_d(d, a, b):
    return (a & b) & d


def bin_d(d, is_or, a, b):
    """`binD d isOr a b`: the flag is named `isOr`, and true means OR (`if isOr then orD d a b else andD d a b`)."""
    return or_d(d, a, b) if is_or else and_d(d, a, b)


def is_const_b(d, w):
    v = w & d
    return v == 0 or v == d


def avail_b(d, bank, w):
    """`availB d bank w`: a constant on the domain, or equal on the domain to a wire already in the bank."""
    v = w & d
    return v == 0 or v == d or any((x & d) == v for x in bank)


def count_const(d, ws):
    return sum(1 for w in ws if is_const_b(d, w))


def run_choices(d, pool, p, bits):
    """`runChoices d pool p bits`: the Option monad made explicit - None is the framework's `none`."""
    pool = list(pool)
    while p > 0:
        code = bits & 1023
        op = code & 3
        ia = (code >> 2) & 15
        ib = (code >> 6) & 15
        if not (ia < len(pool) and (op == 2 or ib < len(pool))):
            return None
        a, b = pool[ia], (pool[ib] if ib < len(pool) else 0)
        pool.append(neg_d(d, a) if op == 2 else bin_d(d, op == 1, a, b))
        bits >>= 10
        p -= 1
    return pool


def check_cut_entry(d_sub, roots_sub, L_sub, s, ws, hint):
    p = (hint >> 8) & 15
    if not (s + p < L_sub + count_const(d_sub, ws)):
        return False
    pool = run_choices(d_sub, roots_sub, p, hint >> 12)
    if pool is None:
        return False
    return all(avail_b(d_sub, pool, w) for w in ws)


def parse_nat_arms(src, name):
    """`def CN : Nat → Nat | 4 => 1` -> {4: 1}."""
    block = re.search(r'^def %s : Nat → Nat\n((?:\s*\|[^\n]*\n)+)' % re.escape(name), src, re.M)
    out = {}
    for line in (block.group(1).split('\n') if block else []):
        m = re.match(r'\s*\|\s*(\d+)\s*=>\s*(\d+)\s*$', line)
        if m:
            out[int(m.group(1))] = int(m.group(2))
    return out


def parse_two_arg_arms(src, name):
    """`def CH : Nat → Nat → Nat | 5, 0 => 0x..` -> {(5, 0): int}."""
    block = re.search(r'^def %s : Nat → Nat → Nat\n((?:\s*\|[^\n]*\n)+)' % re.escape(name), src, re.M)
    out = {}
    for line in (block.group(1).split('\n') if block else []):
        m = re.match(r'\s*\|\s*(\d+),\s*(\d+)\s*=>\s*0x([0-9a-fA-F]+)\s*$', line)
        if m:
            out[(int(m.group(1)), int(m.group(2)))] = int(m.group(3), 16)
    return out


def parse_syms(src):
    """`def symsG : List (List (Nat × Nat)) := [[(0xc0.., 2)], ...]` -> the move sets (may span one line)."""
    m = re.search(r'^def symsG : List \(List \(Nat × Nat\)\) :=\s*(\[[\s\S]*?)\n(?=theorem|def |private|--|\Z)',
                  src, re.M)
    if not m:
        return []
    return [[(int(a, 16), int(b)) for a, b in re.findall(r'\(0x([0-9a-fA-F]+),\s*(\d+)\)', g)]
            for g in re.findall(r'\[([^\[\]]*)\]', m.group(1))]


def parse_dispatch(src):
    """The namespace's `checkCutByIdx` arms: byte -> (sub-namespace, LSub)."""
    block = re.search(r'^def checkCutByIdx \(s : Nat\) \(ws : List Nat\) \(hint : Nat\) : Bool :=\n'
                      r'\s*match hint &&& 255 with\n((?:\s*\|[^\n]*\n)+)', src, re.M)
    out = {}
    for line in (block.group(1).split('\n') if block else []):
        m = re.match(r'\s*\|\s*(\d+)\s*=>\s*checkCutEntry dom_(\d+) roots_\d+ (\d+) ', line)
        if m:
            out[int(m.group(1))] = (m.group(2), int(m.group(3)))
    return out


def covers_p(pairs, s, ws):
    """`coversP pairs s ws`: the bank separates every cut pair.

    A bank of exactly `s + 1` wires must separate *oriented* (false at `u`, true at `v`); a shorter bank only
    has to tell the two points apart. Failing this is a fourth, implicit reason to be dead: `coversP_ok` shows
    any `RunD` bank covers, so a bank that does not is not reachable - which is why `nextD_cov` prunes on it
    before `bar`'s predicate is ever consulted.
    """
    if len(ws) == s + 1:
        return all(any(not (w >> u) & 1 and (w >> v) & 1 for w in ws) for u, v in pairs)
    return all(any((((w >> u) ^ (w >> v)) & 1) for w in ws) for u, v in pairs)


class Hints:
    """One namespace's hint tables, hash table and symmetry moves."""

    def __init__(self, src, ns):
        self.ns = ns
        self.cert = decode.Cert(src, ns)
        body = decode.Cert.body(src, ns)
        if body is None:
            raise KeyError(ns)
        self.CN = parse_nat_arms(body, 'CN')
        self.CH = parse_two_arg_arms(body, 'CH')
        self.CV = parse_two_arg_arms(body, 'CV')
        self.HT = parse_two_arg_arms(body, 'HT')
        self.NN = decode.parse_nn(body)
        self.dispatch = parse_dispatch(body)
        self.syms = parse_syms(body)
        self.cdepth = self._depth(body, r'def cidxH \(s h : Nat\) : Nat := bsr \(chAt s\) h (\d+) 0 \(CN s\)')
        self.hdepth = self._depth(body, r'def idxH \(s h : Nat\) : Nat := bsr \(htAt s\) h (\d+) 0 \(NN s\)')
        self.sub = {}
        for byte, (sub_ns, L_sub) in self.dispatch.items():
            self.sub[byte] = (decode.parse_def(src, 'dom_' + sub_ns),
                              decode.parse_roots(src, 'roots_' + sub_ns), L_sub)
        self._cache = {}

    @staticmethod
    def _depth(body, pattern):
        m = re.search(pattern, body)
        return int(m.group(1)) if m else 1

    def ch_at(self, s, i):
        return fld(self.CH.get((s, i // 64), 0), 32, i % 64)

    def cv_at(self, s, i):
        return fld(self.CV.get((s, i // 32), 0), 52, i % 32)

    def ht_at(self, s, i):
        return fld(self.HT.get((s, i // 64), 0), 32, i % 64)

    def check_cut_by_idx(self, s, ws, hint):
        arm = self.dispatch.get(hint & 255)
        if arm is None:
            return False
        d_sub, roots_sub, L_sub = self.sub[hint & 255]
        return check_cut_entry(d_sub, roots_sub, L_sub, s, ws, hint)

    def cut_hit_h(self, s, h, ws):
        i = bsr(lambda k: self.ch_at(s, k), h, self.cdepth, 0, self.CN.get(s, 0))
        if not (i < self.CN.get(s, 0)) or self.ch_at(s, i) != h:
            return False
        return self.check_cut_by_idx(s, ws, self.cv_at(s, i))

    def found_h(self, s, h, ws):
        i = bsr(lambda k: self.ht_at(s, k), h, self.hdepth, 0, self.NN.get(s, 0))
        if not (i < self.NN.get(s, 0)) or self.ht_at(s, i) != h:
            return False
        return sorted(ws) == sorted(self.cert.state(s, i))

    def dead(self, s, bank, scr_fn):
        """`bar`'s reasoning on a level-`s` bank: the reason it is dead, or None if it is still live.

        `coversP` and `scr` see the raw bank; both hint reasons see `cz = ori zs` and are keyed by
        `hk seed cz`, seed 0.
        """
        if not covers_p(self.cert.pairs or [], s, bank):
            return 'no cover'
        if scr_fn(self.cert.dom, self.cert.goal, s, self.cert.pool or [], bank):
            return 'scr'
        cz = ori(self.syms, bank)
        h = hk(0, cz)
        if self.cut_hit_h(s, h, cz):
            return 'cut hint'
        if self.found_h(s, h, cz):
            return 'foundH'
        return None


def load(src, ns):
    return Hints(src, ns)


def main(argv):
    if not argv:
        print(__doc__.strip().split('\n\n')[-1], file=sys.stderr)
        return 2
    path = argv[0]
    if not os.path.isabs(path) and not os.path.exists(path):
        path = os.path.join(decode.CLONE, 'lean', 'PEqualNP', 'Outside', path)
    if not os.path.exists(path):
        print(f'no such file: {path}', file=sys.stderr)
        return 2
    src = open(path, 'r', errors='ignore').read()
    ns = argv[1][2:] if len(argv) > 1 and argv[1].startswith('S_') else (argv[1] if len(argv) > 1 else '')
    sys.path.insert(0, HERE)
    import nexthop
    try:
        c, h = decode.Cert(src, ns), load(src, ns)
    except KeyError:
        print(f'no S_{ns} namespace', file=sys.stderr)
        return 2
    print(f'{os.path.basename(path)} S_{ns}: CN {h.CN}, {len(h.dispatch)} dispatch arm(s), '
          f'HT levels {sorted(h.HT)}, {len(h.syms)} symmetry move set(s)')
    levels = sorted(c.nn)
    args = [a for a in argv[2:] if not a.startswith('--')]
    s = int(args[0]) if args else levels[-1]
    j = int(args[1]) if len(args) > 1 else 0
    if '--all' in argv:
        return 0 if nexthop.check_all(c, hints=h) else 1
    return 0 if nexthop.check(c, s, j, hints=h) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
