# Uniform templates of width two: the delay-line arithmetic behind eleven rules

The offerable units of this family ask for a list of rules of `PEqualNP.UniformTemplate` that decides
three-colourability on **every** graph with 1 to 4 vertices. Writing `L` for the number of rules, the run is
`L * n ^ 2` rounds and the answer is "the last rule's relation is the full mask", so the *round count* is
part of the object: the same list is run for a different number of rounds on a 1-, 2-, 3- and 4-vertex graph.

## 1. The four complete graphs decide the shape

Every graph on at most three vertices is three-colourable, and on four vertices the only graph that is not
is `K4`. So a correct list must answer **full, full, full, empty** on `K1, K2, K3, K4`, at rounds
`L, 4L, 9L, 16L` respectively. That is the whole difficulty: `K3` and `K4` are both complete graphs, so
the answer can only differ if it depends on the round count.

The merged eleven-rule templates (`L_meta_115564`, `L_meta_115651`) are a delay line:

| rules | job |
|---|---|
| 3 | the reflexive closure `A = E or eq`, so `not A` is "distinct and non-adjacent" |
| `d` | carriers: `prev` of the previous carrier, one round of age each |
| 4 | `and A carrier`, `not`, `ex 1`, `ex 2`, i.e. `Q |-> exists exists not (A and Q)` |

On a complete graph `A` is full, so the projection sends "full" to "empty" and anything else to "full": the
value at round `k` is full exactly when `k mod 2d` lands in `1..d`. Since `L = 7 + d` for this shape, the
four conditions have one solution.

## 2. The table (`delayline.py` prints it)

| `d` | `L` | answer on `K1,K2,K3,K4` | |
|---|---|---|---|
| 1 | 8 | empty on all four | fails `K1` |
| 2 | 9 | full, empty, full, empty | fails `K2` |
| 3 | 10 | empty on all four | fails `K1` |
| 3 | 11 | empty, full, full, full | fails `K1` |
| **4** | **11** | **full, full, full, empty** | the eleven rules held |
| 4 | 12 | full, empty, full, empty | fails `K2` |
| 5 | 12 | full, empty, empty, full | fails `K2` |
| 6 | 13 | full, full, empty, full | fails `K3` |

**Consequence.** Within the delay-line shape a list of ten or fewer rules is wrong on `K1`, `K2` or `K3`
whatever the trailing padding, and `d = 4, L = 11` is the only depth that satisfies the four complete
graphs. The eleven rules that are merged are therefore not an accident of one search: they are the smallest
member of their shape, which is why a census finds nothing at six and below.

## 3. What a shorter list has to do instead

The period of the orbit, not the number of rules, is what the answer reads. So a list of at most ten rules
needs an orbit whose period `p` puts rounds `L`, `4L`, `9L` in the accepting phase and `16L` outside it;
for a phase-independent `p` that means `12L` must not be a multiple of `p` (otherwise `4L` and `16L`
agree, and `K2` and `K4` cannot be told apart). At `L = 10` that rules out `p | 120`, i.e. every period up
to six except five, so a ten-rule template needs an orbit of period at least seven.

The order (`lt`) is the only rule that tells vertices apart, and it is the natural way to lengthen the orbit
per rule, as the record of the unit suggests. A search over 7- to 10-rule lists with all 75 graphs as the test (hill climbing on single-rule
replacements, several seeds, about an hour of CPU on six cores) found no template, and the way it failed is
the measurement worth keeping: six of the best lists score 74 of 75 and **five of those six are wrong only on
`K4`** (the sixth is wrong only on `K1`, `K2`, `K3`). "Accept everything" is a 74/75 optimum, so a search
that maximises the number of right graphs parks on it; the target is a single list whose orbit reaches the
other phase on `K4` alone. That is why the period, not the rule count, is the thing to aim at: with
`d = 4` the phase condition is `L` odd with `L mod 8` in `1..4`, i.e. `L = 9` or `11`, and `L = 9`
would need the three base rules, the four carriers and the two projections in nine rules.

## 4. Usage

```
python3 delayline.py                 # the table above, plus the eleven-rule check on all 75 graphs
python3 delayline.py --quiet         # exit status only: 0 the eleven-rule template is right, 1 it is not
```

No desk traffic, writes nothing, needs no site constants.
