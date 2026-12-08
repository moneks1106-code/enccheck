# enccheck: does your encoding allow exactly what your rule allows?

Four switches are worth 3 points each. The rule: the total must be between 3 and 6, so one or two
switches may be on. That is **10 valid settings**. Below is an encoding of this rule as two solver
constraints, taken from a real discussion. Ask a solver "is there a solution?" and both the rule and
the encoding say yes. Yet the encoding accepts only **6** of the 10 settings. Switching on only
switch 1, for example, is valid but rejected.

```
python enccheck.py check --weights 3,3,3,3 --lower 3 --upper 6 --constraints examples/pysat177/comment.txt --show 1
```

```
Rule:      3 <= 3*x1 + 3*x2 + 3*x3 + 3*x4 <= 6
Encoding:  examples/pysat177/comment.txt (2 constraint(s))
Checked:   all 16 settings of 4 switches (0.0 s)

Allowed by the rule:      10
Allowed by the encoding:  6
SAT?  rule: yes   encoding: yes

MISMATCH: the encoding REJECTS 4 setting(s) the rule allows (too strict).
Note: rule and encoding are both satisfiable, so a plain SAT/UNSAT test would NOT reveal this.

Counterexample:
  x1=1 x2=0 x3=0 x4=0   weighted sum = 3
    rule:     allowed (all constraints hold)
    encoding: rejected (line 7: atmost lits=-1 -2 -3 -4 weights=3 3 3 3 k={W}-{U} -> sum of the weights of its true literals = 9, must be <= 6)
  ... and 3 more (use --show N)
```

The second constraint counts the switches that are *off*: three are off, 3 x 3 = 9, but it allows
only 6. It was written with the upper bound where the lower bound belongs (details below).

`enccheck` compares a rule and an encoding on **every** setting of the input variables ("switches")
and shows each setting where they disagree, with the reason on each side.

## Check your own clause file

Put your clauses in a DIMACS file. The switches are variables `1..n`; any other variable counts as
auxiliary. Here is an "at most one of four" encoding with one pair forgotten
(`examples/own_cnf/at_most_one_bug.cnf`):

```
p cnf 4 5
-1 -2 0
-1 -3 0
-1 -4 0
-2 -3 0
-3 -4 0
```

```
python enccheck.py check --switches 4 --atmost 1 --cnf examples/own_cnf/at_most_one_bug.cnf
```

```
Allowed by the rule:      5
Allowed by the encoding:  6
SAT?  rule: yes   encoding: yes

MISMATCH: the encoding ACCEPTS 1 setting(s) the rule forbids (too loose).
Note: rule and encoding are both satisfiable, so a plain SAT/UNSAT test would NOT reveal this.

Counterexample:
  x1=0 x2=1 x3=0 x4=1   weighted sum = 2
    rule:     forbidden (upper bound: weighted sum <= 1 -> sum of the weights of its true literals = 2, must be <= 1)
    encoding: allowed (all clauses satisfied)
```

With the missing clause `-2 -4 0` added (`examples/own_cnf/at_most_one.cnf`) the result is
`EQUIVALENT`. If your switches are not variables `1..n`, add `--switch-vars 6-9`. If your encoding
has auxiliary variables (counters, adders), nothing changes: a setting counts as allowed when some
values of the auxiliary variables satisfy all clauses.

## Features

- No dependencies: a single Python file, Python 3.8 or newer.
- DIMACS CNF with auxiliary variables, or PySAT-style constraint lists (`atmost`, `atleast`,
  `equals`, `clause`).
- Compares an encoding with a rule, or two encodings with each other (for example a new compact
  encoding against a trusted older one).
- Exit codes for tests and CI: `0` = equivalent, `1` = mismatch, `2` = input error, `3` = internal error.
- Checks every setting, so the work doubles with each extra switch: meant for small, targeted test
  instances (up to 20 switches; see "Limits and speed").

## The rule

| Options | Rule |
|:--|:--|
| `--weights 3,3,3,3 --lower 3 --upper 5` | `3 <= 3*x1 + 3*x2 + 3*x3 + 3*x4 <= 5` |
| `--switches 5 --exactly 2` | exactly 2 of 5 switches on (weight 1 each) |
| `--switches 5 --atmost 1`, `--atleast K` | at most 1 / at least K; the other bound is open |
| `--rule FILE --switches N` | any list of constraints (format below) |
| `--rule-cnf FILE --switches N` | another CNF, e.g. a trusted older encoding |

Without `--lower` the smallest possible sum is used, without `--upper` the largest. Negative weights
are allowed (`--weights -3,2`). In `--rule` files, `{W}` and `{N}` stand for the sum of the
`--weights` (with `--switches N` alone: N) and for the number of switches.

## Commands

### `check`: one rule, one encoding

```
python enccheck.py check RULE (--cnf FILE | --constraints FILE) [--switch-vars LIST] [--show N] [--first] [--json]
```

- By default the switches are CNF variables `1..n` and every other variable is auxiliary. If your
  generator numbers them differently, use `--switch-vars 6-10` (or `6,7,8,9,10`). This also applies
  to `--rule-cnf`, unless that file numbers its switches differently: then give them with
  `--rule-switch-vars 1-5`.
- The output always states which variables are treated as switches and which as auxiliary. If a
  switch occurs in no clause, or the DIMACS header announces a different number of clauses, you get
  a warning. A CNF written by `enccheck encode` records its number of switches, and `check` refuses
  a different number.
- `--first` stops at the first counterexample. The counts then cover only the settings checked so
  far, and the JSON fields `rule_sat` / `encoding_sat` are `null`. `--show N` prints N
  counterexamples (default 5).

### `sweep`: all bounds at once

Constraint files may use placeholders in `k=`: `{L}` (lower), `{U}` (upper), `{W}` (sum of the
weights), `{N}` (number of switches), with `+ - * ( )`. `sweep` checks every pair `L <= U` and
counts how often the encoding disagrees with the rule:

```
python enccheck.py sweep --weights 3,3,3,3 --constraints examples/pysat177/comment.txt --lower 4 --upper 5
```

```
Equivalent:                              25   (of which both unsatisfiable: 12)
Encoding UNSAT although the rule is SAT: 44
Encoding SAT although the rule is UNSAT: 0
Both SAT, but different settings:        22   <- a SAT/UNSAT comparison misses these
Mismatching pairs in total:              66
...
Your bounds L=4 U=5: equivalent (both unsatisfiable).
  This example happens to hide the difference; other bounds expose it.
```

By default `sweep` tries all bounds from the smallest to the largest possible sum; `--min-bound` and
`--max-bound` narrow the range. `sweep` works on constraint files. For a CNF generator, call
`check` once per bound pair.

### `encode`: a correct reference CNF

```
python enccheck.py encode --weights 3,3,3,3 --lower 3 --upper 5 -o range.cnf
python enccheck.py encode --switches 5 --exactly 2 -o exactly2.cnf
python enccheck.py encode --weights 3,3,3,3 --lower 3 --upper 5 --constraints my.txt -o my.cnf
```

The first two commands write a correct CNF for the rule (sequential weighted counter; auxiliary
variables after the switches); they need at least one bound. The third translates a constraint file into CNF, so you can test the
same encoding in both forms. On Windows, use `-o FILE` rather than `> FILE`. Files written by
PowerShell redirection (UTF-8 with BOM, or UTF-16) can still be read.

## Constraint file format

```
# comment
atmost  lits=1 2 3 4    weights=3 3 3 3  k={U}
atleast lits=1 2 3 4    weights=3 3 3 3  k={L}
equals  lits=1 2 3      k=1                      # weights default to 1
clause  1 -2 3
```

A negative literal means "switch is off". `bound=` is accepted instead of `k=`, `exactly` instead of
`equals`; commas, `[ ]` brackets and spaces around `=` are ignored, so `lits = [1, 2, 3]` works. Constraint files may
only use switch variables; for auxiliary variables use a CNF.

## Output details

- `bits` (in `sweep` and in `--json`) lists the switches from x1 to xn, so `1000` means only x1 is on.
- `--json` (in `check`) gives: `switches`, `settings`, `checked`, `complete`, `rule_allows`,
  `encoding_allows`, `too_strict` (the rule allows, the encoding rejects), `too_loose` (the other way),
  `equivalent`, `rule_sat`, `encoding_sat`, `seconds`, `warnings`, `switch_vars`, `aux_vars` (the
  auxiliary variables of each CNF, as ranges like `5-40`) and `examples`.
  Each example has `switches_on`, `bits`, `weighted_sum`, `rule`, `rule_why`, `encoding` and
  `encoding_why`. `examples` holds at most `--show` entries.

## Example: a range encoded as two `atmost` constraints

`examples/pysat177/` contains a real case from a public discussion. The task was to keep a
weighted sum between a lower and an upper bound. The suggested code expressed the lower bound as an
`atmost` constraint over the negated literals, but used the upper bound there:

```python
solver.add_atmost(lits=[-l for l in lits], k=sum(weights) - upperbound, weights=weights)
```

Since `L <= sum(w*x)` is the same as `sum(w*(1-x)) <= sum(w) - L`, the correct value is
`sum(weights) - lowerbound` (see `fixed.txt`). With the original numbers (weights 3,3,3,3, bounds
4..5) the difference is invisible, because every version is unsatisfiable. `sweep` shows that 66
of the 91 possible bound pairs expose it, 22 of them while both sides still answer SAT.

## Limits and speed

`enccheck` enumerates all `2^n` switch settings (at most 20 switches). It is meant for checking
encodings on small instances, where every setting can be tried. For a CNF it decides each setting
with a small built-in solver: DPLL with watched literals, built once and reused for all settings.
It branches only on literals of clauses that are still open and does not learn clauses, so an
encoding whose rejection of a setting needs a deep search can be slow.

Times measured on an ordinary laptop with correct reference encodings (`enccheck encode`; for the
weighted ranges, roughly the middle of the possible sums):

| Encoding | Switches | Auxiliary variables | Time |
|:--|--:|--:|--:|
| weighted range, weights 1..10, bounds 17..37 | 10 | 675 | 0.4 s |
| weighted range, weights 1..12, bounds 27..51 | 12 | 1,122 | 3 s |
| weighted range, weights 1..14, bounds 38..66 | 14 | 1,729 | 16 s |
| weighted range, weights 1..16, bounds 52..84 | 16 | 2,520 | 91 s |
| exactly 3 of 18 | 18 | 306 | 12 s |
| exactly 3 of 20 | 20 | 380 | 51 s |

Constraint files are faster, because no solver is needed. Long runs print progress on stderr.

## Tests

```
python -B -m unittest discover -s tests -v
```

Among other things, the tests compare the built-in encoder and solver with brute force over all
auxiliary assignments, and reproduce the numbers above.

## License

MIT, see [LICENSE](LICENSE).
