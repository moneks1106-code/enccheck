# Example: lower bound written with the upper bound

Source: a suggested snippet in a public PySAT discussion,
https://github.com/pysathq/pysat/issues/177#issuecomment-2259730279

| File | What it is |
|:--|:--|
| `comment.txt` | the two `atmost` constraints of the suggested snippet (`k={W}-{U}` in the second one) |
| `fixed.txt` | corrected: `k={W}-{L}` |
| `upper_only.txt` | a different mistake for comparison: the lower bound is missing (too loose) |
| `*_L3_U5.cnf` | the same constraints translated to CNF with auxiliary variables (`enccheck.py encode`), bounds 3..5 |

Try:

```
python ../../enccheck.py check --weights 3,3,3,3 --lower 4 --upper 5 --constraints comment.txt   # original numbers: equivalent (both UNSAT)
python ../../enccheck.py check --weights 3,3,3,3 --lower 3 --upper 5 --constraints comment.txt   # 4 valid settings rejected
python ../../enccheck.py check --weights 3,3,3,3 --lower 3 --upper 6 --constraints comment.txt   # both SAT, still different
python ../../enccheck.py check --weights 3,3,3,3 --lower 3 --upper 5 --cnf comment_L3_U5.cnf     # same result on the CNF
python ../../enccheck.py sweep --weights 3,3,3,3 --constraints comment.txt                     # 66 of 91 bound pairs differ
```
