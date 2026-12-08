"""Tests for enccheck. Run from the project folder:  python -m unittest discover -s tests -v"""
import io
import itertools
import json
import os
import random
import sys
import tempfile
import unittest
from contextlib import redirect_stdout, redirect_stderr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import enccheck as ec  # noqa: E402

EX = os.path.join(ROOT, "examples", "pysat177")


def brute_allows(clauses, switch_vars, mask, nvars):
    """Reference: try every assignment of the non-switch variables."""
    base = {v: bool((mask >> i) & 1) for i, v in enumerate(switch_vars)}
    aux = [v for v in range(1, nvars + 1) if v not in base]
    for vals in itertools.product((False, True), repeat=len(aux)):
        a = dict(base)
        a.update(zip(aux, vals))
        if all(any(a[abs(l)] == (l > 0) for l in c) for c in clauses):
            return True
    return False


def solver_allows(clauses, switch_vars, mask, nvars):
    s = ec.Solver(nvars, clauses, set(switch_vars))
    ok, info = s.solve([v if (mask >> i) & 1 else -v for i, v in enumerate(switch_vars)])
    return ok, info


def run(*argv):
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = ec.main(list(argv))
    return code, out.getvalue(), err.getvalue()


def write(tmp, name, text, encoding="utf-8"):
    path = os.path.join(tmp, name)
    with open(path, "w", encoding=encoding, newline="\n") as f:
        f.write(text)
    return path


class TestEncoder(unittest.TestCase):
    def test_atmost_atleast_equals_exhaustive(self):
        rnd = random.Random(1)
        for _ in range(300):
            n = rnd.randint(1, 5)
            w = [rnd.choice([-3, -2, -1, 0, 1, 2, 3, 4, 5]) for _ in range(n)]
            lits = [v if rnd.random() < 0.7 else -v for v in range(1, n + 1)]
            k = rnd.randint(-4, 12)
            c = ec.Constraint(rnd.choice(["atmost", "atleast", "equals"]), lits, w, k)
            top, clauses = ec.encode([c], n)
            s = ec.Solver(top, clauses, set(range(1, n + 1)))
            for mask in range(2 ** n):
                ok, _ = s.solve([v if (mask >> (v - 1)) & 1 else -v for v in range(1, n + 1)])
                self.assertEqual(c.holds(mask), ok, (c.describe(), mask))

    def test_encoder_against_aux_brute_force(self):
        rnd = random.Random(2)
        for _ in range(40):
            n = rnd.randint(1, 4)
            w = [rnd.randint(1, 3) for _ in range(n)]
            k = rnd.randint(0, 5)
            top, clauses = ec.encode([ec.Constraint("atmost", list(range(1, n + 1)), w, k)], n)
            if top - n > 12:
                continue
            for mask in range(2 ** n):
                ok, _ = solver_allows(clauses, list(range(1, n + 1)), mask, top)
                self.assertEqual(ok, brute_allows(clauses, list(range(1, n + 1)), mask, top))

    def test_encode_refuses_too_few_switches(self):
        c = ec.Constraint("atmost", [1, 2, 3, 4], None, 2)
        with self.assertRaises(ec.InputError):
            ec.encode([c], 2)


class TestSolver(unittest.TestCase):
    def test_matches_brute_force_and_models_are_valid(self):
        rnd = random.Random(3)
        for _ in range(600):
            n, aux = rnd.randint(1, 3), rnd.randint(0, 6)
            nv = n + aux
            clauses = [tuple(rnd.choice([1, -1]) * rnd.randint(1, nv) for _ in range(rnd.randint(0, 3)))
                       for _ in range(rnd.randint(0, 14))]
            sv = rnd.sample(range(1, nv + 1), n)            # switches anywhere, not only 1..n
            s = ec.Solver(nv, clauses, set(sv))
            for mask in range(2 ** n):
                ok, info = s.solve([v if (mask >> i) & 1 else -v for i, v in enumerate(sv)])
                self.assertEqual(ok, brute_allows(clauses, sv, mask, nv), (clauses, sv, mask))
                if ok:
                    a = {v: bool((mask >> i) & 1) for i, v in enumerate(sv)}
                    a.update(info)
                    for v in range(1, nv + 1):
                        a.setdefault(v, False)
                    self.assertTrue(all(any(a[abs(l)] == (l > 0) for l in c) for c in clauses))

    def test_no_recursion_limit(self):
        clauses = [(2 * i + 2, 2 * i + 3) for i in range(30000)]      # many independent aux clauses
        s = ec.Solver(60002, clauses, {1})
        self.assertTrue(s.solve([1])[0])
        self.assertTrue(s.solve([-1])[0])


class TestPySAT177(unittest.TestCase):
    def test_original_bounds_hide_the_bug(self):
        code, out, _ = run("check", "--weights", "3,3,3,3", "--lower", "4", "--upper", "5",
                           "--constraints", os.path.join(EX, "comment.txt"))
        self.assertEqual(code, 0)
        self.assertIn("both sides are unsatisfiable", out)

    def test_counterexample_lower_3(self):
        code, out, _ = run("check", "--weights", "3,3,3,3", "--lower", "3", "--upper", "5",
                           "--constraints", os.path.join(EX, "comment.txt"), "--json")
        self.assertEqual(code, 1)
        r = json.loads(out)
        self.assertEqual((r["rule_allows"], r["encoding_allows"], r["too_strict"], r["too_loose"]), (4, 0, 4, 0))
        self.assertTrue(all(ex["weighted_sum"] == 3 for ex in r["examples"]))
        self.assertEqual(r["examples"][0]["bits"], "1000")          # x1 first

    def test_both_sat_but_different(self):
        code, out, _ = run("check", "--weights", "3,3,3,3", "--lower", "3", "--upper", "6",
                           "--constraints", os.path.join(EX, "comment.txt"))
        self.assertEqual(code, 1)
        self.assertIn("would NOT reveal", out)

    def test_fixed_is_equivalent(self):
        self.assertEqual(run("check", "--weights", "3,3,3,3", "--lower", "3", "--upper", "5",
                             "--constraints", os.path.join(EX, "fixed.txt"))[0], 0)

    def test_sweep_numbers(self):
        code, out, _ = run("sweep", "--weights", "3,3,3,3", "--constraints", os.path.join(EX, "comment.txt"), "--json")
        s = json.loads(out)["stats"]
        self.assertEqual(code, 1)
        self.assertEqual((s["pairs"], s["equivalent"], s["equivalent_both_unsat"], s["encoding_rejects_all_valid"],
                          s["encoding_accepts_but_rule_unsat"], s["both_sat_but_different"]), (91, 25, 12, 44, 0, 22))
        code, out, _ = run("sweep", "--weights", "3,3,3,3", "--constraints", os.path.join(EX, "fixed.txt"), "--json")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out)["stats"]["equivalent"], 91)

    def test_cnf_path_agrees_with_constraint_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            for L in range(0, 13):
                for U in range(L, 13):
                    for name in ("comment", "fixed", "upper_only"):
                        cnf = os.path.join(tmp, f"{name}.cnf")
                        args = ["--weights", "3,3,3,3", "--lower", str(L), "--upper", str(U)]
                        self.assertEqual(run("encode", *args, "--constraints", os.path.join(EX, f"{name}.txt"),
                                             "-o", cnf)[0], 0)
                        c1, o1, _ = run("check", *args, "--constraints", os.path.join(EX, f"{name}.txt"), "--json")
                        c2, o2, _ = run("check", *args, "--cnf", cnf, "--json")
                        r1, r2 = json.loads(o1), json.loads(o2)
                        self.assertEqual(c1, c2)
                        for key in ("rule_allows", "encoding_allows", "too_strict", "too_loose"):
                            self.assertEqual(r1[key], r2[key], (name, L, U, key))


class TestOptions(unittest.TestCase):
    def test_switch_vars_and_rule_cnf(self):
        with tempfile.TemporaryDirectory() as tmp:
            # at most one of 3, switches are variables 5,6,7; variable 1 is an unused aux
            enc = write(tmp, "amo.cnf", "p cnf 7 3\n-5 -6 0\n-5 -7 0\n-6 -7 0\n")
            self.assertEqual(run("check", "--switches", "3", "--atmost", "1", "--cnf", enc,
                                 "--switch-vars", "5-7")[0], 0)
            code, out, _ = run("check", "--switches", "3", "--atmost", "1", "--cnf", enc)
            self.assertEqual(code, 1)
            self.assertIn("occur in no clause", out)
            bad = write(tmp, "amo_bad.cnf", "p cnf 3 2\n-1 -2 0\n-1 -3 0\n")
            ref = write(tmp, "amo_ref.cnf", "p cnf 3 3\n-1 -2 0\n-1 -3 0\n-2 -3 0\n")
            code, out, _ = run("check", "--switches", "3", "--rule-cnf", ref, "--cnf", bad)
            self.assertEqual(code, 1)
            self.assertIn("too loose", out)

    def test_shorthands_and_defaults(self):
        with tempfile.TemporaryDirectory() as tmp:
            ref = os.path.join(tmp, "ex2.cnf")
            self.assertEqual(run("encode", "--switches", "5", "--exactly", "2", "-o", ref)[0], 0)
            self.assertEqual(run("check", "--switches", "5", "--exactly", "2", "--cnf", ref)[0], 0)
            self.assertEqual(run("check", "--switches", "5", "--lower", "2", "--upper", "2", "--cnf", ref)[0], 0)
            self.assertEqual(run("check", "--switches", "5", "--atmost", "2", "--cnf", ref)[0], 1)

    def test_switches_comment_must_match(self):
        with tempfile.TemporaryDirectory() as tmp:
            ref = os.path.join(tmp, "r.cnf")
            run("encode", "--weights", "3,3,3,3", "--lower", "3", "--upper", "5", "-o", ref)
            code, _, err = run("check", "--weights", "3,3,3", "--lower", "3", "--upper", "5", "--cnf", ref)
            self.assertEqual(code, 2)
            self.assertIn("switches: variables 1..4", err)

    def test_negative_weights_on_command_line(self):
        code, out, _ = run("check", "--weights", "-3,2", "--lower", "-3", "--upper", "0",
                           "--constraints", os.path.join(EX, "..", "pysat177", "fixed.txt"))
        self.assertEqual(code, 2)                       # fixed.txt uses 4 switches: input error, not a crash

    def test_first_stops_early(self):
        code, out, _ = run("check", "--weights", "3,3,3,3", "--lower", "3", "--upper", "5",
                           "--constraints", os.path.join(EX, "comment.txt"), "--first", "--json")
        r = json.loads(out)
        self.assertEqual(code, 1)
        self.assertFalse(r["complete"])
        self.assertEqual(r["too_strict"] + r["too_loose"], 1)


class TestInputs(unittest.TestCase):
    def test_placeholder_arithmetic_and_brackets(self):
        cons = ec.parse_constraints("atmost lits=[1, 2] weights=[2, 3] k=({W}-{L})*1+0", {"W": 5, "L": 2})
        self.assertEqual((cons[0].lits, cons[0].k), ([1, 2], 3))

    def test_rejects_code_and_gives_hint(self):
        for expr in ("__import__('os')", "sum(weights)-upperbound", "1" + "+1" * 2000):
            with self.assertRaises(ec.InputError):
                ec.parse_constraints(f"atmost lits=1 k={expr}", {})

    def test_errors_name_file_and_line(self):
        with self.assertRaises(ec.InputError) as cm:
            ec.parse_constraints("# x\natmost lits=1 2 weights=1 k=1\n", {}, "f.txt")
        self.assertIn("f.txt, line 2", str(cm.exception))

    def test_bad_inputs_exit_2_not_crash(self):
        with tempfile.TemporaryDirectory() as tmp:
            cases = [
                ("check", "--weights", "1,1", "--lower", "1", "--upper", "1"),
                ("check", "--weights", "x", "--lower", "1", "--upper", "1", "--constraints", os.path.join(EX, "comment.txt")),
                ("check", "--weights", "3,3", "--lower", "0", "--upper", "3", "--constraints", os.path.join(EX, "comment.txt")),
                ("check", "--weights", "1,1", "--lower", "0", "--upper", "1", "--cnf", write(tmp, "h.cnf", "p cnf x 2\n1 2 0\n")),
                ("check", "--weights", "1,1", "--lower", "0", "--upper", "1", "--constraints",
                 write(tmp, "l.txt", "# comment \xe4\xf6\natmost lits=1 2 k=1\n", encoding="latin-1")),
                ("encode", "--weights", "1,1", "--lower", "0", "--upper", "1", "-o", os.path.join(tmp, "no", "such", "dir.cnf")),
                ("encode", "--switches", "2", "--constraints", write(tmp, "a.txt", "atmost lits=1 2 3 4 k=2\n")),
                ("check", "--rule", write(tmp, "r.txt", "atmost lits=1 2 k=1\n"), "--cnf", write(tmp, "c.cnf", "-1 -2 0\n")),
                ("sweep", "--weights", "3,3,3,3", "--constraints", os.path.join(EX, "comment.txt"), "--min-bound", "9", "--max-bound", "3"),
            ]
            for argv in cases:
                code, _, err = run(*argv)
                self.assertEqual(code, 2, (argv, err))
                self.assertIn("enccheck: error:", err)
            # an empty clause is valid input: it is always false, so the encoding allows nothing
            code, out, err = run("check", "--weights", "1,1", "--lower", "0", "--upper", "1",
                                 "--constraints", write(tmp, "e.txt", "clause 0\n"))
            self.assertEqual((code, err), (1, ""))
            self.assertIn("REJECTS 3", out)

    def test_bom_and_utf16_files_are_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            text = "atmost lits=1 2 3 4 weights=3 3 3 3 k={U}\natmost lits=-1 -2 -3 -4 weights=3 3 3 3 k={W}-{L}\n"
            for enc in ("utf-8-sig", "utf-16"):
                path = write(tmp, f"f_{enc}.txt", text, encoding=enc)
                self.assertEqual(run("check", "--weights", "3,3,3,3", "--lower", "3", "--upper", "5",
                                     "--constraints", path)[0], 0, enc)

    def test_dimacs_header_lines_and_count_warning(self):
        cnf = ec.parse_dimacs("c hi\np cnf 3 3\n1 -2\n 0 3 0\n")
        self.assertEqual((cnf.nvars, cnf.clauses, cnf.lines, cnf.declared), (3, [(1, -2), (3,)], [3, 4], 3))
        with tempfile.TemporaryDirectory() as tmp:
            path = write(tmp, "t.cnf", "p cnf 2 3\n-1 -2 0\n")
            code, out, _ = run("check", "--switches", "2", "--atmost", "1", "--cnf", path)
            self.assertEqual(code, 0)
            self.assertIn("announces 3 clauses", out)

    def test_encode_comment_has_no_full_path(self):
        code, out, _ = run("encode", "--weights", "3,3,3,3", "--lower", "3", "--upper", "5",
                           "--constraints", os.path.join(EX, "fixed.txt"))
        self.assertEqual(code, 0)
        self.assertIn("translation of fixed.txt", out)
        self.assertNotIn(ROOT, out)



class TestEdgeCases(unittest.TestCase):
    """Edge cases: switch numbering, empty files, JSON fields, unusual input."""

    def test_switch_beyond_the_file_variables(self):
        with tempfile.TemporaryDirectory() as tmp:
            amo4 = write(tmp, "amo4.cnf", "p cnf 4 6\n-1 -2 0\n-1 -3 0\n-1 -4 0\n-2 -3 0\n-2 -4 0\n-3 -4 0\n")
            code, out, err = run("check", "--switches", "5", "--atmost", "1", "--cnf", amo4, "--json")
            r = json.loads(out)
            self.assertEqual((code, err, r["too_loose"], r["too_strict"]), (1, "", 4, 0))
            self.assertTrue(any("x5 occur in no clause" in w for w in r["warnings"]))
            noheader = write(tmp, "x1.cnf", "1 0\n")
            self.assertEqual(run("check", "--switches", "2", "--atleast", "1", "--cnf", noheader)[0], 1)
            self.assertEqual(run("check", "--switches", "2", "--atleast", "1", "--cnf", noheader,
                                 "--switch-vars", "1,7")[0], 1)
            empty = write(tmp, "empty.cnf", "")
            code, out, _ = run("check", "--switches", "3", "--atmost", "1", "--cnf", empty)
            self.assertEqual(code, 1)
            self.assertIn("contains no clauses", out)

    def test_bracket_only_lines(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(tmp, "b.txt", "atmost lits=1 2 3 4 weights=3 3 3 3 k={U}\n]\n,\n")
            self.assertEqual(run("check", "--weights", "3,3,3,3", "--lower", "0", "--upper", "5",
                                 "--constraints", path)[0], 0)

    def test_irrelevant_auxiliary_variables_are_not_searched(self):
        import time
        m = 60
        a = list(range(3, m + 3))
        b, c = m + 3, m + 4
        cl = [(1, a[i], a[i + 1]) for i in range(m - 1)]
        cl += [(-1, -2, b, c), (-1, -2, b, -c), (-1, -2, -b, c), (-1, -2, -b, -c)]
        with tempfile.TemporaryDirectory() as tmp:
            text = f"p cnf {c} {len(cl)}\n" + "".join(" ".join(map(str, x)) + " 0\n" for x in cl)
            path = write(tmp, "irr.cnf", text)
            t0 = time.time()
            self.assertEqual(run("check", "--switches", "2", "--atmost", "1", "--cnf", path)[0], 0)
            self.assertLess(time.time() - t0, 5)

    def test_huge_header_uses_little_memory(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(tmp, "big.cnf", "p cnf 4000000 1\n-1 -2 0\n")
            self.assertEqual(run("check", "--switches", "2", "--atmost", "1", "--cnf", path)[0], 0)

    def test_aux_vars_in_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(tmp, "aux.cnf", "p cnf 5 3\n1 2 0\n-1 3 4 0\n5 -3 0\n")
            code, out, _ = run("check", "--switches", "2", "--atleast", "1", "--cnf", path,
                               "--switch-vars", "2,4", "--json")
            self.assertEqual(json.loads(out)["aux_vars"], {"encoding": "1,3,5"})

    def test_sweep_rejects_unused_options(self):
        self.assertEqual(run("sweep", "--weights", "3,3,3,3", "--exactly", "3",
                             "--constraints", os.path.join(EX, "comment.txt"))[0], 2)
        self.assertEqual(run("sweep", "--weights", "3,3,3,3", "--switches", "5",
                             "--constraints", os.path.join(EX, "comment.txt"))[0], 2)

    def test_first_does_not_claim_satisfiability(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(tmp, "t.txt", "clause 1 -1\n")
            code, out, _ = run("check", "--switches", "2", "--atleast", "1", "--constraints", path, "--first", "--json")
            r = json.loads(out)
            self.assertEqual((r["complete"], r["rule_sat"], r["encoding_sat"]), (False, None, None))
            code, out, _ = run("check", "--switches", "2", "--atleast", "1", "--constraints", path, "--first")
            self.assertIn("checked so far", out)

    def test_switch_vars_against_comment_warns(self):
        code, out, _ = run("check", "--switches", "5", "--atmost", "2", "--cnf",
                           os.path.join(EX, "range_L3_U5.cnf"), "--switch-vars", "1-5", "--show", "0")
        self.assertIn("the file says its switches are variables 1..4", out)

    def test_rule_switch_vars(self):
        def naive(sw):
            return ([(-a, -b, -c) for a, b, c in itertools.combinations(sw, 3)]
                    + [tuple(x) for x in itertools.combinations(sw, 5)])

        def text(nv, cl):
            return f"p cnf {nv} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
        with tempfile.TemporaryDirectory() as tmp:
            r = naive(range(1, 7))
            e = naive(range(11, 17)) + [(1, 2, 3)]
            rule = write(tmp, "r.cnf", text(6, r))
            enc = write(tmp, "e.cnf", text(16, e))
            bad = write(tmp, "b.cnf", text(16, e[1:]))
            args = ["check", "--switches", "6", "--rule-cnf", rule, "--rule-switch-vars", "1-6", "--switch-vars", "11-16"]
            self.assertEqual(run(*args, "--cnf", enc)[0], 0)
            self.assertEqual(run(*args, "--cnf", bad)[0], 1)

    def test_spaces_around_equals_and_negative_terms(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(tmp, "s.txt", "atmost lits = [1, 2, 3, 4] weights = [-3, 2, 4, -1] k = 3\n")
            code, out, _ = run("check", "--weights", "-3,2,4,-1", "--atmost", "3", "--constraints", path)
            self.assertEqual(code, 0)
            self.assertIn("-3*x1 + 2*x2 + 4*x3 - 1*x4", out)


if __name__ == "__main__":
    unittest.main()
