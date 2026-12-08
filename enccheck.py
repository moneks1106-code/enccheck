#!/usr/bin/env python3
"""enccheck - does your CNF / constraint encoding allow exactly what your rule allows?

Rule:      lower <= w1*x1 + ... + wn*xn <= upper      (x1..xn are 0/1 "switches"),
           a constraint file (--rule FILE), or another CNF (--rule-cnf FILE)
Encoding:  a DIMACS CNF (--cnf FILE) or a PySAT-style constraint file (--constraints FILE).
           In a CNF, every variable that is not a switch is auxiliary: a switch setting counts as
           allowed if SOME assignment of the auxiliary variables satisfies all clauses.

For every one of the 2^n switch settings, enccheck decides whether the rule allows it and whether
the encoding allows it, and reports each setting where the two disagree, with its weighted sum.
A plain SAT/UNSAT comparison is not enough: both sides can be satisfiable and still allow
different settings.

Commands
  check   compare one encoding with one rule
  sweep   compare a parametric constraint encoding ({L}, {U}, {W}, {N} placeholders) for ALL bounds
  encode  write a correct CNF for a range rule, or translate a constraint file into CNF

No dependencies. Python 3.8 or newer.
Exit codes: 0 = equivalent, 1 = mismatch, 2 = input error, 3 = internal error.
"""
import argparse
import ast
import json
import os
import re
import sys
import time

__version__ = "0.3.0"
MAX_SWITCHES = 20
MAX_EXPR = 1000


class InputError(Exception):
    pass


def read_text(path):
    try:
        with open(path, "rb") as f:
            data = f.read()
    except OSError as e:
        raise InputError(f"cannot read {path}: {e.strerror}")
    if data.startswith(b"\xef\xbb\xbf"):
        data, enc = data[3:], "utf-8"
    elif data.startswith(b"\xff\xfe") or data.startswith(b"\xfe\xff"):
        enc = "utf-16"
    else:
        enc = "utf-8"
    try:
        return data.decode(enc)
    except UnicodeDecodeError:
        raise InputError(f"cannot read {path}: it is not UTF-8 or UTF-16 text (save the file as UTF-8)")


# --------------------------------------------------------------------------- constraints

class Constraint:
    """kind in {'atmost', 'atleast', 'equals', 'clause'}: sum of the weights of the true literals
    must be <= / >= / == k; a clause needs at least one true literal. Literals refer to switches 1..n."""

    def __init__(self, kind, lits, weights=None, k=None, text=None):
        lits = list(lits)
        weights = list(weights) if weights is not None else [1] * len(lits)
        if len(weights) != len(lits):
            raise InputError(f"{len(lits)} literals but {len(weights)} weights")
        if any(l == 0 for l in lits):
            raise InputError("literal 0 is not allowed")
        self.kind, self.lits, self.weights, self.k = kind, lits, weights, k
        self.terms = [(abs(l) - 1, l > 0, w) for l, w in zip(lits, weights)]
        self.text = text or self.describe()

    def value(self, mask):
        return sum(w for b, pos, w in self.terms if ((mask >> b) & 1) == pos)

    def holds(self, mask):
        if self.kind == "clause":
            return any(((mask >> b) & 1) == pos for b, pos, _ in self.terms)
        v = self.value(mask)
        if self.kind == "atmost":
            return v <= self.k
        if self.kind == "atleast":
            return v >= self.k
        return v == self.k

    def why(self, mask):
        if self.kind == "clause":
            return "no literal of the clause is true"
        op = {"atmost": "<=", "atleast": ">=", "equals": "=="}[self.kind]
        return f"sum of the weights of its true literals = {self.value(mask)}, must be {op} {self.k}"

    def describe(self):
        if self.kind == "clause":
            return "clause " + " ".join(map(str, self.lits))
        return (f"{self.kind} lits={' '.join(map(str, self.lits))} "
                f"weights={' '.join(map(str, self.weights))} k={self.k}")


_HINT = ("use {W} for sum(weights), {U} for the upper bound, {L} for the lower bound, "
         "{N} for the number of switches")


def _eval_int(expr, env, where):
    """Integer expression with + - * ( ) and placeholders {L} {U} {W} {N}; nothing else is evaluated."""
    s = expr
    for name, val in env.items():
        s = s.replace("{" + name + "}", f"({val})")
    if "{" in s or "}" in s:
        raise InputError(f"{where}: unknown or unset placeholder in '{expr}' "
                         f"(available here: {', '.join('{' + n + '}' for n in env) or 'none'})")
    if re.search(r"[A-Za-z_]", s):
        raise InputError(f"{where}: cannot read '{expr}': {_HINT}")
    if len(s) > MAX_EXPR:
        raise InputError(f"{where}: expression is too long")
    try:
        tree = ast.parse(s, mode="eval")
    except (SyntaxError, ValueError, MemoryError, RecursionError):
        raise InputError(f"{where}: cannot read number '{expr}'")

    def ev(node):
        if isinstance(node, ast.Expression):
            return ev(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            v = ev(node.operand)
            return -v if isinstance(node.op, ast.USub) else v
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            a, b = ev(node.left), ev(node.right)
            return a + b if isinstance(node.op, ast.Add) else a - b if isinstance(node.op, ast.Sub) else a * b
        raise InputError(f"{where}: only integers, + - * and parentheses are allowed in '{expr}'")

    try:
        return ev(tree)
    except RecursionError:
        raise InputError(f"{where}: expression is nested too deeply")


def _ints(tokens, where):
    try:
        return [int(t) for t in tokens]
    except ValueError:
        raise InputError(f"{where}: expected integers, got '{' '.join(tokens)}'")


def parse_constraints(text, env=None, source="constraints"):
    """One constraint per line ('#' starts a comment):
         atmost  lits=1 2 3 4  weights=3 3 3 3  k=5
         atleast lits=1 2 3 4  weights=3 3 3 3  k={L}
         equals  lits=1 2 3    k=1                    (weights default to 1; 'exactly' also works)
         clause  1 -2 3
       'bound=' is accepted instead of 'k='; commas and [ ] brackets are ignored.
       k may use {L} {U} {W} {N} (lower, upper, total weight, number of switches) and + - * ( )."""
    env = env or {}
    out = []
    for no, raw in enumerate(text.splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        where = f"{source}, line {no}"
        line = re.sub(r"\s*=\s*", "=", line)
        tok = line.replace(",", " ").replace("[", " ").replace("]", " ").split()
        if not tok:
            continue
        kind = tok[0].lower()
        try:
            if kind in ("atmost", "atleast", "equals", "exactly"):
                kind = "equals" if kind == "exactly" else kind
                fields, cur = {}, None
                for t in tok[1:]:
                    if "=" in t:
                        key, val = t.split("=", 1)
                        key = key.lower()
                        key = "k" if key == "bound" else key
                        if key not in ("lits", "weights", "k"):
                            raise InputError(f"unknown field '{key}=' (use lits=, weights=, k=)")
                        if key in fields:
                            raise InputError(f"field '{key}=' given twice")
                        cur = fields.setdefault(key, [])
                        if val:
                            cur.append(val)
                    elif cur is None:
                        raise InputError("expected lits=..., weights=..., k=...")
                    else:
                        cur.append(t)
                if not fields.get("lits"):
                    raise InputError("missing lits=")
                if not fields.get("k"):
                    raise InputError("missing k=")
                lits = _ints(fields["lits"], where)
                weights = _ints(fields["weights"], where) if "weights" in fields else None
                k = _eval_int(" ".join(fields["k"]), env, where)
                out.append(Constraint(kind, lits, weights, k, text=f"line {no}: {line}"))
            elif kind == "clause":
                lits = _ints(tok[1:], where)
                if lits and lits[-1] == 0:
                    lits = lits[:-1]
                out.append(Constraint("clause", lits, text=f"line {no}: {line}"))
            else:
                raise InputError(f"unknown constraint '{tok[0]}' (use atmost, atleast, equals, clause)")
        except InputError as e:
            msg = str(e)
            raise InputError(msg if msg.startswith(source) else f"{where}: {msg}")
    if not out:
        raise InputError(f"{source}: no constraints found")
    return out


def max_var(constraints):
    return max((abs(l) for c in constraints for l in c.lits), default=0)


def range_rule(weights, lower, upper):
    lits = list(range(1, len(weights) + 1))
    return [Constraint("atleast", lits, weights, lower, text=f"lower bound: weighted sum >= {lower}"),
            Constraint("atmost", lits, weights, upper, text=f"upper bound: weighted sum <= {upper}")]


# --------------------------------------------------------------------------- CNF

class CNF:
    def __init__(self, nvars, clauses, lines, declared, switches_comment, source):
        self.nvars, self.clauses, self.lines = nvars, clauses, lines
        self.declared, self.switches_comment, self.source = declared, switches_comment, source


def parse_dimacs(text, source="cnf"):
    nvars = declared = comment_n = None
    clauses, lines, cur, cur_line = [], [], [], None
    for no, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        if line.startswith("c"):
            m = re.search(r"switches: variables 1\.\.(\d+)", line)
            if m:
                comment_n = int(m.group(1))
            continue
        if line.startswith("%"):
            break
        if line.startswith("p"):
            parts = line.split()
            try:
                if len(parts) < 4 or parts[1] != "cnf":
                    raise ValueError
                nvars, declared = int(parts[2]), int(parts[3])
                if nvars < 0 or declared < 0:
                    raise ValueError
            except ValueError:
                raise InputError(f"{source}, line {no}: bad header '{line}' (expected 'p cnf VARIABLES CLAUSES')")
            continue
        for t in line.split():
            try:
                v = int(t)
            except ValueError:
                raise InputError(f"{source}, line {no}: '{t}' is not a literal")
            if cur_line is None:
                cur_line = no
            if v == 0:
                clauses.append(tuple(cur))
                lines.append(cur_line)
                cur, cur_line = [], None
            else:
                cur.append(v)
    if cur:
        clauses.append(tuple(cur))
        lines.append(cur_line)
    used = max((abs(l) for c in clauses for l in c), default=0)
    if nvars is None:
        nvars = used
    elif used > nvars:
        raise InputError(f"{source}: variable {used} is larger than the header's {nvars}")
    return CNF(nvars, clauses, lines, declared, comment_n, source)


class Solver:
    """DPLL with two watched literals, built once and called with the switch values as assumptions.
    Iterative (no recursion), chronological backtracking, no clause learning."""

    def __init__(self, nvars, clauses, fixed_vars):
        self.val = [0] * (nvars + 1)
        self.empty = None
        self.units = []
        self.clauses, self.cidx = [], []
        self.watches = [[] for _ in range(2 * nvars + 2)]
        occurring = set()
        for i, c in enumerate(clauses):
            lits, seen, taut = [], set(), False
            for l in c:
                occurring.add(abs(l))
                if -l in seen:
                    taut = True
                elif l not in seen:
                    seen.add(l)
                    lits.append(l)
            if taut:
                continue
            if not lits:
                if self.empty is None:
                    self.empty = i
                continue
            if len(lits) == 1:
                self.units.append((lits[0], i))
                continue
            ci = len(self.clauses)
            self.clauses.append(lits)
            self.cidx.append(i)
            for l in lits[:2]:
                self.watches[2 * l if l > 0 else -2 * l + 1].append(ci)
        self.aux = sorted(v for v in occurring if v not in fixed_vars)

    def _propagate(self, trail, qhead):
        val, clauses, watches = self.val, self.clauses, self.watches
        while qhead < len(trail):
            v = trail[qhead]
            qhead += 1
            fl = -v if val[v] > 0 else v                      # the literal that just became false
            ws = watches[2 * fl if fl > 0 else -2 * fl + 1]
            i = j = 0
            n = len(ws)
            while i < n:
                ci = ws[i]
                i += 1
                c = clauses[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], fl
                first = c[0]
                fv = val[first] if first > 0 else -val[-first]
                if fv > 0:
                    ws[j] = ci
                    j += 1
                    continue
                for k in range(2, len(c)):
                    lk = c[k]
                    if (val[lk] if lk > 0 else -val[-lk]) >= 0:
                        c[1], c[k] = lk, fl
                        watches[2 * lk if lk > 0 else -2 * lk + 1].append(ci)
                        break
                else:
                    ws[j] = ci
                    j += 1
                    if fv < 0:
                        while i < n:
                            ws[j] = ws[i]
                            j += 1
                            i += 1
                        del ws[j:]
                        return ci
                    vv = first if first > 0 else -first
                    val[vv] = 1 if first > 0 else -1
                    trail.append(vv)
            del ws[j:]
        return None

    def _undo(self, trail, keep):
        val = self.val
        for v in trail[keep:]:
            val[v] = 0
        del trail[keep:]

    def solve(self, assumptions):
        """Returns (True, {aux: bool}) or (False, ('clause', index)) for a conflict found by unit
        propagation from the assumptions, or (False, ('search', None)) after exhaustive search."""
        if self.empty is not None:
            return False, ("clause", self.empty)
        val, trail = self.val, []
        try:
            for l in assumptions:
                v = abs(l)
                if val[v] == 0:
                    val[v] = 1 if l > 0 else -1
                    trail.append(v)
            for l, i in self.units:
                v = abs(l)
                if val[v] == 0:
                    val[v] = 1 if l > 0 else -1
                    trail.append(v)
                elif (val[v] > 0) != (l > 0):
                    return False, ("clause", i)
            confl = self._propagate(trail, 0)
            if confl is not None:
                return False, ("clause", self.cidx[confl])
            # Branch only on literals of clauses that are not yet satisfied; variables whose clauses are
            # all satisfied are never decided. cp: all clauses before index cp are satisfied.
            clauses, m, cp, stack = self.clauses, len(self.clauses), 0, []
            while True:
                lit = 0
                while cp < m:
                    lit = 0
                    for l in clauses[cp]:
                        x = val[l] if l > 0 else -val[-l]
                        if x > 0:
                            lit = None
                            break
                        if x == 0 and lit == 0:
                            lit = l
                    if lit is not None:
                        break          # clause cp is open; lit is one of its (at least two) free literals
                    cp += 1
                if cp == m:
                    return True, {v: val[v] > 0 for v in self.aux if val[v] != 0}
                stack.append([len(trail), cp, lit, False])
                v = abs(lit)
                val[v] = 1 if lit > 0 else -1
                trail.append(v)
                confl = self._propagate(trail, len(trail) - 1)
                while confl is not None:
                    while stack and stack[-1][3]:
                        stack.pop()
                    if not stack:
                        return False, ("search", None)
                    top = stack[-1]
                    keep, cp, lit, _ = top
                    self._undo(trail, keep)
                    top[2], top[3] = -lit, True
                    vv = abs(lit)
                    val[vv] = 1 if -lit > 0 else -1
                    trail.append(vv)
                    confl = self._propagate(trail, len(trail) - 1)
        finally:
            self._undo(trail, 0)


# --------------------------------------------------------------------------- encoder

class Pool:
    def __init__(self, start):
        self.top = start

    def new(self):
        self.top += 1
        return self.top


def encode_atmost(lits, weights, k, pool):
    """CNF for sum(w_i * [lit_i]) <= k (sequential weighted counter). Weights may be any integers."""
    L, W = [], []
    for l, w in zip(lits, weights):
        if w == 0:
            continue
        if w < 0:              # w*[l] = w + |w|*[-l]
            k -= w
            l, w = -l, -w
        L.append(l)
        W.append(w)
    if k < 0:
        return [()]
    if sum(W) <= k:
        return []
    clauses, items = [], []
    for l, w in zip(L, W):
        if w > k:
            clauses.append((-l,))
        else:
            items.append((l, w))
    prev = None                # prev[s]: weighted sum of the earlier items is >= s   (1 <= s <= k)
    for i, (l, w) in enumerate(items):
        if prev is not None:
            clauses.append((-l, -prev[k + 1 - w]))          # overflow
        if i == len(items) - 1:
            break
        cur = {s: pool.new() for s in range(1, k + 1)}
        for s in range(1, k + 1):
            if prev is not None:
                clauses.append((-prev[s], cur[s]))
            if s <= w:
                clauses.append((-l, cur[s]))
            elif prev is not None:
                clauses.append((-l, -prev[s - w], cur[s]))
        prev = cur
    return clauses


def encode_constraint(c, pool):
    if c.kind == "clause":
        return [tuple(c.lits)]
    if c.kind == "atmost":
        return encode_atmost(c.lits, c.weights, c.k, pool)
    if c.kind == "atleast":
        return encode_atmost(c.lits, [-w for w in c.weights], -c.k, pool)
    return (encode_atmost(c.lits, c.weights, c.k, pool)
            + encode_atmost(c.lits, [-w for w in c.weights], -c.k, pool))


def encode(constraints, nswitches):
    if max_var(constraints) > nswitches:
        raise InputError(f"the constraints use variable {max_var(constraints)}, but there are only {nswitches} switches")
    pool = Pool(nswitches)
    clauses = []
    for c in constraints:
        clauses += encode_constraint(c, pool)
    return pool.top, clauses


def dimacs(nvars, clauses, comments=()):
    lines = [f"c {t}" for t in comments]
    lines.append(f"p cnf {nvars} {len(clauses)}")
    lines += [" ".join(map(str, c)) + " 0" for c in clauses]
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------- the two sides

class Side:
    """A rule or an encoding: decides, for a switch setting (bit i = switch x(i+1)), allowed or not, and why."""

    def __init__(self, constraints=None, cnf=None, switch_vars=None):
        self.constraints, self.cnf, self.solver = constraints, cnf, None
        if cnf is not None:
            self.switch_vars = list(switch_vars)
            occurring = {abs(l) for c in cnf.clauses for l in c}
            used = sorted(occurring | set(switch_vars))
            idx = {v: i + 1 for i, v in enumerate(used)}      # compact numbering inside the solver
            clauses = [tuple(idx[l] if l > 0 else -idx[-l] for l in c) for c in cnf.clauses]
            self.inner_switches = [idx[v] for v in switch_vars]
            self.solver = Solver(len(used), clauses, set(self.inner_switches))
            self.aux_vars = sorted(occurring - set(switch_vars))
            self.naux = len(self.aux_vars)

    def allows(self, mask):
        if self.cnf is None:
            bad = [c for c in self.constraints if not c.holds(mask)]
            if not bad:
                return True, "all constraints hold"
            return False, "; ".join(f"{c.text} -> {c.why(mask)}" for c in bad)
        assumptions = [v if (mask >> i) & 1 else -v for i, v in enumerate(self.inner_switches)]
        ok, info = self.solver.solve(assumptions)
        if ok:
            return True, ("all clauses satisfied" if not self.naux
                          else "all clauses satisfied with suitable auxiliary values")
        kind, idx = info
        if kind == "search":
            return False, f"no assignment of the {self.naux} auxiliary variable(s) satisfies all clauses"
        c = self.cnf.clauses[idx]
        sw = set(self.switch_vars)
        where = f"[{' '.join(map(str, c))}] ({self.cnf.source}, line {self.cnf.lines[idx]})"
        if all(abs(l) in sw for l in c):
            return False, f"clause {where} is false for this switch setting"
        return False, f"unit propagation from this switch setting falsifies clause {where}"


def check(rule, encoding, n, weights=None, limit=5, first=False, progress=True):
    if n < 1:
        raise InputError("there must be at least one switch")
    if n > MAX_SWITCHES:
        raise InputError(f"{n} switches means 2^{n} settings; enccheck enumerates at most {MAX_SWITCHES} switches")
    res = {"switches": n, "settings": 2 ** n, "checked": 0, "rule_allows": 0, "encoding_allows": 0,
           "too_strict": 0, "too_loose": 0, "examples": []}
    t0 = last = time.time()
    for mask in range(2 ** n):
        r_ok, r_why = rule.allows(mask)
        e_ok, e_why = encoding.allows(mask)
        res["checked"] += 1
        res["rule_allows"] += r_ok
        res["encoding_allows"] += e_ok
        if r_ok != e_ok:
            res["too_strict" if r_ok else "too_loose"] += 1
            if len(res["examples"]) < limit:
                ex = {"switches_on": [i + 1 for i in range(n) if (mask >> i) & 1],
                      "bits": "".join("1" if (mask >> i) & 1 else "0" for i in range(n)),
                      "rule": "allowed" if r_ok else "forbidden", "rule_why": r_why,
                      "encoding": "allowed" if e_ok else "rejected", "encoding_why": e_why}
                if weights is not None:
                    ex["weighted_sum"] = sum(w for i, w in enumerate(weights) if (mask >> i) & 1)
                res["examples"].append(ex)
            if first:
                break
        if progress and (mask & 1023) == 1023:
            now = time.time()
            if now - t0 > 5 and now - last > 2:
                print(f"  ... {mask + 1} of {2 ** n} settings checked ({now - t0:.0f} s)", file=sys.stderr, flush=True)
                last = now
    res["complete"] = res["checked"] == res["settings"]
    res["equivalent"] = res["too_strict"] == 0 and res["too_loose"] == 0 and res["complete"]
    res["rule_sat"] = res["rule_allows"] > 0 if res["complete"] else None
    res["encoding_sat"] = res["encoding_allows"] > 0 if res["complete"] else None
    res["seconds"] = round(time.time() - t0, 3)
    return res


def _fmt_setting(ex, n, names):
    on = set(ex["switches_on"])
    s = " ".join(f"{names[i]}={1 if i + 1 in on else 0}" for i in range(n))
    if "weighted_sum" in ex:
        s += f"   weighted sum = {ex['weighted_sum']}"
    return s


def report(res, rule_title, enc_title, show, warnings, names):
    n = res["switches"]
    out = [f"Rule:      {rule_title}", f"Encoding:  {enc_title}"]
    out += [f"Warning:   {w}" for w in warnings]
    if res["complete"]:
        out.append(f"Checked:   all {res['settings']} settings of {n} switches ({res['seconds']} s)")
    else:
        out.append(f"Checked:   {res['checked']} of {res['settings']} settings (stopped at the first mismatch, --first)")
    part = "" if res["complete"] else f" (among the {res['checked']} checked so far)"
    out += ["", f"Allowed by the rule:      {res['rule_allows']}{part}",
            f"Allowed by the encoding:  {res['encoding_allows']}{part}"]
    if res["complete"]:
        out.append(f"SAT?  rule: {'yes' if res['rule_sat'] else 'no'}   "
                   f"encoding: {'yes' if res['encoding_sat'] else 'no'}")
    out.append("")
    if res["equivalent"]:
        out.append("EQUIVALENT: the encoding allows exactly the settings the rule allows.")
        if not res["rule_sat"]:
            out.append("Note: both sides are unsatisfiable here, so this instance cannot tell a correct "
                       "encoding from a wrong one. Try other bounds (see 'enccheck.py sweep').")
        elif res["rule_allows"] == res["settings"]:
            out.append("Note: both sides allow every setting, so this instance cannot reveal a missing "
                       "constraint. Try tighter bounds.")
        return "\n".join(out)
    if res["too_strict"]:
        out.append(f"MISMATCH: the encoding REJECTS {res['too_strict']} setting(s) the rule allows (too strict).")
    if res["too_loose"]:
        out.append(f"MISMATCH: the encoding ACCEPTS {res['too_loose']} setting(s) the rule forbids (too loose).")
    if res["complete"] and res["rule_sat"] == res["encoding_sat"]:
        out.append(f"Note: rule and encoding are both {'satisfiable' if res['rule_sat'] else 'unsatisfiable'}, "
                   "so a plain SAT/UNSAT test would NOT reveal this.")
    shown = res["examples"][:show]
    if shown:
        out.append("")
        out.append("Counterexample" + ("s" if len(shown) > 1 else "") + ":")
        for ex in shown:
            out.append(f"  {_fmt_setting(ex, n, names)}")
            out.append(f"    rule:     {ex['rule']} ({ex['rule_why']})")
            out.append(f"    encoding: {ex['encoding']} ({ex['encoding_why']})")
        more = res["too_strict"] + res["too_loose"] - len(shown)
        if more > 0:
            out.append(f"  ... and {more} more (use --show N)")
    return "\n".join(out)


# --------------------------------------------------------------------------- command line

def _nonneg(s):
    v = int(s)
    if v < 0:
        raise argparse.ArgumentTypeError("must be 0 or larger")
    return v


def _positive(s):
    v = int(s)
    if v < 1:
        raise argparse.ArgumentTypeError("must be 1 or larger")
    return v


def _weights(s):
    try:
        w = [int(x) for x in s.replace(",", " ").split()]
    except ValueError:
        raise InputError(f"--weights: expected integers like 3,3,3,3, got '{s}'")
    if not w:
        raise InputError("--weights: no weights given")
    return w


def _switch_vars(s, n):
    out = []
    for part in s.replace(",", " ").split():
        m = re.fullmatch(r"(\d+)-(\d+)", part)
        if m:
            a, b = int(m.group(1)), int(m.group(2))
            if a > b:
                raise InputError(f"--switch-vars: empty range '{part}'")
            out += list(range(a, b + 1))
        elif re.fullmatch(r"\d+", part):
            out.append(int(part))
        else:
            raise InputError(f"--switch-vars: cannot read '{part}' (use e.g. 6-10 or 6,7,8,9,10)")
    if any(v < 1 for v in out) or len(set(out)) != len(out):
        raise InputError("--switch-vars: variables must be positive and distinct")
    if len(out) != n:
        raise InputError(f"--switch-vars lists {len(out)} variable(s), but there are {n} switches")
    return out


def _terms(weights):
    s = ""
    for i, x in enumerate(weights, 1):
        if i == 1:
            s = f"{x}*x1"
        else:
            s += f" {'-' if x < 0 else '+'} {abs(x)}*x{i}"
    return s


def _ranges(vs, limit=None):
    parts, i = [], 0
    while i < len(vs):
        j = i
        while j + 1 < len(vs) and vs[j + 1] == vs[j] + 1:
            j += 1
        parts.append(str(vs[i]) if i == j else f"{vs[i]}-{vs[j]}")
        i = j + 1
    if limit is not None and len(parts) > limit:
        return ",".join(parts[:limit]) + ",..."
    return ",".join(parts)


def _rule_from_args(args):
    """Returns (weights, lower, upper) for a range rule, or None when --rule/--rule-cnf is used."""
    if args.weights_list is not None:
        w = args.weights_list
        if args.switches is not None and args.switches != len(w):
            raise InputError(f"--switches {args.switches} does not match the {len(w)} weights")
    elif args.switches is not None:
        w = [1] * args.switches
    else:
        return None
    lo, hi = sum(x for x in w if x < 0), sum(x for x in w if x > 0)
    L, U = args.lower, args.upper
    for name, val in (("exactly", args.exactly), ("atmost", args.atmost), ("atleast", args.atleast)):
        if val is None:
            continue
        if name == "exactly":
            if L is not None or U is not None or args.atmost is not None or args.atleast is not None:
                raise InputError("--exactly cannot be combined with other bounds")
            L = U = val
        elif name == "atmost":
            if U is not None:
                raise InputError("give the upper bound only once (--upper or --atmost)")
            U = val
        else:
            if L is not None:
                raise InputError("give the lower bound only once (--lower or --atleast)")
            L = val
    if L is None and U is None:
        return w, None, None
    return w, (lo if L is None else L), (hi if U is None else U)


def _env(weights, lower, upper):
    env = {}
    if weights is not None:
        env["W"] = sum(weights)
        env["N"] = len(weights)
    if lower is not None:
        env["L"] = lower
    if upper is not None:
        env["U"] = upper
    return env


def _load_cnf(path, n, switch_vars, warnings, label):
    cnf = parse_dimacs(read_text(path), path)
    if cnf.switches_comment is not None:
        if switch_vars is None and cnf.switches_comment != n:
            raise InputError(f"{path} says 'switches: variables 1..{cnf.switches_comment}', but {n} switches were given")
        if switch_vars is not None and switch_vars != list(range(1, cnf.switches_comment + 1)):
            warnings.append(f"{label}: the file says its switches are variables 1..{cnf.switches_comment}, "
                            f"but the given switch variables are {_ranges(switch_vars)}")
    sv = switch_vars or list(range(1, n + 1))
    if not cnf.clauses:
        warnings.append(f"{label}: the file contains no clauses, so it allows every setting")
    occurring = {abs(l) for c in cnf.clauses for l in c}
    missing = [i + 1 for i, v in enumerate(sv) if v not in occurring]
    if missing:
        warnings.append(f"{label}: switch(es) {', '.join('x' + str(i) for i in missing)} occur in no clause "
                        "(wrong numbering? see --switch-vars)")
    if cnf.declared is not None and cnf.declared != len(cnf.clauses):
        warnings.append(f"{label}: the header announces {cnf.declared} clauses, the file contains {len(cnf.clauses)}")
    side = Side(cnf=cnf, switch_vars=sv)
    sw = (f"switches x1..x{n} = variables 1..{n}" if switch_vars is None
          else f"switches x1..x{n} = variables {','.join(map(str, sv))}")
    auxtxt = ("no auxiliary variables" if not side.aux_vars else
              f"{side.naux} auxiliary variable(s) {_ranges(side.aux_vars, limit=4)} (exists: some value must work)")
    title = f"{path} ({len(cnf.clauses)} clauses; {sw}; {auxtxt})"
    return side, title


def cmd_check(args):
    warnings = []
    rr = _rule_from_args(args)
    rule_given = [x for x in (args.rule, args.rule_cnf) if x]
    if len(rule_given) > 1:
        raise InputError("give only one of --rule and --rule-cnf")
    if rule_given and rr is not None and rr[1] is not None:
        raise InputError("use either a rule file or bounds (--lower/--upper/--exactly/...), not both")
    if not rule_given and (rr is None or rr[1] is None):
        raise InputError("give the rule: --weights W1,W2,... (or --switches N) with --lower/--upper, "
                         "--exactly K, --atmost K or --atleast K; or a rule file with --rule / --rule-cnf")
    if rule_given and rr is None:
        raise InputError("with --rule/--rule-cnf, give the number of switches (--switches N) or --weights")
    weights = rr[0]
    n = len(weights)
    lower, upper = (rr[1], rr[2]) if rr[1] is not None else (None, None)
    env = _env(weights, lower, upper)
    sv = _switch_vars(args.switch_vars, n) if args.switch_vars else None
    if sv is not None and not (args.cnf or args.rule_cnf):
        raise InputError("--switch-vars only applies to CNF files (--cnf / --rule-cnf)")
    rsv = _switch_vars(args.rule_switch_vars, n) if args.rule_switch_vars else sv
    if args.rule_switch_vars and not args.rule_cnf:
        raise InputError("--rule-switch-vars only applies to --rule-cnf")

    if args.rule:
        cons = parse_constraints(read_text(args.rule), env, args.rule)
        if max_var(cons) > n:
            raise InputError(f"{args.rule}: uses variable {max_var(cons)}, but there are only {n} switches")
        rule, rule_title = Side(constraints=cons), f"{args.rule} ({len(cons)} constraint(s))"
    elif args.rule_cnf:
        rule, rule_title = _load_cnf(args.rule_cnf, n, rsv, warnings, "rule")
    else:
        terms = _terms(weights)
        rule, rule_title = Side(constraints=range_rule(weights, lower, upper)), f"{lower} <= {terms} <= {upper}"
        if lower > upper:
            warnings.append(f"lower bound {lower} is larger than upper bound {upper}: the rule allows nothing")

    if bool(args.cnf) == bool(args.constraints):
        raise InputError("give exactly one encoding: --cnf FILE or --constraints FILE")
    if args.cnf:
        enc, enc_title = _load_cnf(args.cnf, n, sv, warnings, "encoding")
    else:
        cons = parse_constraints(read_text(args.constraints), env, args.constraints)
        if max_var(cons) > n:
            raise InputError(f"{args.constraints}: uses variable {max_var(cons)}, but there are only {n} switches "
                             "(constraint files may only use switch variables; use --cnf for auxiliary ones)")
        enc, enc_title = Side(constraints=cons), f"{args.constraints} ({len(cons)} constraint(s))"

    res = check(rule, enc, n, weights if (args.weights_list is not None or not rule_given) else None,
                limit=args.show, first=args.first, progress=not args.json)
    names = [f"x{i + 1}" + (f"(var {sv[i]})" if sv and not (rsv and rsv != sv) else "") for i in range(n)]
    if args.json:
        res["warnings"] = warnings
        res["switch_vars"] = sv or list(range(1, n + 1))
        res["aux_vars"] = {name: _ranges(side.aux_vars) for name, side in (("rule", rule), ("encoding", enc))
                           if side.cnf is not None}
        print(json.dumps(res, indent=2))
    else:
        print(report(res, rule_title, enc_title, args.show, warnings, names))
    return 0 if res["equivalent"] else 1


def cmd_sweep(args):
    if args.weights_list is None and args.switches is None:
        raise InputError("sweep needs --weights (or --switches N for weight 1 each)")
    if args.exactly is not None or args.atmost is not None or args.atleast is not None:
        raise InputError("sweep tries all bounds; --exactly/--atmost/--atleast do not apply "
                         "(use --lower/--upper to highlight one pair)")
    if args.weights_list is not None and args.switches is not None and args.switches != len(args.weights_list):
        raise InputError(f"--switches {args.switches} does not match the {len(args.weights_list)} weights")
    if not args.constraints:
        raise InputError("sweep needs --constraints FILE with {L} and/or {U} in k=")
    w = args.weights_list or [1] * args.switches
    n, total = len(w), sum(w)
    if n > MAX_SWITCHES:
        raise InputError(f"{n} switches: enccheck enumerates at most {MAX_SWITCHES}")
    text = read_text(args.constraints)
    if "{L}" not in text and "{U}" not in text:
        raise InputError(f"{args.constraints}: no {{L}} or {{U}} placeholder, so every bound pair gives the same encoding")
    lo = args.min_bound if args.min_bound is not None else sum(x for x in w if x < 0)
    hi = args.max_bound if args.max_bound is not None else sum(x for x in w if x > 0)
    if lo > hi:
        raise InputError(f"--min-bound {lo} is larger than --max-bound {hi}")
    sums = [sum(x for i, x in enumerate(w) if (m >> i) & 1) for m in range(2 ** n)]
    rows = []
    stats = {"pairs": 0, "equivalent": 0, "equivalent_both_unsat": 0, "encoding_rejects_all_valid": 0,
             "encoding_accepts_but_rule_unsat": 0, "both_sat_but_different": 0}
    for L in range(lo, hi + 1):
        for U in range(L, hi + 1):
            cons = parse_constraints(text, {"L": L, "U": U, "W": total, "N": n}, args.constraints)
            if max_var(cons) > n:
                raise InputError(f"{args.constraints}: uses variable {max_var(cons)}, but there are only {n} switches")
            rule_n = enc_n = diff_n = 0
            first = None
            for m in range(2 ** n):
                r = L <= sums[m] <= U
                e = all(c.holds(m) for c in cons)
                rule_n += r
                enc_n += e
                if r != e:
                    diff_n += 1
                    if first is None:
                        first = {"bits": "".join("1" if (m >> i) & 1 else "0" for i in range(n)),
                                 "weighted_sum": sums[m], "rule": "allowed" if r else "forbidden",
                                 "encoding": "allowed" if e else "rejected"}
            stats["pairs"] += 1
            if not diff_n:
                stats["equivalent"] += 1
                stats["equivalent_both_unsat"] += rule_n == 0
                kind = "equivalent" + (" (both unsatisfiable)" if rule_n == 0 else "")
            elif rule_n and not enc_n:
                stats["encoding_rejects_all_valid"] += 1
                kind = "encoding UNSAT, rule SAT"
            elif enc_n and not rule_n:
                stats["encoding_accepts_but_rule_unsat"] += 1
                kind = "encoding SAT, rule UNSAT"
            else:
                stats["both_sat_but_different"] += 1
                kind = "both SAT, different settings"
            rows.append({"lower": L, "upper": U, "result": kind, "rule_allows": rule_n,
                         "encoding_allows": enc_n, "differences": diff_n, "first_difference": first})
    mism = stats["pairs"] - stats["equivalent"]
    uninformative = mism == 0 and stats["equivalent_both_unsat"] == stats["pairs"]
    if args.json:
        print(json.dumps({"weights": w, "stats": stats, "uninformative": uninformative, "pairs": rows}, indent=2))
    else:
        print(f"Weights:   {' '.join(map(str, w))}   (total {total})")
        print(f"Encoding:  {args.constraints}")
        print(f"Bounds:    all pairs {lo} <= L <= U <= {hi}: {stats['pairs']} pairs, "
              f"each checked on all {2 ** n} settings")
        print("")
        print(f"Equivalent:                              {stats['equivalent']}"
              f"   (of which both unsatisfiable: {stats['equivalent_both_unsat']})")
        print(f"Encoding UNSAT although the rule is SAT: {stats['encoding_rejects_all_valid']}")
        print(f"Encoding SAT although the rule is UNSAT: {stats['encoding_accepts_but_rule_unsat']}")
        print(f"Both SAT, but different settings:        {stats['both_sat_but_different']}"
              "   <- a SAT/UNSAT comparison misses these")
        print(f"Mismatching pairs in total:              {mism}")
        if uninformative:
            print("Note: every checked pair is unsatisfiable on both sides, so this sweep says nothing. "
                  "Widen --min-bound/--max-bound.")
        shown = [r for r in rows if r["first_difference"]][:args.show]
        if shown:
            print("")
            print("First mismatching pairs (bits: x1 first):")
            for r in shown:
                d = r["first_difference"]
                print(f"  L={r['lower']} U={r['upper']}: {r['result']}; e.g. switches {d['bits']} "
                      f"(sum {d['weighted_sum']}): rule {d['rule']}, encoding {d['encoding']}")
        if args.lower is not None and args.upper is not None:
            r = next((r for r in rows if r["lower"] == args.lower and r["upper"] == args.upper), None)
            print("")
            if r is None:
                print(f"Your bounds L={args.lower} U={args.upper} are outside the swept range.")
            else:
                print(f"Your bounds L={args.lower} U={args.upper}: {r['result']}.")
                if r["result"].startswith("equivalent") and mism:
                    print("  This example happens to hide the difference; other bounds expose it.")
    return 0 if mism == 0 else 1


def cmd_encode(args):
    rr = _rule_from_args(args)
    if args.constraints:
        if rr is None:
            raise InputError("encode --constraints needs the number of switches: --switches N or --weights")
        w, lower, upper = rr
        cons = parse_constraints(read_text(args.constraints), _env(w, lower, upper), args.constraints)
        n = len(w)
        title = f"translation of {os.path.basename(args.constraints)}"
    else:
        if rr is None or rr[1] is None:
            raise InputError("encode needs --weights (or --switches N) and a bound "
                             "(--lower/--upper, --exactly, --atmost, --atleast), or --constraints FILE")
        w, lower, upper = rr
        cons, n = range_rule(w, lower, upper), len(w)
        title = f"{lower} <= weighted sum <= {upper}, weights {' '.join(map(str, w))}"
    top, clauses = encode(cons, n)
    text = dimacs(max(top, n), clauses, [f"enccheck {__version__}: {title}",
                                         f"switches: variables 1..{n}; variables > {n} are auxiliary"])
    if args.output:
        try:
            with open(args.output, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
        except OSError as e:
            raise InputError(f"cannot write {args.output}: {e.strerror}")
        print(f"wrote {args.output}: {max(top, n)} variables ({max(top - n, 0)} auxiliary), {len(clauses)} clauses")
    else:
        sys.stdout.write(text)
    return 0


def _fix_negative_values(argv):
    """argparse treats '--weights -3,2' as a missing value; join such pairs into '--weights=-3,2'."""
    out, i = [], 0
    while i < len(argv):
        a = argv[i]
        if a in ("--weights",) and i + 1 < len(argv) and re.match(r"^-\d", argv[i + 1]):
            out.append(f"{a}={argv[i + 1]}")
            i += 2
            continue
        out.append(a)
        i += 1
    return out


def build_parser():
    p = argparse.ArgumentParser(prog="enccheck", description=__doc__.split("\n\n")[0],
                                epilog="Run 'enccheck.py COMMAND -h' for the options of a command.")
    p.add_argument("--version", action="version", version=f"enccheck {__version__}")
    sub = p.add_subparsers(dest="cmd")

    def rule_opts(sp):
        g = sp.add_argument_group("rule: lower <= w1*x1 + ... + wn*xn <= upper")
        g.add_argument("--weights", help="switch weights, e.g. 3,3,3,3 (the i-th weight belongs to switch xi)")
        g.add_argument("--switches", type=_positive, help="number of switches (weight 1 each if --weights is not given)")
        g.add_argument("--lower", type=int, help="lower bound (default: smallest possible sum)")
        g.add_argument("--upper", type=int, help="upper bound (default: largest possible sum)")
        g.add_argument("--exactly", type=int, metavar="K", help="shorthand for --lower K --upper K")
        g.add_argument("--atmost", type=int, metavar="K", help="shorthand for --upper K")
        g.add_argument("--atleast", type=int, metavar="K", help="shorthand for --lower K")

    c = sub.add_parser("check", help="compare one encoding with one rule")
    rule_opts(c)
    c.add_argument("--rule", metavar="FILE", help="rule as a constraint file (instead of bounds)")
    c.add_argument("--rule-cnf", metavar="FILE", help="rule as a CNF, e.g. a trusted older encoding")
    c.add_argument("--cnf", metavar="FILE", help="encoding as DIMACS CNF (non-switch variables are auxiliary)")
    c.add_argument("--constraints", metavar="FILE", help="encoding as a constraint file (atmost/atleast/equals/clause)")
    c.add_argument("--switch-vars", metavar="LIST", help="CNF variables of the switches, e.g. 6-10 or 6,7,8,9,10 (default 1..n); also used for --rule-cnf unless --rule-switch-vars is given")
    c.add_argument("--rule-switch-vars", metavar="LIST", help="switch variables of the --rule-cnf file, if they differ from --switch-vars")
    c.add_argument("--show", type=_nonneg, default=5, help="how many counterexamples to print (default 5)")
    c.add_argument("--first", action="store_true", help="stop at the first counterexample")
    c.add_argument("--json", action="store_true", help="machine-readable output")

    s = sub.add_parser("sweep", help="check a parametric constraint encoding for all bound pairs")
    rule_opts(s)
    s.add_argument("--constraints", metavar="FILE", required=True, help="constraint file with {L}/{U} in k=")
    s.add_argument("--min-bound", type=int, help="smallest bound to try (default: smallest possible sum)")
    s.add_argument("--max-bound", type=int, help="largest bound to try (default: largest possible sum)")
    s.add_argument("--show", type=_nonneg, default=5, help="how many mismatching pairs to print (default 5)")
    s.add_argument("--json", action="store_true", help="machine-readable output")

    e = sub.add_parser("encode", help="write a correct CNF for a range rule, or translate constraints to CNF")
    rule_opts(e)
    e.add_argument("--constraints", metavar="FILE", help="translate this constraint file instead")
    e.add_argument("-o", "--output", metavar="FILE", help="output file (default: standard output)")
    return p


def main(argv=None):
    argv = _fix_negative_values(list(sys.argv[1:] if argv is None else argv))
    p = build_parser()
    args = p.parse_args(argv)
    if not args.cmd:
        p.print_help()
        return 2
    try:
        args.weights_list = _weights(args.weights) if getattr(args, "weights", None) is not None else None
        return {"check": cmd_check, "sweep": cmd_sweep, "encode": cmd_encode}[args.cmd](args)
    except InputError as err:
        print(f"enccheck: error: {err}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("enccheck: interrupted", file=sys.stderr)
        return 130
    except Exception as err:      # never let a crash look like a mismatch (exit 1)
        print(f"enccheck: internal error: {type(err).__name__}: {err}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
