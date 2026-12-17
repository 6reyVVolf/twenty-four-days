#!/usr/bin/env python3
"""Independent arithmetic checks for commit 359721b2cc415f4508012173633b9d43d456b7f9.

Run with Python 3.10+ from the checkout's lean directory, or supply that
directory as the first argument. Optionally give a local copy of the original
oeis-a005150.lean from PR 68632 as the second argument for the comparison in Q8.
Uses only the standard library. No network access.
This is a finite computation, separate from the Lean proofs and tools/lengths.py.
"""
import ast
from collections import Counter
from itertools import groupby
from math import comb
from pathlib import Path
import re
import sys

ROOT = (Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd()) / "LookAndSay"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf8")


def list_def(name, text):
    match = re.search(r"^def " + name + r" : [^\n]*? := (\[.*?\n\])", text, re.M | re.S)
    require(match, "Cannot read " + name)
    return ast.literal_eval(match[1])


# The coefficients in increasing powers from https://oeis.org/A137275
REFERENCE = [
    -6, 3, -6, 12, -4, 7, -7, 1, 0, 5, -2, -4, -12, 2, 7, 12, -7, -10,
    -4, 3, 9, -7, 0, -8, 14, -3, 9, 2, -3, -10, -2, -6, 1, 10, -3, 1,
    7, -7, 7, -12, -5, 8, 6, 10, -8, -8, -7, -3, 9, 1, 6, 6, -2, -3,
    -10, -2, 3, 5, 2, -1, -1, -1, -1, -1, 1, 2, 2, -1, -2, -1, 0, 1
]
P = list_def("conway", source("Polynomial"))
require(P == REFERENCE and len(P) == 72 and P[-1] == 1 and sum(P) == -6,
        "Coefficient or shape mismatch")


def scaled(a, b):
    """Direct sum of monomials, independent of Lean's recursive evaluation."""
    return sum(c * a**j * b**(71-j) for j, c in enumerate(P))


def polynomial_checks():
    # Degrees 0..16 negative and 17..71 positive give one change of sign in P(1+X).
    shift = [sum(comb(j, i) * c for j, c in enumerate(P)) for i in range(72)]
    require(max(shift[:17]) < 0 < min(shift[17:]), "Sign pattern at 1")
    # This transformation covers 0 < X <= 1, with X = 1/(1+t).
    reflected = [sum(comb(71-j, i) * c for j, c in enumerate(P)) for i in range(72)]
    require(max(reflected) < 0, "Sign pattern on (0, 1]")
    print("72 coefficients agree with A137275. P(1) = -6. Both sign patterns checked.")

    # Over F_5, X^(5^71) = X mod P and P has no linear factor.
    # Since 71 is prime all irreducible factors must then have degree 71.
    values = [scaled(a, 1) % 5 for a in range(5)]
    require(values == [4, 4, 3, 1, 3], "Unexpected residue")
    x = [0, 1] + [0] * 69
    r = x[:]
    for _ in range(71):
        # (sum a_i X^i)^5 = sum a_i X^(5i) over the field of order 5.
        v = [0] * 351
        v[::5] = r
        for k in range(350, 70, -1):
            t = v[k] % 5
            if t:
                for j, c in enumerate(P):
                    v[k - 71 + j] -= t * c
        require(all(y % 5 == 0 for y in v[71:]), "Long division")
        r = [y % 5 for y in v[:71]]
    require(r == x, "Frobenius remainder")
    print("Modulo 5, P(0..4) =", values, "and X^(5^71) mod P = X.")

    # Extract all decimal digits by exact comparisons. P has one root above 1.
    a, b = 1, 1
    require(scaled(1, 1) < 0 < scaled(2, 1), "Initial root bracket")
    for _ in range(110):
        a, b = 10 * a, 10 * b
        while scaled(a + 1, b) < 0:
            a += 1
    require(scaled(a, b) < 0 < scaled(a+1, b), "Final root bracket")
    print("110 places, truncated:", "1." + str(a)[1:])
    return a


def read_bounds(digits):
    text = source("Constant")
    rows = re.findall(
        r"theorem growth_(\d+).*?\(hn : (\d+) ≤ n\) :\s+"
        r"(\d+) \* len n u ≤ (\d+) \* len \(n \+ 1\) u ∧\s+"
        r"(\d+) \* len \(n \+ 1\) u ≤ (\d+) \* len n u", text)
    parsed = [tuple(map(int, row)) for row in rows]
    require([r[0] for r in parsed] == [3, 10, 20, 50, 100], "Missing result")
    for k, day, lo, q, q2, hi in parsed:
        require(q == q2 == 10**k and lo + 1 == hi, "Bracket shape")
        require(lo == digits // 10**(110-k), "Truncation mismatch")
        require(scaled(lo, q) < 0 < scaled(hi, q), "Endpoint signs")
        signs = f"theorem conway_root_{k} :\n    scaled conway {lo} {q} < 0 ∧ 0 < scaled conway {hi} {q}"
        require(signs in text, "Sign theorem uses different literals")
        args = f"(q := {q}) (d := {lo-q}) (q' := {q}) (p' := {hi}) (N := {day-24})"
        require(args in text, "Table parameter mismatch")
        if k == 100:
            require(scaled(2 * lo + 1, 2 * q) < 0, "Midpoint sign")
            print("100 places, rounded:", "1." + str(hi)[1:])
    return parsed


def look(s):
    return tuple(y for digit, g in groupby(s) for y in (sum(1 for _ in g), digit))


def after(s, n):
    for _ in range(n):
        s = look(s)
    return s


def decay_data():
    defs = source("Defs")
    species = [tuple(e) for e in list_def("elems", defs)]
    for name in ["Pu", "Np"]:
        seq = defs.split("def " + name + " (m : Nat) : List Nat :=\n  ")[1].splitlines()[0]
        species.append(tuple(ast.literal_eval(seq.replace("m", "4"))))
    rows = list_def("decay", source("Lengths"))
    require(len(rows) == len(set(species)) == len(species) == 94, "Species table")
    require(species[0] == (3,) and species[3] == (2, 2), "Species indices")
    for i, row in enumerate(rows):
        require(row and all(0 <= j < 94 for j in row), "Bad row index")
        require(look(species[i]) == sum((species[j] for j in row), ()), "One-step decay")

    # All possible first digits of a species follow the first child until a cycle.
    # A left piece always keeps its last digit. Checking these disjoint head sets
    # together with the one-step identities validates the cuts by induction.
    heads = []
    for i in range(94):
        path = set()
        while i not in path:
            path.add(i)
            i = rows[i][0]
        heads.append({species[j][0] for j in path})
    for row in rows:
        require(all(species[i][-1] not in heads[j] for i, j in zip(row, row[1:])),
                "Interacting decay pieces")

    trie = {}
    for i, part in enumerate(species):
        node = trie
        for digit in part:
            node = node.setdefault(digit, {})
        node[None] = i

    def split(s):
        # Find one permanently separated decomposition. No uniqueness assumption.
        ends = {len(s): None}
        for start in reversed(range(len(s))):
            node = trie
            for j in range(start, len(s)):
                node = node.get(s[j])
                if node is None:
                    break
                i = node.get(None)
                if i is not None and j+1 in ends and (not start or s[start-1] not in heads[i]):
                    ends[start] = (i, j+1)
                    break
        require(0 in ends, "No stable decomposition")
        counts, j = Counter(), 0
        while j < len(s):
            i, j = ends[j]
            counts[i] += 1
        return counts

    lengths = [list(map(len, species))]
    for _ in range(2003):
        lengths.append([sum(lengths[-1][j] for j in r) for r in rows])
    return lengths, split


def dot(counts, terms):
    return sum(n * terms[j] for j, n in counts.items())


def check_days(bounds):
    lengths, split = decay_data()
    raw = [sum(c * lengths[k][i] for k, c in enumerate(P)) for i in range(94)]
    gain = [sum(c * (lengths[k+1][i] - lengths[k][i]) for k, c in enumerate(P))
            for i in range(94)]
    require(gain == [0] * 94 and raw.count(0) == 12, "Recurrence check")
    # The 4 in Pu and Np can stand for 0. A day-24 list starting from [0]
    # uses that symbol only at its end.
    for seed in [(0,), (3,), (2, 2)]:
        s = after(seed, 24)
        z = split(tuple(4 if d == 0 else d for d in s))
        value = dot(z, raw)
        require(value == (-12 if seed == (2, 2) else 4), "Raw-length residual")
        print(f"Day 24, seed {list(seed)}: raw residual {value}, gain residual {dot(z, gain)}")

    # The earlier-day test uses the finite set G7 in Main.lean. At day 9,
    # each piece has the lengths of one of these 666 words. Evolve another
    # 15 days literally, then use the verified decay rows for later days.
    blocks = re.findall(r"def gc\d+ : List Nat := (\[[^\]]+\])", source("Tables"))
    codes = [n for b in blocks for n in ast.literal_eval(b)]
    require(len(codes) == len(set(codes)) == 666, "Good word count")
    require(all(oct(n).startswith("0o1") for n in codes), "Base-8 marker")
    words = [tuple(map(int, oct(n)[3:])) for n in codes]
    require(all(w and set(w) <= {1, 2, 3, 4} for w in words), "Good word alphabet")
    pieces = [split(after(w, 15)) for w in words if w != (2, 2)]
    require(len(pieces) == 665, "Hydrogen count")
    for k, start, lo, q, _, hi in bounds:
        def margins(t):
            return ([q*y - lo*x for x, y in zip(lengths[t], lengths[t+1])],
                    [hi*x - q*y for x, y in zip(lengths[t], lengths[t+1])])

        def inv(t):
            lower, upper = margins(t)
            return all(lower[i] >= 4*(lo-q) and upper[i] >= 0
                       for i in range(94) if i != 3)

        first = next(t for t in range(start-23) if inv(t))
        require(first == start-24, "First passing day")
        lower, upper = margins(first - 1)
        require(all(dot(z, lower) >= 4*(lo-q) and dot(z, upper) >= 0 for z in pieces),
                "Earlier day test on G7")
        print(f"{k:3} places: first Inv day {first}, type starts {start} -> {start+1}, "
              f"G7 check passes for {start-1} -> {start}")


if __name__ == "__main__":
    check_days(read_bounds(polynomial_checks()))
    if len(sys.argv) > 2:
        prior = Path(sys.argv[2]).read_text(encoding="utf8")
        match = re.search(r"def coeff73 : List ℤ := (\[.*?\])", prior, re.S)
        require(match, "Cannot read the earlier coeff73")
        product = [a - b for a, b in zip([0, 0] + P, P + [0, 0])]
        require(ast.literal_eval(match[1]) == product, "Earlier polynomial differs")
        print("All 74 coefficients match (X^2 - 1) P(X) in PR 68632.")
    print("All independent arithmetic checks passed.")
