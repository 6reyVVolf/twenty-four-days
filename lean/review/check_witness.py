#!/usr/bin/env python3
"""Finite checks for 6reyVVolf/twenty-four-days, revision 5e97c60.

Run with Python 3.10 or later. Supply the repository root as the first argument.
No project code is executed. Two additional comparisons are optional.

  python3 check_witness.py /path/to/twenty-four-days
  pdftotext -layout article.pdf article.txt
  python3 check_witness.py /path/to/twenty-four-days --paper article.txt \
    --other /path/to/conway-cosmological-lean-proof

The paper is https://arxiv.org/pdf/2409.20341 (16-page version).
The other checkout is MarcPotempa/conway-cosmological-lean-proof at 0399548.
"""
import argparse
import ast
import re
from collections import Counter
from itertools import groupby
from pathlib import Path


def check(truth, msg):
    if not truth:
        raise ValueError(msg)


def table(text, name="elems"):
    raw = text.split(" " + name + " :", 1)[1].split(":=", 1)[1].split("\n]", 1)[0] + "]"
    raw = re.sub(r"/-.*?-/", "", raw).replace(";", ",").strip()
    return tuple(map(tuple, ast.literal_eval(raw)))


def template(text, name):
    body = text.split(" " + name + " (", 1)[1].split(":=", 1)[1].split("]", 1)[0]
    parts = body.strip().removeprefix("[").replace(";", ",").split(",")
    check(parts[-1].strip() in ("d", "m"), "missing final parameter in " + name)
    return tuple(map(int, parts[:-1]))


def look(s):
    return tuple(y for x, g in groupby(s) for y in (sum(1 for _ in g), x))


def day(s, n):
    for _ in range(n):
        s = look(s)
    return s


def compare_paper(path, common, isotopes):
    rows = {}
    body = path.read_text(encoding="utf8").split("APPENDIX: PERIODIC TABLE", 1)[1]
    for line in body.splitlines():
        match = re.fullmatch(r"\s*(\d+)\s*([A-Z][a-z]?)\s+(.+?)\s+([123]+𝑑?)\s*", line)
        if match:
            number, name, kids, word = match.groups()
            symbols = tuple(map(int, word.replace("𝑑", "4")))
            rows[int(number)] = (name, list(map(int, re.findall(r"\d+", kids))), symbols)
    check(sorted(rows) == list(range(1, 95)), "table extraction incomplete")
    check({rows[i][2] for i in range(1, 93)} == set(common), "common table mismatch")
    for i in (93, 94):
        name, _, symbols = rows[i]
        check(symbols == isotopes[name] + (4,), "template mismatch " + name)
    for name, kids, symbols in rows.values():
        check(look(symbols) == sum((rows[j][2] for j in kids), ()), "decay mismatch " + name)
    print("Paper matches all 92 common words and 2 templates. All 94 one-day decays match at m = 4.")


def prefix_counts(s, common):
    # The initial empty prefix has one parse. Extend each reachable prefix.
    count = [1] + [0] * len(s)
    for i in range(len(s)):
        if count[i]:
            for e in common:
                if s[i:i+len(e)] == e:
                    count[i+len(e)] += count[i]
    return count[-1], max(i for i, n in enumerate(count) if n)


def suffix_counts(s, common, steps):
    # A cut before e cannot survive if its left digit ever meets the head of e.
    # The left digit remains constant. Here we test days 0 through steps - 1.
    # A positive count by itself does not prove permanence.
    banned = {e: {day(e, i)[0] for i in range(steps)} for e in common}
    count = [0] * len(s) + [1]
    for i in reversed(range(len(s))):
        for e in common:
            if s[i:i+len(e)] == e and (i == 0 or s[i-1] not in banned[e]):
                count[i] += count[i+len(e)]
    return count[0]


def cut_histogram(words):
    counts = Counter()
    for e in words:
        for i in range(1, len(e)):
            a, b, w = e[:i], e[i:], e
            for n in range(1, 10):
                a, b, w = look(a), look(b), look(w)
                if a + b != w:
                    counts[n] += 1
                    break
            else:
                raise ValueError(f"cut at {i} of {e} survived nine steps")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--paper", type=Path)
    parser.add_argument("--other", type=Path)
    args = parser.parse_args()

    def read(path):
        return path.read_text(encoding="utf8")

    lean = read(args.root / "lean/LookAndSay/Defs.lean")
    common = table(lean)
    check(common == table(read(args.root / "Cosmo.v")), "Coq common table mismatch")
    check(len(common) == len(set(common)) == 92 and sum(map(len, common)) == 1223, "size")
    check(all(e and set(e) <= {1, 2, 3} for e in common), "empty word or bad alphabet")
    check(list(common) == sorted(common, key=len), "order")
    isotopes = {k: template(lean, k) for k in ("Pu", "Np")}
    every = read(args.root / "Every.v")
    for k, prefix in isotopes.items():
        check(template(every, k) == prefix, "Coq template mismatch " + k)
    print("Lean and Coq agree on 92 distinct nonempty words in order (1,223 symbols) and both templates.")
    if args.other:
        other = read(args.other / "Conway/Elements.lean")
        check(Counter(table(other, "commonElements")) == Counter(common), "other Lean table")
        for k, prefix in isotopes.items():
            check(template(other, k) == prefix, "other Lean template mismatch " + k)
        print("Other Lean project matches the same set and templates.")
    if args.paper:
        compare_paper(args.paper, common, isotopes)

    for m in (0, 4, 123):
        counts = cut_histogram(common + tuple(p + (m,) for p in isotopes.values()))
        print(f"m = {m}, {sum(counts.values())} cuts. First mismatches by day {dict(sorted(counts.items()))}")
    for n in (23, 24):
        s = day((3, 3, 3, 2, 2, 2, 1, 1, 2), n)
        check(set(s) <= {1, 2, 3}, "unexpected symbol in witness")
        count, farthest = prefix_counts(s, common)
        trials = [suffix_counts(s, common, k) for k in range(4)]
        check(trials[0] == count, "prefix and suffix counts disagree")
        check((count == 0) == (n == 23), "unexpected witness result")
        print(f"Day {n}, length {len(s)}, longest parsable prefix {farthest}, ordinary parses {count:,}.")
        print(f"After requiring 1, 2, 3 independent steps, {trials[1:]} parses survive.")


if __name__ == "__main__":
    main()
