#!/usr/bin/env python3
"""Optional generator for WordData.lean and StateData.lean.

Usage: python3 regenerate.py [--output NEW_DIRECTORY]
By default compare both generated texts with the bundled files. The Lean proof
does not run or trust this program. All values used in the arithmetic are integers.
"""
import argparse
import ast
import re
from collections import deque
from functools import lru_cache
from itertools import groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "upstream" / "LookAndSay"
S = 10**15
DENOMINATOR = 10**26
BASE = 400_000
EMPTY = (((0, 0),) * 7, ())


def source_list(module, name):
    text = (SOURCE / (module + ".lean")).read_text(encoding="utf8")
    body = text.split("def " + name + " : List ", 1)[1]
    body = body.split(":= [", 1)[1].split("\n]", 1)[0]
    return ast.literal_eval("[" + re.sub(r"--[^\n]*", "", body) + "]")


def species():
    result = list(map(tuple, source_list("Defs", "elems")))
    source = (SOURCE / "Defs.lean").read_text(encoding="utf8")
    for name in ("Pu", "Np"):
        text = source.split("def " + name + " (m : Nat) : List Nat :=", 1)[1]
        literal = text.split("]", 1)[0].strip().replace("m", "4") + "]"
        result.append(tuple(ast.literal_eval(literal)))
    return result


WORDS = species()
INDEX = {w: i for i, w in enumerate(WORDS)}
DECAY = source_list("Lengths", "decay")
PRINTED, ROUNDED, ULP = [source_list("PeriodicTable", s + "L") for s in ("printed", "rounded", "ulp")]


def look(w):
    return tuple(z for x, g in groupby(w) for z in (sum(1 for _ in g), x))


def cyclic(q, final):
    # Prefix test for a cut after a 2. See LookAndSay.Split.
    if not q:
        return False
    if q[0] == 1:
        if len(q) < 2:
            return False
        if q[1] != 1:
            return final if len(q) == 2 else q[2] != q[1]
        return len(q) >= 3 and q[2] == 1 and (final if len(q) == 3 else q[3] != 1)
    if q[0] != 3:
        return False
    if len(q) == 1:
        return final
    if q[1] == 3:
        return False
    if len(q) == 2:
        return final
    if q[2] != q[1]:
        return True
    return final if len(q) == 3 else q[3] != q[1]


def split(w, final):
    blocks, start = [], 0
    for i in range(1, len(w)):
        if w[i-1] == 2:
            take = cyclic(w[i:], final)
        else:
            take = w[i:i+2] == (2, 2) and ((final and i+2 == len(w)) or cyclic(w[i+2:], final))
        if take:
            blocks.append(w[start:i])
            start = i
    if final and w:
        blocks.append(w[start:])
        start = len(w)
    return tuple(blocks), w[start:]


@lru_cache(None)
def advance(state, data, finish):
    memory, buf = state
    nxt = []
    for length, x in memory:
        output = []
        for y in data:
            if length and x != y:
                output.extend((length, x))
                length = 0
            length += 1
            x = y
        if finish and length:
            output.extend((length, x))
        nxt.append((length, x))
        data = output
    out, tail = split(buf + tuple(data), finish)
    return (EMPTY if finish else (tuple(nxt), tail)), out


def steps(g):
    # Here 1 means the next run begins at a count, as in CertInput.
    p, prev, even, mode = g
    if p == 1 and mode == 2:
        yield None, ()
    for c in range(1, 3+p):
        touched = p == 0 or c != 1
        for d in (1, 2, 3, 4):
            if d != 4 and (d == prev or (touched and d == even)):
                continue
            nxt_mode = 1 if mode == 0 and c == d == 2 else 2
            yield ((p+c) % 2, d, d if touched else even, nxt_mode), (c, d)


def graph():
    states = [((1, 0, 0, 0), EMPTY)]
    index = {states[0]: 0}
    words, edges = {}, []
    for g, st in states:
        row = []
        for g2, data in steps(g):
            st2, label = advance(st, data, g2 is None or data[-1] == 4)
            if g2 is None:
                b = -1
            else:
                key = (g2, st2)
                if key not in index:
                    index[key] = len(states)
                    states.append(key)
                b = index[key]
            row.append((b, tuple(words.setdefault(w, len(words)) for w in label)))
        edges.append(row)
    return states, edges, list(words)


def hits(w, n=15):
    out = []
    for p in split(w, True)[0]:
        if p in INDEX:
            out.append(100*n + INDEX[p])
        elif n:
            out.extend(hits(look(p), n-1))
        else:
            raise ValueError("unsettled word")
    return out


def powers():
    # Matrix row i gives the whole descendant population of species i.
    m = [[int(i == j) for j in range(94)] for i in range(94)]
    saved = {}
    for n in range(277):
        if 235 <= n <= 250 or 261 <= n <= 276:
            saved[n] = m
        m = [[sum(col) for col in zip(*(m[k] for k in row))] for row in DECAY]
    return saved


def weights(terms, matrices):
    # Share a coordinate for 366 inequalities. Give separate coordinates
    # to the upper sides of printed Rh and rounded Rb.
    bounds = [[], [], []]
    for t, center, factor in [(235, PRINTED, 1), (261, ROUNDED, 2)]:
        counts = [sum(col) for col in zip(*(matrices[t+a//100][a % 100] for a in terms))]
        total = sum(counts)
        for j in range(92):
            delta = factor * (S * counts[j] - center[j] * total)
            den = DENOMINATOR * ULP[j]
            bounds[0].append((ULP[j] * total + delta) // den)
            slot = {(235, 79): 1, (261, 42): 2}.get((t, j), 0)
            bounds[slot].append((ULP[j] * total - delta) // den)
    return tuple(map(min, bounds))


def potentials(edges, values, coord):
    # Work back from the end. The final proof checks only the edge inequalities.
    reverse = [[] for _ in range(len(edges)+1)]
    for a, row in enumerate(edges):
        for b, label in row:
            reverse[b].append((a, sum(values[i][coord] for i in label)))
    need = [None] * len(reverse)
    need[-1] = 0
    todo, queued = deque([-1]), {-1}
    while todo:
        b = todo.popleft()
        queued.remove(b)
        for a, cost in reverse[b]:
            v = need[b] - cost
            if need[a] is None or need[a] < v:
                need[a] = v
                if a not in queued:
                    todo.append(a)
                    queued.add(a)
    if need[0] >= 0:
        raise ValueError("no strict margin at the start")
    print(f"Coordinate {coord} requires {need[0]} at the start")
    need[0] = 0
    return need[:-1]


def encode(seq):
    v = 1
    for x in seq:
        v = 8*v+x
    return v


def state_code(s):
    g, (machine, buf) = s
    return encode(g + sum(machine, ()) + buf)


def pack(v):
    if not all(0 <= BASE+x < 10**6 for x in v):
        raise ValueError("outside digit range")
    return sum((BASE+x)*10**(6*i) for i, x in enumerate(v))


def node(row, left, right):
    k, v, ts = row
    data = f"({k},{v}," + str(ts).replace(" ", "") + ")"
    return f"(.node {left} {k} {data} {right})"


def tree(rows):
    if not rows:
        return ".leaf"
    mid = len(rows)//2
    return node(rows[mid], tree(rows[:mid]), tree(rows[mid+1:]))


def module(name, rows, size):
    lines = ["import CertDefs", "open LookAndSay", "namespace SharpDays",
             "set_option maxRecDepth 10000", "set_option maxHeartbeats 2000000"]

    def emit(n, rs):
        if len(rs) <= size:
            body = tree(rs)
        else:
            mid = len(rs)//2
            emit(n+"L", rs[:mid])
            emit(n+"R", rs[mid+1:])
            body = node(rs[mid], n+"L", n+"R")
        lines.append(f"def {n} : Tbl := {body}")

    emit(name, rows)
    return "\n".join(lines) + "\nend SharpDays\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="optional new directory for generated Lean data")
    args = parser.parse_args()
    states, edges, words = graph()
    print(f"{len(states)} states, {sum(map(len,edges))} edges, {len(words)} output blocks")
    matrices = powers()
    terms = [hits(w) for w in words]
    values = [weights(ts, matrices) for ts in terms]
    credits = list(zip(*(potentials(edges, values, i) for i in range(3))))
    word_rows = sorted((encode(w), pack(v), ts) for w, v, ts in zip(words, values, terms))
    state_rows = sorted((state_code(st), pack(v), []) for st, v in zip(states, credits))
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    for file, text in (("WordData.lean", module("wordsT", word_rows, 40)),
                       ("StateData.lean", module("statesT", state_rows, 64))):
        if args.output:
            (args.output / file).write_bytes(text.encode("utf8"))
        if text.encode("utf8") != (ROOT / file).read_bytes():
            raise SystemExit(f"Generated data differ from {file}")
        print(f"{file} reproduced byte for byte")


if __name__ == "__main__":
    main()
