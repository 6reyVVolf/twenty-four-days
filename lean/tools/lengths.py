#!/usr/bin/env python3
"""lengths.py: checks, outside Lean, on the files about lengths.

Usage, from the folder that holds lakefile.toml:

    python3 tools/lengths.py

It needs Python 3 and nothing else, and takes under a minute. Nothing here is proved
and nothing in the Lean files rests on it. It reads the 92 elements, the decay table,
Conway's polynomial and the numbers of the growth theorems out of the Lean files,
and holds them against strings that it evolves itself:

1. the decay table is the only way to cut each species' next day into species that
   stay apart;
2. the lengths the table gives are the lengths of the real strings, for the species
   and for a list of seeds from day 24 on;
3. the gains of those seeds obey Conway's polynomial from day 24;
4. each growth theorem's two inequalities hold for those seeds from its day on,
   and its day is the first on which the table allows it;
5. the polynomial changes sign across each bracket.
"""
import os, re, sys
from itertools import groupby

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LookAndSay') + os.sep

def read(name):
    return open(ROOT + name, encoding='utf-8').read()

def check(truth, msg):
    if not truth:
        raise SystemExit('FAILED: ' + msg)

def look(s):
    return tuple(y for x, g in groupby(s) for y in (sum(1 for _ in g), x))

def day(s, n):
    for _ in range(n):
        s = look(s)
    return s

# ---------------------------------------------------------------- what the Lean files say
src = read('Defs.lean')
i = src.index('def elems : List (List Nat) := [')
ELEMS = [tuple(int(x) for x in r.split(',')) for r in re.findall(r'\[([0-9,]+)\]', src[i:src.index('\n]', i)])]
check(len(ELEMS) == 92 and sum(map(len, ELEMS)) == 1223, 'the 92')
PU = (3,1,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1)
NP = (1,3,1,1,2,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1)
SPECIES = ELEMS + [PU + (4,), NP + (4,)]
H = SPECIES.index((2, 2))
check(H == 3, 'hydrogen is species 3')

src = read('Lengths.lean')
i = src.index('def decay : List (List Nat) := [')
DECAY = [[int(x) for x in r.split(',')] for r in re.findall(r'\[([0-9,]+)\]', src[i:src.index('\n]', i)])]
check(len(DECAY) == 94, 'ninety-four rows')

src = read('Polynomial.lean')
i = src.index('def conway : List Int := [')
CONWAY = [int(x) for x in re.findall(r'-?\d+', src[i + 26:src.index(']', i + 26)])]
check(len(CONWAY) == 72 and CONWAY[-1] == 1 and sum(CONWAY) == -6, "Conway's polynomial")

src = read('Constant.lean')
GROWTH = [tuple(map(int, m)) for m in re.findall(
    r'theorem growth_(\d+) .*?\(hn : (\d+) ≤ n\) :\s+(\d+) \* len n u ≤ (\d+) \* len \(n \+ 1\) u ∧\s+'
    r'(\d+) \* len \(n \+ 1\) u ≤ (\d+) \* len n u', src)]
check(len(GROWTH) == 5, 'five growth theorems')

# ---------------------------------------------------------------- 1. the decay table
DAYS = 14          # a cut that holds for nine days holds for ever (Lairez and Storozhenko)
HEADS = [{day(e, k)[0] for k in range(DAYS)} for e in SPECIES]

def cuts(s, last_any=False):
    """Every way to write s as species end to end, no cut touched within DAYS days:
    how many ways there are, and one of them. With last_any, a transuranic species may
    end in any number but 1, 2 and 3."""
    def pieces(i):
        for j, f in enumerate(SPECIES):
            n = len(f)
            if i + n > len(s):
                continue
            if j >= 92 and last_any:
                fits = s[i:i+n-1] == f[:-1] and s[i+n-1] not in (1, 2, 3)
            else:
                fits = s[i:i+n] == f
            if fits and (i == 0 or s[i-1] not in HEADS[j]):
                yield j, n
    ways = [0] * len(s) + [1]              # ways[i]: ways to write s[i:], given what stands before
    for i in reversed(range(len(s))):
        ways[i] = sum(ways[i + n] for j, n in pieces(i))
    one, i = [], 0
    while i < len(s) and ways[i]:
        j, n = next((j, n) for j, n in pieces(i) if ways[i + n])
        one.append(j); i += n
    return ways[0], one

for i, e in enumerate(SPECIES):
    count, one = cuts(look(e))
    check(count == 1 and one == DECAY[i], 'row %d of the decay table' % i)
print('1. Each of the 94 rows is the one way to cut that species, a day on, into species that stay apart for %d days.' % DAYS)

# ---------------------------------------------------------------- 2. the lengths
NMAX = 2110
V = [[len(e) for e in SPECIES]]
for n in range(NMAX):
    V.append([sum(V[-1][j] for j in DECAY[i]) for i in range(94)])
for i, e in enumerate(SPECIES):
    s = e
    for n in range(21):
        check(len(s) == V[n][i], 'length of species %d on day %d' % (i, n))
        s = look(s)

SEEDS = [(1,), (2,), (3,), (2, 2, 2), (3, 3, 3, 2, 2, 2, 1, 1, 2), (1, 1, 1, 1), (4,), (0,), (9, 9, 9, 9, 9, 0, 7, 7),
         (1, 2, 3, 1, 2, 3), (3, 1, 4, 1, 5, 9, 2, 6), (7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7), (2, 2, 1), (1, 2, 2),
         (123456, 0, 0, 5), (3, 3, 3, 3, 3)]
LAST = 40
TABLE_LEN = {}
for u in SEEDS:
    s = day(u, 24)
    count, idx = cuts(s, last_any=True)
    check(count == 1, 'day 24 of %s cuts into species in one way' % (u,))
    real = []
    for n in range(24, LAST + 1):
        real.append(len(s)); s = look(s)
    for m, r in enumerate(real):
        check(r == sum(V[m][j] for j in idx), 'length of %s on day %d' % (u, 24 + m))
    TABLE_LEN[u] = [sum(V[m][j] for j in idx) for m in range(NMAX - 1)]       # day 24 + m
    check(any(j != H for j in idx), 'a species other than hydrogen in day 24 of %s' % (u,))
print('2. The table gives the real lengths: of each species for 20 days, and of %d seeds on days 24 to %d.' % (len(SEEDS), LAST))

# ---------------------------------------------------------------- 3. Conway's polynomial
for u in SEEDS:
    L = TABLE_LEN[u]
    g = [L[m + 1] - L[m] for m in range(400)]
    for n in range(300):
        check(sum(c * g[n + k] for k, c in enumerate(CONWAY)) == 0, 'recurrence for %s on day %d' % (u, 24 + n))
plain = 0
for i in range(94):
    g = [V[m + 1][i] - V[m][i] for m in range(400)]
    check(all(sum(c * g[n + k] for k, c in enumerate(CONWAY)) == 0 for n in range(300)), 'recurrence for species %d' % i)
    plain += all(sum(c * V[n + k][i] for k, c in enumerate(CONWAY)) == 0 for n in range(300))
check(0 < plain < 94, 'the gains are needed')
print("3. The gains obey Conway's polynomial: for each species from day 0, and for each seed on days 24 to 323.")
print("   (The lengths themselves obey it for %d species of 94, so the theorem is about gains.)" % plain)

# ---------------------------------------------------------------- 4. the growth theorems
def species_ok(lo, q, hi, N):
    d = lo - q
    return all(lo * V[N][i] + 4 * d <= q * V[N + 1][i] and q * V[N + 1][i] <= hi * V[N][i]
               for i in range(94) if i != H)
for k, first, lo, q, q2, hi in GROWTH:
    check(q == q2 == 10 ** k and hi == lo + 1, 'shape of growth_%d' % k)
    N = first - 24
    check(species_ok(lo, q, hi, N), 'the check of growth_%d on day %d' % (k, N))
    check(not species_ok(lo, q, hi, N - 1), 'day %d is the first for growth_%d' % (N, k))
    for u in SEEDS:
        L = TABLE_LEN[u]
        for m in range(N, NMAX - 2):
            check(lo * L[m] <= q * L[m + 1] <= hi * L[m], 'growth_%d for %s on day %d' % (k, u, 24 + m))
    print('4. growth_%d: %d.%s to %d.%s from day %d on; the table allows it from day %d and not from day %d.'
          % (k, lo // q, str(lo % q).zfill(k)[:12] + ('...' if k > 12 else ''), hi // q,
             str(hi % q).zfill(k)[:12] + ('...' if k > 12 else ''), first, N, N - 1))

# ---------------------------------------------------------------- 5. the sign of the polynomial
def scaled(a, b):
    return sum(c * a ** k * b ** (71 - k) for k, c in enumerate(CONWAY))
for k, first, lo, q, q2, hi in GROWTH:
    check(scaled(lo, q) < 0 < scaled(hi, q), 'sign change for %d places' % k)
print("5. Conway's polynomial is below zero at each lower bound and above zero at each upper bound.")
print('All checks passed.')
