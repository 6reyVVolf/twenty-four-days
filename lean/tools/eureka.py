#!/usr/bin/env python3
"""eureka.py: the numbers printed in Conway's paper, held against this library.

Usage, from the folder that holds lakefile.toml:

    python3 tools/eureka.py              the checks below
    python3 tools/eureka.py --lean DIR   write PeriodicTable.lean into DIR, and stop

It needs Python 3 and nothing else, and takes about half a minute. Nothing here is proved.
One Lean file rests on it for its data: `LookAndSay/PeriodicTable.lean` holds the 92
printed abundances, and the 92 shares rounded afresh, as this script writes them. Its
theorems are about those numbers whatever they are; check 4 holds that file against
this one.

The paper is J. H. Conway, "The Weird and Wonderful Chemistry of Audioactive Decay",
Eureka 46 (January 1986), pages 5 to 16. The numbers below were read off the scan in
the Archimedeans' own Eureka Digital Archive (linked from archim.org.uk/publications;
its cover sheet gives the licence as CC BY 4.0) on 18 December 2026: the Periodic Table
of pages 8 and 9, and the polynomial and its root on page 16. Each was read from the
scan's text layer, typed in, and then held by eye against a close-up of the page.
Afterwards the table was held against the one on Wikipedia's page for the sequence
(a stored copy of 4 September 2026, fetched on 18 December 2026 through a tool that
reads a page and answers questions about it). 90 of the 92 rows are the same digit for
digit, among them all fifteen whose last digit is not the rounded one (check 3). The two
that differ are neon and nickel: the paper has 11109.006821 and 13871.124200, which
are what the decay table gives, and that copy has 11109.006696 and 13871.123200.

This script reads the 92 elements, the decay table and Conway's polynomial out of the
Lean files and checks:

1. the polynomial printed on page 16 is `conway`, coefficient for coefficient;
2. the root printed on page 16 agrees with the polynomial's largest root to 31 decimal
   places and no further;
3. each of the 92 abundances printed on pages 8 and 9 is within one unit of its last
   printed place of the share that the decay table gives 480 days on from one atom of
   uranium, and which of them are that share rounded;
4. `LookAndSay/PeriodicTable.lean` is what this script writes;
5. day 254 is the first day on which the check that `periodic_table` rests on succeeds,
   and with half a unit in place of one it does not on any of the days 0 to 599; for
   the table rounded afresh,
   with half a unit, day 280 is the first;
6. on day 253 yttrium alone is still outside the table, by its palladium and its
   rhodium, which is what `review/TableEvery.lean` proves of the palladium; and from
   day 254 to day 600 each of the 93 species other than hydrogen, alone, is inside it;
7. the two seeds with which a reviewer's proof (the folder `EarliestDays`) shows that
   days 258 and 284 are too early: 2212212212233312 has too much rhodium on day 258,
   and 11211322112 too much rubidium for the rounded table on day 284.

Not held against the scan: the third column of the table, the strings themselves. The
atomic numbers here are those of the table on Wikipedia's page for the sequence, which
gives the same 92 strings as `elems`. Two things tie each number to its string, and
check 3 tests both. A printed abundance attached to the wrong string is caught unless
the two strings have the same share to eleven figures. Only uranium and strontium do:
their shares are equal exactly, since yttrium falls into one atom of each and nothing
else makes either, and the paper prints one number for both. Those two are told apart
by the chain that the table's third column is headed by: element 92 is the string 3,
and each element below it stands in what the next one falls into a day on. (The
automatic review of the pull request found that exception.)
"""
import os, re, sys
from fractions import Fraction

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LookAndSay') + os.sep

def read(name):
    return open(ROOT + name, encoding='utf-8').read()

def check(truth, msg):
    if not truth:
        raise SystemExit('FAILED: ' + msg)

# ---------------------------------------------------------------- what the paper prints

# Page 16. Seven rows as printed, each term as (coefficient, exponent). There is a gap in
# the fifth row where a term in x^22 would stand and in the seventh where x^8 would.
POLY_ROWS = [
    [(1, 71), (-1, 69), (-2, 68), (-1, 67), (2, 66), (2, 65), (1, 64), (-1, 63), (-1, 62), (-1, 61)],
    [(-1, 60), (-1, 59), (2, 58), (5, 57), (3, 56), (-2, 55), (-10, 54), (-3, 53), (-2, 52), (6, 51)],
    [(6, 50), (1, 49), (9, 48), (-3, 47), (-7, 46), (-8, 45), (-8, 44), (10, 43), (6, 42), (8, 41)],
    [(-5, 40), (-12, 39), (7, 38), (-7, 37), (7, 36), (1, 35), (-3, 34), (10, 33), (1, 32), (-6, 31)],
    [(-2, 30), (-10, 29), (-3, 28), (2, 27), (9, 26), (-3, 25), (14, 24), (-8, 23), (-7, 21)],
    [(9, 20), (3, 19), (-4, 18), (-10, 17), (-7, 16), (12, 15), (7, 14), (2, 13), (-12, 12), (-4, 11)],
    [(-2, 10), (5, 9), (1, 7), (-7, 6), (7, 5), (-4, 4), (12, 3), (-6, 2), (3, 1), (-6, 0)],
]

# Page 16: the largest root, "approximately", as Atkin evaluated it.
LAMBDA = '1.3035772690342963912570991121525498'

# Pages 8 and 9: atomic number, symbol, abundance in atoms per million, as printed.
TABLE = """
92 U 102.56285249      91 Pa 9883.5986392     90 Th 7581.9047125     89 Ac 6926.9352045
88 Ra 5313.7894999     87 Fr 4076.3134078     86 Rn 3127.0209328     85 At 2398.7998311
84 Po 1840.1669683     83 Bi 1411.6286100     82 Pb 1082.8883285     81 Tl 830.70513293
80 Hg 637.25039755     79 Au 488.84742982     78 Pt 375.00456738     77 Ir 287.67344775
76 Os 220.68001229     75 Re 169.28801808     74 W 315.56655252      73 Ta 242.07736666
72 Hf 2669.0970363     71 Lu 2047.5173200     70 Yb 1570.6911808     69 Tm 1204.9083841
68 Er 1098.5955997     67 Ho 47987.529438     66 Dy 36812.186418     65 Tb 28239.358949
64 Gd 21662.972821     63 Eu 20085.668709     62 Sm 15408.115182     61 Pm 29820.456167
60 Nd 22875.863883     59 Pr 17548.529287     58 Ce 13461.825166     57 La 10326.833312
56 Ba 7921.9188284     55 Cs 6077.0611889     54 Xe 4661.8342720     53 I 3576.1856107
52 Te 2743.3629718     51 Sb 2104.4881933     50 Sn 1614.3946687     49 In 1238.4341972
48 Cd 950.02745646     47 Ag 728.78492056     46 Pd 559.06537946     45 Rh 428.87015041
44 Ru 328.99480576     43 Tc 386.07704943     42 Mo 296.16736852     41 Nb 227.19586752
40 Zr 174.28645997     39 Y 133.69860315      38 Sr 102.56285249     37 Rb 78.678000089
36 Kr 60.355455682     35 Br 46.299868152     34 Se 35.517547944     33 As 27.246216076
32 Ge 1887.4372276     31 Ga 1447.8905642     30 Zn 23571.391336     29 Cu 18082.082203
28 Ni 13871.124200     27 Co 45645.877256     26 Fe 35015.858546     25 Mn 26861.360180
24 Cr 20605.882611     23 V 15807.181592      22 Ti 12126.002783     21 Sc 9302.0974443
20 Ca 56072.543129     19 K 43014.360913      18 Ar 32997.170122     17 Cl 25312.784218
16 S 19417.939250      15 P 14895.886658      14 Si 32032.812960     13 Al 24573.006696
12 Mg 18850.441228     11 Na 14481.448773     10 Ne 11109.006821     9 F 8521.9396539
8 O 6537.3490750       7 N 5014.9302464       6 C 3847.0525419       5 B 2951.1503716
4 Be 2263.8860325      3 Li 4220.0665982      2 He 3237.2968588      1 H 91790.383216
"""

# The 92 strings by atomic number, hydrogen first, as on Wikipedia's page for the sequence.
BY_NUMBER = """
22 13112221133211322112211213322112 312211322212221121123222112
111312211312113221133211322112211213322112 1321132122211322212221121123222112
3113112211322112211213322112 111312212221121123222112 132112211213322112 31121123222112
111213322112 123222112 3113322112 1113222112 1322112 311311222112 1113122112 132112 3112
1112 12 3113112221133112 11131221131112 13211312 31132 111311222112 13122112 32112
11133112 131112 312 13221133122211332 31131122211311122113222 11131221131211322113322112
13211321222113222112 3113112211322112 11131221222112 1321122112 3112112 1112133
12322211331222113112211 1113122113322113111221131221 13211322211312113211 311322113212221
132211331222113112211 311311222113111221131221 111312211312113211 132113212221 3113112211
11131221 13211 3112221 1322113312211 311311222113111221 11131221131211 13211321 311311
11131 1321133112 31131112 111312 132 311332 1113222 13221133112 3113112221131112
111312211312 1321132 311311222 11131221133112 1321131112 311312 11132
13112221133211322112211213322113 312211322212221121123222113
111312211312113221133211322112211213322113 1321132122211322212221121123222113
3113112211322112211213322113 111312212221121123222113 132112211213322113 31121123222113
111213322113 123222113 3113322113 1113222113 1322113 311311222113 1113122113 132113 3113
1113 13 3
""".split()

# ---------------------------------------------------------------- what the Lean files say
src = read('Defs.lean')
i = src.index('def elems : List (List Nat) := [')
ELEMS = [r.replace(',', '') for r in re.findall(r'\[([0-9,]+)\]', src[i:src.index('\n]', i)])]
check(len(ELEMS) == 92 and sum(map(len, ELEMS)) == 1223, 'the 92')
check(len(BY_NUMBER) == 92 and sorted(BY_NUMBER) == sorted(ELEMS), 'the strings by atomic number are the 92')

src = read('Lengths.lean')
i = src.index('def decay : List (List Nat) := [')
DECAY = [[int(x) for x in r.split(',')] for r in re.findall(r'\[([0-9,]+)\]', src[i:src.index('\n]', i)])]
check(len(DECAY) == 94 and all(k < 92 for row in DECAY[:92] for k in row), 'the decay table')

src = read('Polynomial.lean')
i = src.index('def conway : List Int := [')
CONWAY = [int(x) for x in re.findall(r'-?\d+', src[i + 26:src.index(']', i + 26)])]
check(len(CONWAY) == 72, "Conway's polynomial")

# ---------------------------------------------------------------- 1. the polynomial
printed = [0] * 72
for row in POLY_ROWS:
    for a, e in row:
        check(printed[e] == 0, 'a power printed twice')
        printed[e] = a
check(printed == CONWAY, 'the polynomial of page 16 is `conway`')
check(sum(len(r) for r in POLY_ROWS) == 69 and [e for e in range(72) if printed[e] == 0] == [8, 22, 70],
      'sixty-nine terms; none in x^8, x^22 or x^70')
print('1. The polynomial printed on page 16 is `conway`: 69 terms, and 72 coefficients agree.')

# ---------------------------------------------------------------- 2. the root
def value(num, den):                      # the sign of the polynomial at num/den, exactly
    return sum(c * num ** k * den ** (71 - k) for k, c in enumerate(CONWAY))

places = len(LAMBDA) - 2
num, den = int(LAMBDA.replace('.', '')), 10 ** places
check(places == 34, 'thirty-four decimals are printed')
check(value(num, den) < 0, 'the polynomial is below zero at the printed number')
check(value(num + 20, den) < 0 < value(num + 21, den), 'the root lies 20 to 21 units of the 34th place above it')
check(value(num // 1000, 10 ** 31) < 0 < value(num // 1000 + 1, 10 ** 31), 'thirty-one decimals are the root\'s')
check(not value(num // 100, 10 ** 32) < 0 < value(num // 100 + 1, 10 ** 32), 'thirty-two are not')
print('2. The root printed on page 16, %s, has the first 31 decimals of the largest root.' % LAMBDA)
print('   Its decimals 32 to 34 are %s; the root, cut off there, has %s.' % (LAMBDA[-3:], str(num + 20)[-3:]))

# ---------------------------------------------------------------- 3. the abundances
# Follow the decay table from one atom of uranium. The numbers of atoms are whole numbers,
# so the shares on a day are exact fractions; they settle by a factor of about 0.89 a day.
# The shares used below are those of day 480. That 60 days more change nothing in their
# first 18 places is evidence that they have settled, and not a bound on what is left. The
# bounds that hold for every string and every late day are theorems: `periodic_table` and
# `rounded_table`, and in the reviewers' folders `exact_days`, `LateMargins.both` and
# `share_limit_every`.
def counts(days):
    v = [0] * 92
    v[ELEMS.index('3')] = 1
    for _ in range(days):
        w = [0] * 92
        for i, x in enumerate(v):
            if x:
                for k in DECAY[i]:
                    w[k] += x
        v = w
    return v

N = 480
a, b = counts(N), counts(N + 60)
share = [Fraction(10 ** 6 * x, sum(a)) for x in a]
check(all(abs(share[j] - Fraction(10 ** 6 * b[j], sum(b))) < Fraction(1, 10 ** 18) for j in range(92)),
      'the shares have settled to 18 places')

rows = re.findall(r'(\d+) ([A-Z][a-z]?) ([0-9.]+)', TABLE)
check(len(rows) == 92 and sorted(int(z) for z, _, _ in rows) == list(range(1, 93)), 'ninety-two rows')
# The numbering: element 92 is the string 3, and each element below it stands in what the
# next one falls into a day on. Uranium and strontium have one share and one printed
# number, so the abundances cannot tell those two apart; the chain does.
check(BY_NUMBER[91] == '3', 'element 92 is the string 3')
check(all(ELEMS.index(BY_NUMBER[n - 1]) in DECAY[ELEMS.index(BY_NUMBER[n])] for n in range(1, 92)),
      'each element stands in what the next one falls into')
u, sr, y = ELEMS.index('3'), ELEMS.index('3112112'), ELEMS.index('1112133')
check((BY_NUMBER[91], BY_NUMBER[37], BY_NUMBER[38]) == ('3', '3112112', '1112133'), 'uranium, strontium and yttrium')
check([i for i in range(94) if u in DECAY[i] or sr in DECAY[i]] == [y]
      and DECAY[y].count(u) == 1 and DECAY[y].count(sr) == 1, 'uranium and strontium come from yttrium alone, one of each')
check(share[u] == share[sr] and len(set(share)) == 91, 'their shares are equal, and no other two are')
check(len(set(p for _, _, p in rows)) == 91, 'and no other two printed numbers are equal')
check(all(len(p.replace('.', '')) == 11 for _, _, p in rows), 'eleven figures each')
exact, high, low = [], [], []
worst, worst_sym = Fraction(0), ''
total = Fraction(0)
for z, sym, p in rows:
    j = ELEMS.index(BY_NUMBER[int(z) - 1])
    unit = Fraction(1, 10 ** len(p.split('.')[1]))
    err = (Fraction(p) - share[j]) / unit           # in units of the last printed place
    check(abs(err) < 1, '%s is within one unit of its last place' % sym)
    if abs(err) > worst:
        worst, worst_sym = abs(err), sym
    total += Fraction(p)
    (exact if abs(err) < Fraction(1, 2) else high if err > 0 else low).append(sym)
check((len(exact), len(high), len(low)) == (77, 11, 4), 'seventy-seven, eleven and four')
# No printed number is within one unit of another element's share, those two apart.
stray = sorted((sa, sb) for za, sa, p in rows for zb, sb, _ in rows
               if za != zb and abs(Fraction(p) - share[ELEMS.index(BY_NUMBER[int(zb) - 1])]) < Fraction(1, 10 ** len(p.split('.')[1])))
check(stray == [('Sr', 'U'), ('U', 'Sr')], 'a number attached to another string is caught, uranium and strontium apart')
check(worst_sym == 'Rh' and Fraction(81, 100) < worst < Fraction(82, 100), 'the furthest is rhodium, 0.82 of a unit low')
check(high == 'Pa Th Xe Te Cd Pd Cl Al Mg Be He'.split() and low == 'Pb Au Pt Rh'.split(), 'which rows')
print('3. Against the shares 480 days on from one atom of uranium, all 92 abundances of pages 8 and 9')
print('   are within one unit of the last printed place (the furthest, rhodium, by %.2f of a unit).' % worst)
print('   %d are that share rounded; %d are one unit above that (%s)' % (len(exact), len(high), ', '.join(high)))
print('   and %d one below (%s).' % (len(low), ', '.join(low)))
print('   The printed column adds up to %s.' % str(float(total)))
print('   The numbering is the chain of the table from the string 3. Uranium and strontium have one')
print('   share and one printed number; no other two of the 92 do.')

# ---------------------------------------------------------------- 4. the Lean file
# In the order of `elems`: the printed abundance times 10^9, one unit of its last place,
# and the share itself rounded to that place.
P, U, R, NAME = [0] * 92, [0] * 92, [0] * 92, [''] * 92
for z, sym, p in rows:
    j = ELEMS.index(BY_NUMBER[int(z) - 1])
    dec = len(p.split('.')[1])
    P[j], U[j], NAME[j] = int(p.replace('.', '')) * 10 ** (9 - dec), 10 ** (9 - dec), '%s %s' % (z, sym)
    R[j] = int(share[j] * 10 ** dec + Fraction(1, 2)) * 10 ** (9 - dec)
HIGH = [j for j in range(92) if R[j] + U[j] == P[j]]
LOW = [j for j in range(92) if R[j] == P[j] + U[j]]
check(sorted(NAME[j].split()[1] for j in HIGH) == sorted(high), 'the eleven printed one unit high')
check(sorted(NAME[j].split()[1] for j in LOW) == sorted(low), 'the four printed one unit low')
check(sum(1 for j in range(92) if R[j] == P[j]) == 77, 'and seventy-seven printed as rounded')
H, AS, S, DAY, DAY2 = ELEMS.index('22'), ELEMS.index('11131221131211322113322112'), 10 ** 15, 254, 280
check(H == 3 and AS == 80, 'hydrogen is species 3 and arsenic species 80')
CHUNKS = [(a, min(8, 92 - a)) for a in range(0, 92, 8)]

def numbers(xs, names=None):
    if names:
        return '\n'.join('  %d%s  -- %s' % (xs[j], '' if j == 91 else ',', names[j]) for j in range(92))
    return ',\n'.join('  ' + ', '.join(str(xs[j]) for j in range(a, a + k)) for a, k in CHUNKS)

def cases(name):
    w = ['  by_cases h%d : j < %d\n  · exact %s%d (by omega) (by omega)' % (a, a + k, name, a) for a, k in CHUNKS[:-1]]
    return '\n'.join(w + ['  exact %s%d (by omega) (by omega)' % (name, CHUNKS[-1][0])])

def lean_table():
    four = ((P[H] - U[H]) // 10 ** 9, (P[H] + U[H]) // 10 ** 9 + 1,
            (P[AS] - U[AS]) // 10 ** 9, (P[AS] + U[AS]) // 10 ** 9 + 1)
    t = LEAN
    for key, val in [
            ('@PRINTED@', numbers(P, NAME)), ('@ULP@', numbers(U)), ('@ROUNDED@', numbers(R, NAME)),
            ('@CHUNKS@', '\n'.join('theorem chunk_%d : chunkB %d %d = true := by decide +kernel' % (a, a, k) for a, k in CHUNKS)),
            ('@HALVES@', '\n'.join('theorem half_%d : halfB %d %d = true := by decide +kernel' % (a, a, k) for a, k in CHUNKS)),
            ('@CASES1@', cases('of_chunk chunk_')), ('@CASES2@', cases('of_half half_')),
            ('@ARSENIC@', ', '.join(ELEMS[AS])),
            ('@H1@', str(four[0])), ('@H2@', str(four[1])), ('@A1@', str(four[2])), ('@A2@', str(four[3])),
            ('@E1@', str(P[H] - U[H])), ('@E2@', str(P[H] + U[H])), ('@E3@', str(P[AS] - U[AS])), ('@E4@', str(P[AS] + U[AS])),
            ('@HIGH@', ', '.join(map(str, HIGH))), ('@LOW@', ', '.join(map(str, LOW))),
            ('@HIGHNAMES@', ', '.join(NAME[j].split()[1] for j in HIGH)),
            ('@LOWNAMES@', ', '.join(NAME[j].split()[1] for j in LOW))]:
        check(key in t, 'the key ' + key)
        t = t.replace(key, val)
    check('@' not in t, 'every key filled in')
    return t

LEAN = """/-
PeriodicTable.lean: Conway's table of abundances, as he printed it, for every string.

J. H. Conway's paper of 1986 has a Periodic Table (Eureka 46, pages 8 and 9) that gives,
for each of the 92 common elements, its abundance: how many of every million atoms are
of that element, in the long run. Each is printed to eleven figures. This file holds the
92 printed numbers and proves that they are right to within one unit of the last printed
place, for every string but the empty one and 22, from day 278 on (`periodic_table`).
Fifteen of them are one unit of the last place away from the share rounded: the file
also holds the 92 shares rounded afresh to the same places, and proves those right to
within half a unit, both ends included, from day 304 on (`rounded_table`).

Reviewers' files outside this library go further. They have the bounds with "less
than", so that the fifteen are not the nearest; the first days on which the two tables
hold for every string, 259 and 285; and a limit for each share. See the folders
`EarliestDays` and `PeriodicTableChecks`.

The printed numbers were read off the scan in the Archimedeans' Eureka Digital Archive.
The script `tools/eureka.py` holds them by atomic number, says how they were read, works
out the rounded ones from the decay table, and writes this file. The proofs are checks
by Lean's kernel on day 254 and on day 280 of the decay table, for each element
(`chunk_0`, `half_0` and the rest), and `shares_of_table`.

This file is written by `python3 tools/eureka.py --lean LookAndSay`. Change the script,
not this file.
-/
import LookAndSay.Shares

namespace LookAndSay

/-- The abundances as printed, times 10⁹, in the order of `elems`: entry `j` is the
number of atoms of species `j` in every 10¹⁵. Each line names the element by Conway's
atomic number and symbol. -/
def printedL : List Nat := [
@PRINTED@
]

/-- One unit of the last printed place of each, times 10⁹. -/
def ulpL : List Nat := [
@ULP@
]

def printed (j : Nat) : Nat := printedL.getD j 0
def ulp (j : Nat) : Nat := ulpL.getD j 0

/-! ### The table as printed -/

/-- The check for the species from `a` on, `k` of them, on day 254: the lower bound is
the printed number less one unit of its last place, and the upper bound the printed
number and one unit. -/
noncomputable def chunkB (a k : Nat) : Bool :=
  (List.range' a k).all (fun j =>
    invSB j (printed j - ulp j) (printed j + ulp j) (10 ^ 15)
      (spareH (10 ^ 15) (printed 3 + ulp 3) j) 254)

theorem of_chunk {a k j : Nat} (h : chunkB a k = true) (h1 : a ≤ j) (h2 : j < a + k) :
    InvS j (printed j - ulp j) (printed j + ulp j) (10 ^ 15)
      (spareH (10 ^ 15) (printed 3 + ulp 3) j) 254 :=
  invS_of_check (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩))

@CHUNKS@

/-- On day 254 the invariant holds for each of the 92. -/
theorem table_inv {j : Nat} (hj : j < 92) :
    InvS j (printed j - ulp j) (printed j + ulp j) (10 ^ 15)
      (spareH (10 ^ 15) (printed 3 + ulp 3) j) 254 := by
@CASES1@

/-- **Conway's Periodic Table, as printed.** Take any finite string of natural numbers
but the empty one and 22, and any day `n` from 278 on (day 0 is the string itself). On
that day the string has a cutting into elements, in the sense of `every_string`, in which
each of the 92 common elements has the share of the atoms that Conway printed for it in
1986, to within one unit of the last printed place: where `printed j` atoms in 10¹⁵ are
printed for species `j`, and `ulp j` is the unit, its atoms are at least `printed j - ulp j`
and at most `printed j + ulp j` in every 10¹⁵ of the cutting's atoms. Transuranic atoms
are counted among the atoms, and are none of the 92. It is one cutting for all 92. -/
theorem periodic_table (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length :=
  shares_of_table 254 (10 ^ 15) (fun j => printed j - ulp j) (fun j => printed j + ulp j)
    (fun _ hj => table_inv hj) u hu h22 n hn

/-! ### Hydrogen the commonest, arsenic the rarest -/

/-- Arsenic. -/
def arsenic : List Nat := [@ARSENIC@]

theorem species_80 : species 80 = arsenic := by decide +kernel

/-- Every other element's upper bound is at most hydrogen's lower bound, and its lower
bound is at least arsenic's upper bound. -/
theorem bounds_ordered : (List.range 92).all (fun j =>
    (j == 3 || Nat.ble (printed j + ulp j) (printed 3 - ulp 3)) &&
    (j == 80 || Nat.ble (printed 80 + ulp 80) (printed j - ulp j))) = true := by
  decide +kernel

/-- **The commonest and the rarest.** From day 278 on, in every string but the empty one
and 22, cut into elements: none of the 92 has more atoms than hydrogen, and none of the
92 has fewer than arsenic. -/
theorem commonest_rarest (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      occ (species j) es ≤ occ [2,2] es ∧ occ arsenic es ≤ occ (species j) es := by
  obtain ⟨es, hc, H⟩ := periodic_table u hu h22 n hn
  refine ⟨es, hc, fun j hj => ?_⟩
  have Hj := H j hj
  have H3 := H 3 (by decide)
  have H80 := H 80 (by decide)
  rw [species_3] at H3
  rw [species_80] at H80
  have B := List.all_eq_true.mp bounds_ordered j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at B
  have pos : 0 < 10 ^ 15 := by decide
  constructor
  · rcases B.1 with h | h
    · subst h; rw [species_3]; exact Nat.le_refl _
    · have m := Nat.mul_le_mul_right es.length h
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans Hj.2 (Nat.le_trans m H3.1)) pos
  · rcases B.2 with h | h
    · subst h; rw [species_80]; exact Nat.le_refl _
    · have m := Nat.mul_le_mul_right es.length h
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans H80.2 (Nat.le_trans m Hj.1)) pos

/-- **Conway's sentence.** His page 7 says that of every million atoms about 91790 will
be of hydrogen and about 27 of arsenic. From day 278 on, in every string but the empty
one and 22, cut into elements: hydrogen is at least @H1@ and at most @H2@ in a million
of all the cutting's atoms, and arsenic at least @A1@ and at most @A2@ in a million. These
are rates for the whole cutting, not counts for each stretch of a million atoms. -/
theorem hydrogen_and_arsenic (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧
      @H1@ * es.length ≤ 1000000 * occ [2,2] es ∧ 1000000 * occ [2,2] es ≤ @H2@ * es.length ∧
      @A1@ * es.length ≤ 1000000 * occ arsenic es ∧ 1000000 * occ arsenic es ≤ @A2@ * es.length := by
  obtain ⟨es, hc, H⟩ := periodic_table u hu h22 n hn
  have H3 := H 3 (by decide)
  have H80 := H 80 (by decide)
  rw [species_3] at H3
  rw [species_80] at H80
  have e1 : printed 3 - ulp 3 = @E1@ := by decide +kernel
  have e2 : printed 3 + ulp 3 = @E2@ := by decide +kernel
  have e3 : printed 80 - ulp 80 = @E3@ := by decide +kernel
  have e4 : printed 80 + ulp 80 = @E4@ := by decide +kernel
  have e5 : (10 : Nat) ^ 15 = 1000000000000000 := by decide
  rw [e1, e2, e5] at H3
  rw [e3, e4, e5] at H80
  refine ⟨es, hc, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The table rounded afresh -/

/-- The shares rounded to the places that the paper prints, times 10⁹, in the order of
`elems`. `tools/eureka.py` works them out from the decay table. Here they are only
numbers; `rounded_table` is what says that they are right. -/
def roundedL : List Nat := [
@ROUNDED@
]

def rounded (j : Nat) : Nat := roundedL.getD j 0

/-- The check for the species from `a` on, `k` of them, on day 280, in halves of 10¹⁵:
the bounds are the rounded number less half a unit of its last place, and the rounded
number and half a unit. -/
noncomputable def halfB (a k : Nat) : Bool :=
  (List.range' a k).all (fun j =>
    invSB j (2 * rounded j - ulp j) (2 * rounded j + ulp j) (2 * 10 ^ 15)
      (spareH (2 * 10 ^ 15) (2 * rounded 3 + ulp 3) j) 280)

theorem of_half {a k j : Nat} (h : halfB a k = true) (h1 : a ≤ j) (h2 : j < a + k) :
    InvS j (2 * rounded j - ulp j) (2 * rounded j + ulp j) (2 * 10 ^ 15)
      (spareH (2 * 10 ^ 15) (2 * rounded 3 + ulp 3) j) 280 :=
  invS_of_check (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩))

@HALVES@

/-- On day 280 the invariant holds for each of the 92, with half a unit. -/
theorem rounded_inv {j : Nat} (hj : j < 92) :
    InvS j (2 * rounded j - ulp j) (2 * rounded j + ulp j) (2 * 10 ^ 15)
      (spareH (2 * 10 ^ 15) (2 * rounded 3 + ulp 3) j) 280 := by
@CASES2@

/-- **The table, rounded afresh.** Take any finite string of natural numbers but the
empty one and 22, and any day `n` from 304 on. On that day the string has a cutting into
elements in which each of the 92 common elements has a share of the atoms that is within
half a unit of the last printed place of `rounded j` atoms in 10¹⁵, both ends included.
So on each of those days `rounded j` is a nearest number of that place to the day's
share. The bounds include both ends, so a share exactly between two neighbours is not
ruled out here. It is one cutting for all 92. -/
theorem rounded_table (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 304 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length :=
  shares_of_table 280 (2 * 10 ^ 15) (fun j => 2 * rounded j - ulp j)
    (fun j => 2 * rounded j + ulp j) (fun _ hj => rounded_inv hj) u hu h22 n hn

/-- The eleven species whose printed abundance is one unit of its last place above the
rounded one: @HIGHNAMES@. -/
theorem printed_high : (List.range 92).filter (fun j => Nat.beq (rounded j + ulp j) (printed j))
    = [@HIGH@] := by decide +kernel

/-- The four whose printed abundance is one unit below the rounded one:
@LOWNAMES@. -/
theorem printed_low : (List.range 92).filter (fun j => Nat.beq (rounded j) (printed j + ulp j))
    = [@LOW@] := by decide +kernel

/-- For the other 77 the printed abundance is the rounded one. -/
theorem printed_right :
    ((List.range 92).filter (fun j => Nat.beq (rounded j) (printed j))).length = 77 := by
  decide +kernel

end LookAndSay
"""

if len(sys.argv) == 3 and sys.argv[1] == '--lean':
    open(os.path.join(sys.argv[2], 'PeriodicTable.lean'), 'w', encoding='utf-8').write(lean_table())
    raise SystemExit(0)
check(read('PeriodicTable.lean') == lean_table(), 'PeriodicTable.lean is what this script writes')
print('4. LookAndSay/PeriodicTable.lean is what this script writes: the 92 printed numbers, times 10^9,')
print('   in the order of `elems`, the units of their last places, and the 92 shares rounded afresh.')

# ---------------------------------------------------------------- 5. the days
# The check that the Lean theorems rest on, written again, in halves: among the descendants
# of every species but hydrogen, each species j has at least lo/S of the atoms, counting two
# atoms more than there are, and at most up/S of them, with hydrogen's room to spare. The
# bounds are the table's numbers, more or less so many half units of the last place.
ROWS = [[k for k in row] for row in DECAY]
def first_day(table, halves, days=600):
    c = [[1 if i == j else 0 for j in range(94)] for i in range(94)]
    for t in range(days):
        good = True
        for i in range(94):
            if i == H:
                continue
            T = sum(c[i])
            for j in range(92):
                lo, up = 2 * table[j] - halves * U[j], 2 * table[j] + halves * U[j]
                D = 2 * (2 * S - (2 * table[H] + halves * U[H])) if j == H else 0
                if not (lo * (T + 2) <= 2 * S * c[i][j] and 2 * S * c[i][j] + D <= up * T):
                    good = False
                    break
            if not good:
                break
        if good:
            return t
        c = [[sum(c[k][j] for k in ROWS[i]) for j in range(94)] for i in range(94)]
    return None
check(first_day(P, 2) == DAY, 'day %d is the first on which the check succeeds for the printed table' % DAY)
check(first_day(P, 1) is None, 'with half a unit it never succeeds for the printed table in 600 days')
check(first_day(R, 1) == DAY2, 'day %d is the first on which it succeeds for the rounded table with half a unit' % DAY2)
margin, nearest = min((Fraction(1, 2) - abs(share[j] * 10 ** 9 / U[j] - Fraction(R[j], U[j])), NAME[j]) for j in range(92))
check(Fraction(11, 1000) < margin < Fraction(12, 1000) and nearest == '52 Te',
      'no share is nearer than 0.011 of a unit to the middle between two, and the nearest is tellurium')
print('5. Day %d is the first on which the check behind `periodic_table` succeeds; the theorem is' % DAY)
print('   for 24 days later. With half a unit in place of one unit it does not succeed in 600 days.')
print('   For the table rounded afresh, with half a unit, day %d is the first, and `rounded_table`' % DAY2)
print('   is for 24 days later. Of the shares of day 480 from uranium, none is nearer than %.3f of a unit' % float(margin))
print('   to the middle between two neighbours of its last place; the nearest is tellurium\'s. That is')
print('   no bound for every string and day; reviewers have proved such bounds in Lean.')

# ---------------------------------------------------------------- 6. the day before
# Plain bounds, with nothing to spare: is species i alone, t days on, inside the table?
Y, PD, RH = ELEMS.index('1112133'), ELEMS.index('111312211312113211'), ELEMS.index('311311222113111221131221')
check((Y, PD, RH) == (22, 68, 79), 'yttrium, palladium and rhodium are species 22, 68 and 79')
c = [[1 if i == j else 0 for j in range(94)] for i in range(94)]
last_out = [-1] * 94
for t in range(601):
    for i in range(94):
        if i == H:
            continue
        T = sum(c[i])
        out = [j for j in range(92) if not ((P[j] - U[j]) * T <= S * c[i][j] <= (P[j] + U[j]) * T)]
        if out:
            last_out[i] = t
        if t == 253 and i == Y:
            check(out == [PD, RH], 'on day 253 yttrium is outside by palladium and rhodium only')
            check(S * c[i][PD] < (P[PD] - U[PD]) * T, 'yttrium has too little palladium on day 253')
            check(S * c[i][RH] > (P[RH] + U[RH]) * T, 'yttrium has too much rhodium on day 253')
            atoms = T
    c = [[sum(c[k][j] for k in ROWS[i]) for j in range(94)] for i in range(94)]
late = [last_out[i] for i in range(94) if i != H]
check(max(late) == 253 and last_out[Y] == 253 and late.count(253) == 1, 'yttrium is the last, on day 253')
check(min(late) == 228 and last_out[ELEMS.index('3')] == 252, 'the earliest is day 228, and the string 3 day 252')
print('6. On day 253 yttrium, 1112133, has too little palladium and too much rhodium for the table,')
print('   each by a little over one unit; it is %d atoms then.' % atoms)
print('   From day 254 to day 600 each species but hydrogen, alone, is inside the table. The string 3')
print('   is outside it last on day 252.')

# ---------------------------------------------------------------- 7. a reviewer's two seeds
# A reviewer proved in Lean, in the folder EarliestDays, that the first days on which the
# two tables hold for every string are 259 and 285, and gave a seed that fails on the day
# before each. Here the two seeds are followed with none of the reviewer's code: the rule
# itself until the string is elements laid end to end, and the decay table from there.
def look(s):
    out, i = [], 0
    while i < len(s):
        k = i
        while k < len(s) and s[k] == s[i]:
            k += 1
        out += [k - i, s[i]]
        i = k
    return out

def parses(s, at=0):
    """Every way of writing s[at:] as common elements laid end to end, as lists of species."""
    if at == len(s):
        yield []
        return
    for k in range(92):
        e = [int(c) for c in ELEMS[k]]
        if s[at:at + len(e)] == e:
            for rest in parses(s, at + len(e)):
                yield [k] + rest

def settle(seed):
    """The first day on which the seed is elements that then evolve side by side for 15 days."""
    s = [int(c) for c in seed]
    for a in range(25):
        for ks in parses(s):
            whole, parts = s, [[int(c) for c in ELEMS[k]] for k in ks]
            for _ in range(15):
                whole, parts = look(whole), [look(q) for q in parts]
                if whole != [x for q in parts for x in q]:
                    break
            else:
                return a, ks
        s = look(s)
    return None

def outside(ks, days, table, halves):
    """Which bounds the atoms of the list ks break after that many days: (species, side) pairs."""
    v = [0] * 94
    for k in ks:
        v[k] += 1
    for _ in range(days):
        w = [0] * 94
        for i in range(94):
            for k in DECAY[i]:
                w[k] += v[i]
        v = w
    T = sum(v)
    out = []
    for j in range(92):
        if 2 * S * v[j] <= (2 * table[j] - halves * U[j]) * T:
            out.append((j, 'low'))
        if 2 * S * v[j] >= (2 * table[j] + halves * U[j]) * T:
            out.append((j, 'high'))
    return out, Fraction(2 * S * v[RH], T), Fraction(2 * S * v[RB], T)

RB = ELEMS.index(BY_NUMBER[36])        # rubidium is element 37
check(NAME[RH] == '45 Rh' and NAME[RB] == '37 Rb' and (RH, RB) == (79, 42), 'rhodium and rubidium are species 79 and 42')
aP, ksP = settle('2212212212233312')
aR, ksR = settle('11211322112')
outP, rh, _ = outside(ksP, 258 - aP, P, 2)
outR, _, rb = outside(ksR, 284 - aR, R, 1)
check(outP == [(RH, 'high')], 'on day 258 the first seed has too much rhodium for the printed table, and nothing else amiss')
check(outR == [(RB, 'high')], 'on day 284 the second has too much rubidium for the rounded table, and nothing else amiss')
check(outside(ksP, 259 - aP, P, 2)[0] == [] and outside(ksR, 285 - aR, R, 1)[0] == [], 'a day later each is strictly inside every bound')
over_rh = float((rh - 2 * P[RH]) / (2 * U[RH]))
over_rb = float((rb - 2 * R[RB]) / (2 * U[RB]))
check(1.0029 < over_rh < 1.0030 and 0.5008 < over_rb < 0.5009, 'by 1.003 units and by 0.5008 of a unit')
print('7. A reviewer\'s two seeds, followed with the rule and the decay table. 2212212212233312 is %d elements' % len(ksP))
print('   on day %d; on day 258 its rhodium is %.6f units above the printed number, and on day 259 it is' % (aP, over_rh))
print('   inside every printed bound. 11211322112 is %d elements on day %d; on day 284 its rubidium is' % (len(ksR), aR))
print('   %.6f of a unit above the rounded number, and on day 285 it is inside every rounded bound.' % over_rb)
print('All checks passed.')
