#!/usr/bin/env python3
"""chemical.py: checks from outside on the files about which elements a string holds
(Species.lean, ChemWalk.lean, ChemCheck.lean, Chemical.lean).

Usage, from the folder that holds lakefile.toml:

    python3 tools/chemical.py [L]

It needs Python 3 and nothing else, and shares no code with the Lean. It reads the
species, the decay table and the 666 day-nine strings out of the Lean files and checks:

1. how many days each single species needs before it holds all 92 at once;
2. the same for each of the 666 strings alone, which is why one piece is not enough;
3. the search of ChemWalk.lean, written again: from both empty machines every seed the
   grammar allows ends with all 92 within 27 days of day 24, each branch that stops
   early hands over to a state that is in the first search's table, and 26 days would
   not do;
4. real strings, followed digit by digit: 22333222112 has no arsenic on day 50, not
   even as a run of digits, and has all 92 on day 51; 221 lacks one element on day 49;
5. every seed of 1 to L digits from 1 to 4 (L is 8 unless given; 11 takes a quarter of
   an hour): the latest first day on which a seed holds all 92 and, for L up to 11,
   which seeds need 50 days or 51. The seed 22 never holds them and is counted apart.

Parts 1, 2 and 5 cut strings into elements with a test of their own: a table of the
first digits each species can ever show. Part 3 uses the split test of the proof.
"""
import ast, os, re, sys
from collections import Counter
from functools import reduce
from itertools import groupby, product

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LookAndSay')
L = int(sys.argv[1]) if len(sys.argv) > 1 else 8

def src(name):
    return open(os.path.join(ROOT, name + '.lean'), encoding='utf8').read()

def listdef(name, text):
    m = re.search(r'^def ' + re.escape(name) + r' : [^\n]*:= (\[.*?\n\])', text, re.M | re.S)
    assert m, name
    return ast.literal_eval(m[1])

def need(cond, what):
    if not cond:
        raise SystemExit('FAILED: ' + what)

# ------------------------------------------------------------ the species and the table
defs = src('Defs')
elems = [tuple(e) for e in listdef('elems', defs)]
def family(name):
    line = re.search(r'^def ' + name + r' \(m : Nat\) : List Nat :=\n\s*(\[.*\])', defs, re.M)[1]
    return tuple(ast.literal_eval(line.replace('m]', '4]')))
species = elems + [family('Pu'), family('Np')]
rows = listdef('decay', src('Lengths'))
need(len(species) == 94 == len(rows) == len(set(species)), 'ninety-four species')
H, AS, SE = species.index((2, 2)), 80, 72
need(H == 3, 'hydrogen is species 3')
need(''.join(map(str, species[AS])) == '11131221131211322113322112', 'arsenic is species 80')

def look(s):
    out = []
    for d, g in groupby(s):
        out += [sum(1 for _ in g), d]
    return tuple(out)

def after(s, n):
    for _ in range(n):
        s = look(s)
    return s

for i, r in enumerate(rows):
    need(look(species[i]) == sum((species[j] for j in r), ()), 'row %d of the decay table' % i)

heads = []                      # every first digit that a species will ever show
for i in range(94):
    seen, j = set(), i
    while j not in seen:
        seen.add(j); j = rows[j][0]
    heads.append({species[k][0] for k in seen})
for r in rows:
    need(all(species[a][-1] not in heads[b] for a, b in zip(r, r[1:])), 'a row whose pieces touch')

COMMON = (1 << 92) - 1
reach = [[1 << i for i in range(94)]]       # reach[t][i]: bits of the species held t days after species i
for _ in range(120):
    prev = reach[-1]
    reach.append([reduce(lambda a, j: a | prev[j], rows[i], 0) for i in range(94)])

def first_full(mask):
    for t in range(121):
        m = 0
        for i in range(94):
            if mask >> i & 1:
                m |= reach[t][i]
        if m & COMMON == COMMON:
            return t
    return None

need(all(any(j in rows[i] for i in range(92)) for j in range(92)),
     'each of the 92 stands in the row of one of the 92')
T = [first_full(1 << i) for i in range(94)]
need(T[H] is None and min(t for t in T if t is not None) == 35 and max(t for t in T if t is not None) == 44,
     'single species need 35 to 44 days')
slowest = sorted(''.join(map(str, species[i])) for i in range(94) if T[i] == 44)
need(slowest == ['3', '31132', '32112'], 'the slowest species')
need([i for i in range(94) if AS in rows[i]] == [SE], 'arsenic comes only from selenium')
print('1. Alone, a species holds all 92 at once after 35 to 44 days (hydrogen never). '
      'The slowest: uranium, chromium and cobalt.')

# ------------------------------------------------------------ cutting a string into species
trie = {}
for i, sp in enumerate(species):
    node = trie
    for d in sp:
        node = node.setdefault(d, {})
    node[None] = i

def split(s):
    """the species of s, in order, with every cut permanent; None if it is no compound"""
    n = len(s)
    ends = {n: None}
    for a in range(n - 1, -1, -1):
        node = trie
        for b in range(a, n):
            node = node.get(s[b])
            if node is None:
                break
            i = node.get(None)
            if i is not None and b + 1 in ends and (a == 0 or s[a - 1] not in heads[i]):
                ends[a] = (i, b + 1); break
    if 0 not in ends:
        return None
    out, a = [], 0
    while a < n:
        i, a = ends[a]; out.append(i)
    return out

# ------------------------------------------------------------ 2. the 666 strings, each alone
blocks = re.findall(r'def gc\d+ : List Nat := (\[[^\]]+\])', src('Tables'))
codes = [n for b in blocks for n in ast.literal_eval(b)]
words = [tuple(int(c) for c in oct(n)[3:]) for n in codes]
need(len(words) == 666 == len(set(words)) and all(oct(n).startswith('0o1') for n in codes), '666 strings')
mask15 = {}
for w in words:
    sp = split(after(w, 15))
    need(sp is not None, 'a day-nine string that has not settled in 15 days')
    mask15[w] = reduce(lambda a, i: a | 1 << i, sp, 0)
alone = {w: 15 + first_full(mask15[w]) for w in words if w != (2, 2)}
need(min(alone.values()) == 33 and max(alone.values()) == 45, 'day-nine strings alone need 33 to 45 days')
need(sum(1 for v in alone.values() if v > 42) == 29, '29 strings that need more than 42 days alone')
print('2. Alone, a day-nine string holds all 92 after 33 to 45 days; 29 of the 665 that are not 22 need more '
      'than 42, so no count of single pieces gives day 51.')

# ------------------------------------------------------------ 3. the search, written again
def nohd(x, t, fin): return fin if not t else t[0] != x
def isA(q, fin): return len(q) >= 2 and q[0] == 1 and q[1] != 1 and nohd(q[1], q[2:], fin)
def isB(q, fin): return len(q) >= 3 and q[:3] == [1, 1, 1] and nohd(1, q[3:], fin)
def isShort(t, fin):
    if not t: return fin
    return nohd(t[0], t[1:], fin) or (len(t) >= 2 and t[1] == t[0] and nohd(t[0], t[2:], fin))
def isC(q, fin): return len(q) >= 1 and q[0] == 3 and nohd(3, q[1:], fin) and isShort(q[1:], fin)
def isCyc(q, fin): return isA(q, fin) or isB(q, fin) or isC(q, fin)
def cutB(d, q, fin):
    if not q: return fin
    if d == 2: return isCyc(q, fin)
    return len(q) >= 2 and q[0] == 2 and q[1] == 2 and (fin if len(q) == 2 else isCyc(q[2:], fin))
def cut_all(s, fin):
    """pieces cut off wherever the test is sure, and what is left (nothing left if fin)"""
    if not s: return [], []
    out, cur = [], [s[0]]
    for i in range(1, len(s)):
        if cutB(cur[-1], s[i:], fin): out.append(cur); cur = [s[i]]
        else: cur.append(s[i])
    return (out + [cur], []) if fin else (out, cur)
def feed1(st, xs):
    c, d = st; out = []
    for x in xs:
        if c == 0: c, d = 1, x
        elif x == d: c += 1
        else: out += [c, d]; c, d = 1, x
    return (c, d), out
def feedL(sts, xs):
    new = []
    for st in sts:
        st, xs = feed1(st, xs); new.append(st)
    return new, xs
def flushA(sts, inp):
    for st in sts:
        st, out = feed1(st, inp)
        inp = out + ([] if st[0] == 0 else [st[0], st[1]])
    return inp
def okc(p, c): return c in (1, 2) or (c == 3 and p == 1)
def nxt(p, c): return 1 - p if c % 2 == 1 else p
RUNS = [(c, d) for c in (1, 2, 3) for d in (1, 2, 3)]
states = {n for b in re.findall(r'def tc\d+ : List Nat := (\[[^\]]+\])', src('Tables'))
          for n in ast.literal_eval(b)}
need(len(states) == 1442, '1,442 states in the table of the first search')
def encs(sts, left):
    """a state as the table stores it: its digits in base 8 after a leading 1 (Search.lean)"""
    n = 1
    for x in [x for st in sts for x in st] + list(left):
        n = n * 8 + x
    return n

def search(K):
    """per empty machine: (runs deep, nodes, ends of seeds that lack an element K days after
    day 24, hand-overs to the first search)"""
    cov = {w: reduce(lambda a, i: a | reach[K][i], [i for i in range(94) if mask15[w] >> i & 1], 0) & COMMON
           for w in words}
    result = []
    for p0 in (1, 0):
        stat = {'nodes': 0, 'bad': 0, 'over': 0}
        def walk(fresh, m, p, dp, lv, buf):
            stat['nodes'] += 1
            deepest = 0
            ends = [cut_all(buf + flushA(lv, []), True)[0]]
            ends += [cut_all(buf + flushA(lv, [c, 4]), True)[0] for c in (1, 2, 3) if okc(p, c)]
            for ps in ends:
                ps = [tuple(a) for a in ps]
                need(all(a in cov for a in ps), 'a piece that is not one of the 666')
                mm = reduce(lambda a, w: a | cov[w], ps, m)
                if mm != COMMON and not (fresh and ps in ([], [(2, 2)])):
                    stat['bad'] += 1
            for c, d in RUNS:
                if okc(p, c) and d != dp:
                    lv2, out = feedL(lv, [c, d])
                    ps, left = cut_all(buf + out, False)
                    if not ps:
                        deepest = max(deepest, 1 + walk(fresh, m, nxt(p, c), d, lv2, left))
                    else:
                        ps = [tuple(a) for a in ps]
                        need(all(a in cov for a in ps), 'a piece that is not one of the 666')
                        mm = reduce(lambda a, w: a | cov[w], ps, m)
                        if mm != COMMON:
                            deepest = max(deepest, 1 + walk(False, mm, nxt(p, c), d, lv2, left))
                        else:           # all 92 are covered: the first search answers for the rest
                            need(encs([(nxt(p, c), d)] + lv2, left) in states,
                                 'a hand-over to a state that is not in the table')
                            stat['over'] += 1
            return deepest
        deep = walk(True, 0, p0, 0, [(0, 0)] * 7, [])
        result.append((deep, stat['nodes'], stat['bad'], stat['over']))
    return result

r27, r26 = search(27), search(26)
need(r27 == [(13, 585, 0, 2219), (9, 440, 0, 1655)], 'the search with 27 days: %r' % (r27,))
need((r26[0][2], r26[1][2]) == (6, 2), 'the search with 26 days should fail at 6 ends and 2: %r' % (r26,))
print('3. The search of ChemWalk.lean, written again: 585 and 440 nodes from the two empty machines, '
      '13 and 9 runs deep, and every seed ends with all 92; its 2,219 and 1,655 hand-overs are all to '
      'states in the table of the first search. With 26 days in place of 27 it fails '
      '(%d and %d ends), so this search cannot give day 50.' % (r26[0][2], r26[1][2]))

# ------------------------------------------------------------ 4. real strings
def follow(seed, days):
    s, out = tuple(seed), {}
    for n in range(max(days) + 1):
        if n in days:
            out[n] = s
        s = look(s)
    return out
slow = (2, 2, 3, 3, 3, 2, 2, 2, 1, 1, 2)
d = follow(slow, (9, 49, 50, 51))
arsenic = ''.join(map(str, species[AS]))
text = {n: ''.join(map(str, d[n])) for n in d}
need(len(d[49]) == 721002 and len(d[50]) == 940264 and len(d[51]) == 1225348, 'lengths on days 49, 50 and 51')
need(arsenic not in text[50], 'arsenic on day 50')
got = {n: split(d[n]) for n in (49, 50, 51)}
need([i for i in range(92) if i not in set(got[49])] == [SE], 'day 49 lacks selenium only')
need([i for i in range(92) if i not in set(got[50])] == [AS], 'day 50 lacks arsenic only')
need(all(i in set(got[51]) for i in range(92)), 'day 51 holds all 92')
need(len(got[50]) == 122562, 'elements on day 50')
need(text[9] == '11131' + '22' + '123222112211213322112', 'day 9 of the slow string')
e = follow((2, 2, 1), (48, 49, 50))
need([i for i in range(92) if i not in set(split(e[49]))] == [AS] and
     all(i in set(split(e[50])) for i in range(92)), '221 on days 49 and 50')
print('4. 22333222112 on day 50: 940,264 digits, 122,562 elements, every one of the 92 but arsenic; '
      'arsenic\'s 26 digits stand nowhere in it. On day 51 all 92 are there. 221 has all 92 from day 50.')

# ------------------------------------------------------------ 5. every short seed
info = {}
for w in words:
    s, hd = w, set()
    for _ in range(15):
        hd.add(s[0]); s = look(s)
    info[w] = (mask15[w], hd | heads[split(s)[0]])
wtrie = {}
for w in words:
    node = wtrie
    for dg in w:
        node = node.setdefault(dg, {})
    node[None] = w

def pieces(s):
    """one way to write a day-nine string as the 666 strings, every cut permanent"""
    n = len(s)
    back, order, k = {0: None}, [0], 0
    while k < len(order):
        a = order[k]; k += 1
        node = wtrie
        for b in range(a, n):
            node = node.get(s[b])
            if node is None:
                break
            w = node.get(None)
            if w is not None and (b + 1) not in back and (a == 0 or s[a - 1] not in info[w][1]):
                back[b + 1] = (a, w); order.append(b + 1)
    need(n in back, 'a day-nine string that is not made of the 666')
    out, b = [], n
    while b:
        a, w = back[b]; out.append(w); b = a
    return out

cache = {}
def first_day(u):
    s = look(look(u))
    s = after(tuple(x if x in (1, 2, 3) else 4 for x in s), 7)
    m = reduce(lambda a, w: a | info[w][0], pieces(s), 0)
    if m & ~(1 << H) == 0:
        return None
    if m not in cache:
        cache[m] = 24 + first_full(m)
    return cache[m]

dist, latest = Counter(), []
for n in range(1, L + 1):
    for u in product((1, 2, 3, 4), repeat=n):
        f = first_day(u)
        dist[f] += 1
        if f is not None and f >= 50:
            latest.append((f, ''.join(map(str, u))))
need(dist[None] == (1 if L >= 2 else 0), 'only 22 never holds them')
top = max(f for f in dist if f is not None)
need(top == {1: 44, 2: 45}.get(L, 51 if L >= 11 else 50), 'the latest first day for seeds of up to %d digits' % L)
LATE = [(50, '221'), (50, '22122'), (50, '2233322112'), (50, '2233322113'), (50, '2233322114'),
        (51, '22333222112'), (51, '22333222113'), (51, '22333222114')]
if L <= 11:
    need(sorted(latest) == [x for x in LATE if len(x[1]) <= L], 'the seeds that need 50 days or 51')
need(first_day(slow) == 51, 'the slow string by this count')
if top >= 50:
    at_top = [u for f, u in sorted(latest) if f == top]
else:
    at_top = [''.join(map(str, u)) for n in range(1, L + 1) for u in product((1, 2, 3, 4), repeat=n)
              if first_day(u) == top]
print('5. Seeds of 1 to %d digits from 1 to 4 (%d of them%s): the latest first day with all 92 is %d, for %s.'
      % (L, sum(dist.values()), '; 22 never holds them and is set apart' if L >= 2 else '', top, ', '.join(at_top)))
print('   Seeds by first day:', ', '.join('%d: %d' % kv for kv in sorted((k, v) for k, v in dist.items() if k)))
print('All checks passed.')
