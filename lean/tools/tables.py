#!/usr/bin/env python3
"""tables.py: build the two tables that the Lean files check.

Usage, from the folder that holds lakefile.toml:

    python3 tools/tables.py

It reads the 92 elements out of LookAndSay/Defs.lean, runs a search, and writes
LookAndSay/Tables.lean and the files CheckA.lean ... CheckD.lean, CheckS.lean,
CheckG.lean and CheckAll.lean. It needs Python 3 and nothing else.

Nothing here is proved and nothing here is trusted. The tables are a guess at
what the proof needs; Lean's kernel then checks every entry, and a wrong or
missing entry can only make that check fail. The search is the one that Coq runs
inside Every.v of the Coq proof, written again from the rules.
"""
import json, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LookAndSay') + os.sep
OUT = (sys.argv[1].rstrip('/') + '/') if len(sys.argv) > 1 else ROOT

def read_elems():
    src = open(ROOT + 'Defs.lean', encoding='utf-8').read()
    i = src.index('def elems : List (List Nat) := [')
    j = src.index('\n]', i)
    rows = re.findall(r'\[([0-9,]+)\]', src[i:j])
    return [[int(x) for x in r.split(',')] for r in rows]

ELEMS = read_elems()
assert len(ELEMS) == 92 and sum(map(len, ELEMS)) == 1223

PU4 = [3,1,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,4]
NP4 = [1,3,1,1,2,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,4]
ELEMS4 = set(tuple(e) for e in ELEMS) | {tuple(PU4), tuple(NP4)}

def look(s):
    out = []; i = 0
    while i < len(s):
        j = i
        while j < len(s) and s[j] == s[i]: j += 1
        out += [j - i, s[i]]; i = j
    return out

def nohd(x, t, fin): return fin if not t else t[0] != x
def isA(q, fin): return len(q) >= 2 and q[0] == 1 and q[1] != 1 and nohd(q[1], q[2:], fin)
def isB(q, fin): return len(q) >= 3 and q[0] == 1 and q[1] == 1 and q[2] == 1 and nohd(1, q[3:], fin)
def isShort(t, fin):
    if not t: return fin
    x, u = t[0], t[1:]
    return nohd(x, u, fin) or (len(u) >= 1 and u[0] == x and nohd(x, u[1:], fin))
def isC(q, fin): return len(q) >= 1 and q[0] == 3 and nohd(3, q[1:], fin) and isShort(q[1:], fin)
def isCyc(q, fin): return isA(q, fin) or isB(q, fin) or isC(q, fin)
def cutB(d, q, fin):
    if not q: return fin
    if d == 2: return isCyc(q, fin)
    if len(q) >= 2:
        return q[0] == 2 and q[1] == 2 and (fin if len(q) == 2 else isCyc(q[2:], fin))
    return False

def atoms(s):
    if not s: return []
    out = []; cur = [s[0]]
    for i in range(1, len(s)):
        if cutB(cur[-1], s[i:], True): out.append(cur); cur = [s[i]]
        else: cur.append(s[i])
    out.append(cur)
    return out

def strip_all(b):
    if not b: return [], []
    out = []; cur = [b[0]]
    for i in range(1, len(b)):
        if cutB(cur[-1], b[i:], False): out.append(cur); cur = [b[i]]
        else: cur.append(b[i])
    return out, cur

def feeds1(st, xs):
    c, d = st; out = []
    for x in xs:
        if c == 0: c, d = 1, x
        elif x == d: c += 1
        else: out += [c, d]; c, d = 1, x
    return (c, d), out
def flush1(st): return [] if st[0] == 0 else [st[0], st[1]]
def feedL(sts, xs):
    new = []
    for st in sts:
        st2, xs = feeds1(st, xs); new.append(st2)
    return new, xs
def flushA(sts, inp):
    for st in sts:
        st2, out = feeds1(st, inp); inp = out + flush1(st2)
    return inp

def okc(p, c): return c == 1 or c == 2 or (c == 3 and p == 1)
def nxt(p, c): return 1 - p if c % 2 == 1 else p
CDS = [(c, d) for c in (1, 2, 3) for d in (1, 2, 3)]
LEVELS = 7
FUEL = 30
stats = {'steps': 0, 'nodes': 0, 'maxdepth': 0, 'maxleft': 0, 'maxadd': 0}

def cwalk(fuel, p, dp, lv, buf, depth=1):
    states = []; goods = []
    stats['nodes'] += 1
    goods += atoms(buf + flushA(lv, []))
    for c in (1, 2, 3):
        if okc(p, c): goods += atoms(buf + flushA(lv, [c, 4]))
    for (c, d) in CDS:
        if okc(p, c) and d != dp:
            stats['steps'] += 1
            stats['maxdepth'] = max(stats['maxdepth'], depth)
            lv2, out = feedL(lv, [c, d])
            stats['maxadd'] = max(stats['maxadd'], len(out))
            b = buf + out
            ps, left = strip_all(b)
            if not ps:
                if fuel == 0: raise SystemExit('out of fuel')
                s2, g2 = cwalk(fuel - 1, nxt(p, c), d, lv2, b, depth + 1)
                states += s2; goods += g2
            else:
                stats['maxleft'] = max(stats['maxleft'], len(left))
                states.append((tuple([(nxt(p, c), d)] + lv2), tuple(left)))
                goods += ps
    return states, goods

def drive():
    def start(p): return (tuple([(p, 0)] + [(0, 0)] * LEVELS), ())
    T = {}; order = []
    for p in (1, 0):
        T[start(p)] = True; order.append(start(p))
    G = {}
    todo = [start(1), start(0)]
    while todo:
        e = todo.pop(0)
        (p, dp), lv = e[0][0], list(e[0][1:])
        sts, goods = cwalk(FUEL, p, dp, lv, list(e[1]))
        for g in goods: G.setdefault(tuple(g), True)
        for s in sts:
            if s not in T:
                T[s] = True; order.append(s); todo.insert(0, s)
    return order, list(G.keys())

def settle_depth(a, limit=40):
    """least n with every atom of day n an element (the 92 and the two that end in 4)"""
    s = list(a)
    for n in range(limit + 1):
        if all(tuple(p) in ELEMS4 for p in atoms(s)): return n
        s = look(s)
    return None


CAP = 60        # search nodes per part of the state table
GCAP = 60       # good strings per part
NFILES = 4      # files the ordinary parts are shared out over
BIG = 150       # a state this heavy is checked one first step at a time

def encl(l):
    acc = 1
    for x in l:
        assert 0 <= x < 8
        acc = acc * 8 + x
    return acc
def decl(n):
    out = []
    while n > 1:
        out.append(n % 8); n //= 8
    return out[::-1]
order, goods = drive()
t = {'states': [[list(map(list, s[0])), list(s[1])] for s in order], 'goods': [list(g) for g in goods]}
# how much searching each state takes
nodes = []
for sts, left in t['states']:
    stats['nodes'] = 0
    (p, dp), lv = sts[0], [tuple(x) for x in sts[1:]]
    cwalk(FUEL, p, dp, lv, list(left))
    nodes.append(stats['nodes'])
deps = [settle_depth(g) for g in goods]
assert max(deps) <= 15

tcodes = []
for sts, left in t['states']:
    flat = [x for pr in sts for x in pr]
    assert len(sts) == 8
    c = encl(flat + left); tcodes.append(c)
    d = decl(c); assert d[:16] == flat and d[16:] == left
gcodes = []
for g in t['goods']:
    c = encl(g); gcodes.append(c); assert decl(c) == g
assert len(set(tcodes)) == len(tcodes) and len(set(gcodes)) == len(gcodes)

# parts of the state table, by how much searching each state takes
tparts = []; weights = []; big = {}
cur = []; w = 0
def close():
    global cur, w
    if cur: tparts.append(cur); weights.append(w); cur = []; w = 0
for i, (c, n) in enumerate(zip(tcodes, nodes)):
    if n > BIG:
        close(); big[len(tparts)] = i; tparts.append([c]); weights.append(n); continue
    if cur and w + n > CAP: close()
    cur.append(c); w += n
close()
gparts = [gcodes[i:i+GCAP] for i in range(0, len(gcodes), GCAP)]

out = ['''/-
Tables.lean: the two tables of the search, as numbers.

This file is written by a program (tools/search.py and tools/emit.py). Nothing in
it is proved and nothing is assumed of it: the Check files decode each number and
have Lean's kernel check what it stands for.

`tcParts`: the states of the search, %d of them. `gcParts`: the strings to be
shown good, %d of them. Both are cut into parts, so that the kernel can check
each part on its own.
-/

namespace LookAndSay
''' % (len(tcodes), len(gcodes))]
def emit(name, parts):
    for i, p in enumerate(parts):
        out.append('def %s%d : List Nat := [\n  %s]\n' % (name, i, ',\n  '.join(map(str, p))))
    out.append('def %sParts : List (List Nat) := [\n  %s]\n' % (name, ',\n  '.join(
        ', '.join('%s%d' % (name, i) for i in range(j, min(j + 12, len(parts)))) for j in range(0, len(parts), 12))))
emit('tc', tparts); emit('gc', gparts)
out.append('end LookAndSay\n')
open(OUT + 'Tables.lean', 'w').write('\n'.join(out))

# the ordinary parts, shared out over the check files, heaviest first
files = [[] for _ in range(NFILES)]; load = [0] * NFILES
for i in sorted((i for i in range(len(tparts)) if i not in big), key=lambda i: -weights[i]):
    k = load.index(min(load)); files[k].append(i); load[k] += weights[i]
names = 'ABCDEFGH'
for k in range(NFILES):
    body = ['''/-
Check%s.lean: Lean's kernel runs the search from each state in these parts of the
table. Written by tools/emit.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay
''' % names[k]]
    for i in sorted(files[k]):
        body.append('theorem tk%d : allK tc%d stateOK = true := by decide +kernel' % (i, i))
    body.append('\nend LookAndSay\n')
    open(OUT + 'Check%s.lean' % names[k], 'w').write('\n'.join(body))

# the heavy states: the two empty machines. Each first step is checked on its own.
def lit_pairs(ps): return '[' + ', '.join('(%d, %d)' % (a, b) for a, b in ps) + ']'
def lit_list(xs): return '[' + ', '.join(map(str, xs)) + ']'
CDS = [(c, d) for c in (1, 2, 3) for d in (1, 2, 3)]
body = ['''/-
CheckS.lean: the search from the two empty machines, which is far longer than from
any other state. Lean's kernel checks it one first step at a time, to keep each
check small. Written by tools/emit.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay
''']
for part, i in sorted(big.items()):
    sts, left = t['states'][i]
    (p, dp), lv = sts[0], sts[1:]
    code = tcodes[i]
    LV = lit_pairs(lv); BUF = lit_list(left) if left else '[]'
    walk = 'stepK T7 G7 (walk7 T7 G7 %d) %d %d %s %s' % (FUEL - 1, p, dp, LV, BUF)
    b = 'bs%d' % part
    body.append('theorem %s_dec : decs %d = (%s, %s) := by decide +kernel' % (b, code, lit_pairs(sts), BUF))
    body.append('theorem %s_ends : endsK G7 %d %s %s = true := by decide +kernel' % (b, p, LV, BUF))
    for j, (c, d) in enumerate(CDS):
        body.append('theorem %s_s%d : %s (%d, %d) = true := by decide +kernel' % (b, j, walk, c, d))
    body.append('''
theorem tk%d : allK tc%d stateOK = true := by
  have h : stateOK %d = true := by
    show stOK T7 G7 FUEL (decs %d) = true
    rw [%s_dec]
    show cond (endsK G7 %d %s %s) (allK cds (%s)) false = true
    rw [%s_ends, Bool.cond_true]
    exact allK_cds (%s)
      %s
  show cond (stateOK %d) true false = true
  rw [h]; rfl
''' % (part, part, code, code, b, p, LV, BUF, walk, b, walk,
       ' '.join('%s_s%d' % (b, j) for j in range(9)), code))
body.append('end LookAndSay\n')
open(OUT + 'CheckS.lean', 'w').write('\n'.join(body))

body = ['''/-
CheckG.lean: Lean's kernel checks that each good string settles into elements within
fifteen days. Written by tools/emit.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay
''']
for i in range(len(gparts)):
    body.append('theorem gk%d : allK gc%d goodOK = true := by decide +kernel' % (i, i))
body.append('\nend LookAndSay\n')
open(OUT + 'CheckG.lean', 'w').write('\n'.join(body))

def chain(prefix, n):
    lines = []; line = ''
    for i in range(n):
        line += 'all_cons %s%d (' % (prefix, i)
        if len(line) > 80: lines.append(line); line = ''
    lines.append(line + 'all_nil' + ')' * n)
    return '\n    '.join(lines)
imports = '\n'.join('import LookAndSay.Check%s' % names[k] for k in range(NFILES))
open(OUT + 'CheckAll.lean', 'w').write('''/-
CheckAll.lean: the parts, put together. Written by tools/emit.py.
-/
%s
import LookAndSay.CheckS
import LookAndSay.CheckG

namespace LookAndSay

theorem table_parts : ∀ part ∈ tcParts, allK part stateOK = true :=
  %s

theorem good_parts : ∀ part ∈ gcParts, allK part goodOK = true :=
  %s

end LookAndSay
''' % (imports, chain('tk', len(tparts)), chain('gk', len(gparts))))
print('states', len(tcodes), 'in', len(tparts), 'parts; heaviest ordinary part',
      max(w for i, w in enumerate(weights) if i not in big), 'nodes; per file', load, '; big', big)
print('goods', len(gcodes), 'in', len(gparts), 'parts')
