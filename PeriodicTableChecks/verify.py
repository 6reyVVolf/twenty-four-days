#!/usr/bin/env python3
"""Exact checks for PR 5. Standard library only. See Proof.md for the argument.

python3 verify.py                       # standalone, using atoms.tsv
python3 verify.py --lean /path/to/lean  # also compare the PR source tables
python3 verify.py --both                # also check the alternative input graph

Each graph covers arbitrarily long strings. Edge potentials are constructed and
then checked on every transition. No floating-point test decides a bound.
"""
import argparse
import ast
import csv
import re
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import groupby, product
from pathlib import Path

S = 10**15
ROOT = Path(__file__).resolve().parent
with (ROOT / "atoms.tsv").open(encoding="utf8") as f:
    DATA = list(csv.DictReader(f, delimiter="\t"))
WORDS = [tuple(map(int, r["word"])) for r in DATA]
DECAY = [tuple(map(int, r["children"].split(","))) for r in DATA]
SYM = [r["symbol"] for r in DATA]
Z = [int(r["Z"]) for r in DATA]
PRINT = [r["printed_ppm"] for r in DATA[:92]]
ROUND = [r["nearest_ppm"] for r in DATA[:92]]
ULP = [10**(9-len(p.partition(".")[2])) for p in PRINT]
P = [int(F(p)*10**9) for p in PRINT]
R = [int(F(r)*10**9) for r in ROUND]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def source_check(lean):
    """Read declarations as data. Never execute repository code."""
    def read(name):
        return (lean / "LookAndSay" / (name + ".lean")).read_text(encoding="utf8")
    def literal(name, decl):
        s = read(name).split("def " + decl + " : List ", 1)[1]
        body = s.split(":= [", 1)[1].split("\n]", 1)[0]
        return ast.literal_eval("[" + re.sub(r"--[^\n]*", "", body) + "]")
    elems = literal("Defs", "elems")
    for name in ("Pu", "Np"):
        m = re.search(r"def " + name + r" \(m : Nat\) : List Nat :=\s*(\[.*?\])", read("Defs"))
        elems.append(ast.literal_eval(m[1].replace("m]", "4]")))
    require(elems == list(map(list, WORDS)), "species words")
    require(literal("Lengths", "decay") == list(map(list, DECAY)), "decay")
    for name, values in (("printedL", P), ("roundedL", R), ("ulpL", ULP)):
        require(literal("PeriodicTable", name) == values, name)
    src = (lean / "tools" / "eureka.py").read_text(encoding="utf8")
    table = src.split('TABLE = """', 1)[1].split('"""', 1)[0]
    rows = re.findall(r"(\d+) ([A-Z][a-z]?) ([0-9.]+)", table)
    require(len(rows)==92 and sorted(rows)==sorted((str(Z[i]), SYM[i], PRINT[i])
            for i in range(92)), "symbols or print precisions")
    by_number = src.split('BY_NUMBER = """', 1)[1].split('"""', 1)[0].split()
    require(by_number == [DATA[Z.index(n)]["word"] for n in range(1,93)], "numbering")
    print("Source match: 94 words and rows, 92 table entries, units, indices and symbols.")


def look(w):
    return tuple(z for x, g in groupby(w) for z in (sum(1 for _ in g), x))


def day(w, n):
    for _ in range(n):
        w = look(w)
    return w


def firsts(i):
    """Leftmost descendant follows the first child in each row until it cycles."""
    seen = set()
    while i not in seen:
        seen.add(i)
        i = DECAY[i][0]
    return {WORDS[j][0] for j in seen}


HEAD = [firsts(i) for i in range(94)]
INDEX = {w: i for i, w in enumerate(WORDS)}


def verify_data():
    require(len(DATA)==len(INDEX)==94 and len(set(SYM))==94, "duplicate or missing species")
    require([int(r["j"]) for r in DATA]==list(range(94)), "indices")
    require(sorted(Z[:92])==list(range(1,93)) and WORDS[Z.index(92)]==(3,), "atomic numbers")
    for i, row in enumerate(DECAY):
        require(look(WORDS[i]) == sum((WORDS[k] for k in row), ()), ("decay", i))
        require(all(WORDS[a][-1] not in HEAD[b] for a,b in zip(row, row[1:])), ("touch", i))
        if i < 92:
            require(all(k<92 for k in row), ("common closure", i))
            if Z[i] > 1:
                require(Z.index(Z[i]-1) in row, ("chain", i))
            require(len(PRINT[i].replace(".", ""))==11 and len(PRINT[i])==len(ROUND[i])
                    and P[i]==F(PRINT[i])*10**9 and R[i]==F(ROUND[i])*10**9
                    and P[i]>ULP[i]>0 and P[i]%ULP[i]==R[i]%ULP[i]==0, ("grid",i))
    require(DECAY[3]==(3,) and WORDS[3]==(2,2), "hydrogen")
    for i,row in enumerate(DECAY):
        if i != 3:
            require(2+row.count(3)<=2*(len(row)-row.count(3)), ("hydrogen reserve",i))
    require(all(sum(k>=92 for k in row)==1 for row in DECAY[92:]), "isotope count")


def cut(w):
    """A permanent cutting found backwards. Every join is checked for all future days."""
    n = len(w)
    ends = {n: None}
    for a in reversed(range(n)):
        for b in range(a+1, min(a+42,n)+1):
            if b not in ends:
                continue
            i = INDEX.get(w[a:b])
            if i is not None and (not a or w[a-1] not in HEAD[i]):
                ends[a] = (i, b)
                break
    out = []
    pos = 0
    while pos < n:
        i,pos = ends[pos]
        out.append(i)
    require(sum((WORDS[i] for i in out), ()) == w, "cut concatenation")
    return out


def powers():
    """Counts of all 94 descendants of each single atom at selected dates."""
    needed = {235, 248, 253, 254, 261, 267, 279, 280, 304, 309, 480, 540}
    a = [[int(i==j) for j in range(94)] for i in range(94)]
    out = {}
    for t in range(max(needed)+1):
        if t in needed:
            out[t] = a
        a = [[sum(col) for col in zip(*(a[k] for k in row))] for row in DECAY]
    return out


def audit(a):
    high = [j for j in range(92) if P[j]==R[j]+ULP[j]]
    low = [j for j in range(92) if R[j]==P[j]+ULP[j]]
    require(high == [2,7,17,40,45,46,56,58,68,86,90] and low == [36,70,78,79]
            and sum(p==r for p,r in zip(P,R))==77, "differences")
    for name, ix in (("high",high), ("low",low)):
        print("Printed",name, " ".join(SYM[j] for j in sorted(ix,key=lambda j:-Z[j])))
    print("Residual bounds (fraction of all atoms):", (S-sum(P)+sum(ULP)), "/ 10^15 and",
          (2*S-2*sum(R)+sum(ULP)), "/ (2*10^15)")
    for i, row in enumerate(a[480]):
        if i==3:
            continue
        t = sum(row)
        for j in range(92):
            require(2*abs(S*row[j]-R[j]*t)<ULP[j]*t, ("late rounding",i,j))
    for n in (480,540):
        row = a[n][0]
        t = sum(row)
        gap, j = min((F(1,2)-abs(F(S*row[j]-R[j]*t, ULP[j]*t)),j) for j in range(92))
        require(j==56 and gap>F(11,1000), "midpoint sample")
        print(f"U day {n}: minimum midpoint gap {float(gap):.12f} unit, {SYM[j]}.")
    row = a[304][22]
    gap = F(1,2)-F(S*row[56]-R[56]*sum(row), ULP[56]*sum(row))
    require(0 < gap < F(11,1000), "Y / Te exception")
    print(f"Y day 304: Te midpoint gap {float(gap):.12f} unit.")
    for n, values, den, num in [(254,P,1,1), (280,R,2,1), (280,R,2000,999)]:
        for i, row in enumerate(a[n]):
            if i==3:
                continue
            t = sum(row)
            for j in range(92):
                lo,hi = den*values[j]-num*ULP[j],den*values[j]+num*ULP[j]
                D = 2*(den*S-hi) if j==3 else 0
                require(lo*(t+2)<=den*S*row[j] and den*S*row[j]+D<=hi*t, (n,i,j))
        print(f"InvS day {n}, radius {num}/{den}: all 93 x 92 entries passed.")
    # Intersect the two narrower intervals used in LateMargins.lean.
    for i,row in enumerate(a[309]):
        if i==3:
            continue
        t = sum(row)
        for j in range(92):
            lo = max(100000*R[j]-48899*ULP[j],100000*P[j]-81990*ULP[j])
            hi = min(100000*R[j]+48899*ULP[j],100000*P[j]+81990*ULP[j])
            D = 2*(100000*S-hi) if j==3 else 0
            require(lo*(t+2)<=100000*S*row[j] and 100000*S*row[j]+D<=hi*t, ("late margins",i,j))
    print("InvS day 309, both narrower intervals: all 93 x 92 entries passed.")
    for s,n,early,j,den,table in [
            ("1112133",253,0,68,1,P), ("1112133",253,0,79,1,P),
            ("3",279,0,42,2,R), ("2212212212233312",258,10,79,1,P),
            ("11211322112",284,17,42,2,R)]:
        ks = cut(day(tuple(map(int,s)),early))
        row = a[n-early]
        c = sum(row[i][j] for i in ks)
        t = sum(sum(row[i]) for i in ks)
        err = F(S*c-table[j]*t,ULP[j]*t)
        require(abs(err)*den>1 and (err>0)==(j!=68), ("witness",s,n,j))
        print(f"{s}, day {n}: {SYM[j]} {c}/{t}, signed error {float(err):+.12f} units.")


# The splitter is a way to find short blocks. Proof of their independence does
# not depend on this heuristic. certify_joins below verifies every possible join.
def cyc(q, final):
    if not q:
        return False
    if q[0] == 1:
        if len(q)<2:
            return False
        if q[1]!=1:
            return final if len(q)==2 else q[2]!=q[1]
        return len(q)>=3 and q[2]==1 and (final if len(q)==3 else q[3]!=1)
    if q[0]!=3:
        return False
    if len(q)==1:
        return final
    if q[1]==3:
        return False
    if len(q)==2:
        return final
    if q[2]!=q[1]:
        return True
    return final if len(q)==3 else q[3]!=q[1]


def peel(w, final):
    pieces, start = [], 0
    for i in range(1,len(w)):
        if w[i-1]==2:
            take = cyc(w[i:],final)
        else:
            take = w[i:i+2]==(2,2) and ((final and i+2==len(w)) or cyc(w[i+2:],final))
        if take:
            pieces.append(w[start:i])
            start = i
    if final and w:
        pieces.append(w[start:])
        start = len(w)
    require(sum(pieces,())+w[start:]==w, "buffer split")
    return tuple(pieces),w[start:]


EMPTY = (((0,0),)*7, ())


@lru_cache(None)
def advance(state, data, finish):
    """Read day two into seven streaming copies of look. Return complete day-nine blocks."""
    memory, buf = state
    nxt = []
    for length, x in memory:
        output = []
        for y in data:
            if length and x!=y:
                output.extend((length,x))
                length = 0
            length += 1
            x = y
            require(length<=3, "unexpected long run")
        if finish and length:
            output.extend((length,x))
        nxt.append((length,x))
        data = output
    out, tail = peel(buf+tuple(data),finish)
    return (EMPTY if finish else (tuple(nxt),tail)),out


def feed(state, pairs):
    # Any value outside {1,2,3} is represented by 4 only after forming day-two runs.
    result = ()
    for c, x in pairs:
        require(1<=c<=3 and 1<=x<=4, "day-two pair")
        state,complete = advance(state,(c,x),x==4)
        result += complete
    return state,result


def run_steps(input_state):
    """Read one run of day one. parity 0 means the run starts at an odd position."""
    parity, prev, last_even, mode = input_state
    if parity==0 and mode==2:
        yield None, ()
    for length in range(1,4-parity):
        touches_even = parity+length>=2
        for x in (1,2,3,4):
            if x!=4 and (x==prev or (touches_even and x==last_even)):
                continue
            next_mode = 1 if mode==0 and (length,x)==(2,2) else 2
            yield ((parity+length)%2,x,x if touches_even else last_even,next_mode), ((length,x),)


def pair_steps(input_state):
    """Alternate construction. Read the next (count,value) of day one directly.
    Label 4 is the old exceptional value, 5 and 6 allow two different fresh ones.
    At a pair boundary the last pending day-one run has length one or two.
    """
    length, prev, exclude = input_state
    if length and not exclude:
        yield None, ((length,prev),)
    seen = set()
    for c,x in product(range(1,7),repeat=2):
        if x==prev:
            continue
        # Complete previously pending and new runs, withholding the last one.
        part = (prev,)*length + (c,x)
        blocks = tuple((sum(1 for _ in g), min(y,4)) for y,g in groupby(part))
        m,b = blocks[-1]
        require(m<=2, "pending length")
        edge = ((m,b,length==0 and c==x==2),blocks[:-1])
        if edge not in seen:
            seen.add(edge)
            yield edge


def graph(pairs=False):
    step = pair_steps if pairs else run_steps
    states = [((0,0,False) if pairs else (0,0,0,0), EMPTY)]
    index = {states[0]:0}
    words, labels, edges = {}, {}, []
    # Breadth first closure. The list grows until every legal successor has a row.
    for q,st in states:
        out = []
        for q2,data in step(q):
            st2,seq = feed(st,data)
            if q2 is None:
                b = -1  # dedicated terminal vertex
                seq += advance(st2,(),True)[1]
            else:
                key = (q2,st2)
                if key not in index:
                    index[key] = len(states)
                    states.append(key)
                b = index[key]
            lab = tuple(words.setdefault(w,len(words)) for w in seq)
            out.append((b, labels.setdefault(lab,len(labels))))
        edges.append(out)
    require(len(edges)==len(index)==len(states), "closure")
    print(f"{'Pair' if pairs else 'Run'} graph: {len(edges)} nonterminal vertices, "
          f"{sum(map(len,edges))} edges, {len(words)} day-nine blocks.",flush=True)
    return edges,list(words),list(labels)


def certify_joins(edges, words, labels):
    """For each vertex, collect all last symbols of earlier nonempty output.
    Verify every possible adjacent pair through day 24 and for ever after.
    """
    histories, avoid = [], []
    for w in words:
        x, heads = w, set()
        for _ in range(15):
            heads.add(x[0])
            x = look(x)
        ks = cut(x)
        heads.update(HEAD[ks[0]])
        avoid.append(heads)
        histories.append(Counter(ks))
        require(x[-1]==w[-1] and sum(a==4 for a in w)==int(w[-1]==4), "last symbol")
    first,last = [],[]
    for lab in labels:
        for i,j in zip(lab,lab[1:]):
            require(words[i][-1] not in avoid[j], ("inside label", i,j))
        first.append(lab[0] if lab else None)
        last.append(words[lab[-1]][-1] if lab else None)
    # 0 is the no-block-yet marker, distinct from every normalized symbol.
    tails = [set() for _ in range(len(edges)+1)]
    tails[0].add(0)
    todo = deque([0])
    while todo:
        a = todo.popleft()
        for b,k in edges[a]:
            add = tails[a] if first[k] is None else {last[k]}
            if not add.issubset(tails[b]):
                tails[b].update(add)
                if b!=-1:
                    todo.append(b)
    require(0 not in tails[-1] and all(tails), "empty accepted output or unreachable vertex")
    for a,row in enumerate(edges):
        for b,k in row:
            if first[k] is None:
                require(tails[a]<=tails[b], "empty label closure")
            else:
                require(tails[a].isdisjoint(avoid[first[k]]) and last[k] in tails[b],
                        ("across labels",a,b,k))
    print("All possible block boundaries verified, including across empty labels.",flush=True)
    return [list(h.items()) for h in histories]


def potentials(edges, weight):
    """Find candidate potentials. Only the inequalities checked below are used."""
    dist = [None]*(len(edges)+1)
    dist[0] = 0
    todo, queued = deque([0]), {0}
    while todo:
        a = todo.popleft()
        queued.remove(a)
        for b,k in edges[a]:
            new = dist[a]+weight[k]
            if dist[b] is None or new<dist[b]:
                dist[b] = new
                if b==-1:
                    require(new>0, "nonpositive accepting path")
                elif b not in queued:
                    todo.append(b)
                    queued.add(b)
    return dist


def prove(edges, labels, blocks, matrix, date, table, factor):
    totals = list(map(sum,matrix))
    for j in range(92):
        for side in (-1,1):
            # slack on a single day-24 atom, propagated to the target day
            atom = [ULP[j]*t + side*factor*(S*matrix[i][j]-table[j]*t)
                    for i,t in enumerate(totals)]
            score = [sum(c*atom[i] for i,c in h) for h in blocks]
            weight = [sum(map(score.__getitem__,lab)) for lab in labels]
            phi = potentials(edges,weight)
            # Certificate verification independent of the search for phi.
            require(phi[0]==0 and phi[-1]>0, ("endpoints",date,j,side))
            require(all(phi[b]-phi[a]<=weight[k]
                        for a,row in enumerate(edges) for b,k in row), ("edge",date,j,side))
    print(f"Day {date}: 184 strict bounds, {184*sum(map(len,edges)):,} edge inequalities passed.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",type=Path,help="directory containing LookAndSay/ and tools/")
    parser.add_argument("--both",action="store_true",help="repeat with the day-one pair graph")
    args = parser.parse_args()
    verify_data()
    if args.lean:
        source_check(args.lean)
    a = powers()
    audit(a)
    for pairs in ([False,True] if args.both else [False]):
        edges,words,labels = graph(pairs)
        hist = certify_joins(edges,words,labels)
        prove(edges,labels,hist,a[259-24],259,P,1)
        prove(edges,labels,hist,a[285-24],285,R,2)
    print("All checks passed.")


if __name__=="__main__":
    main()
