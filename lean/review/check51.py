#!/usr/bin/env python3
"""Independent audit of the look-and-say Chemical Theorem. Python 3.10+, no packages.

python3 check51.py                      # direct witness, graph, stress tests
python3 check51.py --through 11          # also enumerate 4 + ... + 4**11 seeds
python3 check51.py --lean /path/to/lean --oeis b119566.txt
The optional OEIS data are at https://oeis.org/A119566/b119566.txt.
--lean also checks every hand-over and enumerates the exceptional endings.
Only optional checks read outside data. No repository program is run.
Run without -O so the checks are active.
"""
import argparse, ast, hashlib, re
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")
SEED = '22333222112'
AS = '11131221131211322113322112'
SE = '13211321222113222112'
PU = '312211322212221121123222114'
NP = '13112221133211322112211213322114'

def say(seq):
    """Work directly with whole natural numbers. No decimal conversion of counts."""
    result = []
    i = 0
    while i < len(seq):
        j = i+1
        while j < len(seq) and seq[j] == seq[i]:
            j += 1
        result.extend((j-i, seq[i]))
        i = j
    return result

def step(s):
    # Only normalized pieces are sent here, with counts in 1..3.
    assert not re.search(r'(.)\1{3}',s)
    return ''.join(str(len(m[0])) + m[1] for m in re.finditer(r'(.)\1*',s))

@cache
def trial_heads(s):
    # Heuristic only. Every cut retained below is certified for ALL later days.
    h = set()
    for n in range(9):
        h.add(s[0])
        if n<8:
            s = step(s)
    return frozenset(h)

def split(s):
    end = len(s)
    parts = []
    for i in range(end-1,0,-1):
        if s[i-1] not in trial_heads(s[i:end]):
            parts.append(s[i:end])
            end = i
    if end:
        parts.append(s[:end])
    return parts[::-1]

def discover():
    # Generate the common elements starting only from 3.
    graph = {}
    stack = ['3']
    while stack:
        a = stack.pop()
        if a not in graph:
            graph[a] = split(step(a))
            stack.extend(graph[a])
    assert len(graph) == 92 and AS in graph and SE in graph
    for a in (PU,NP):
        graph[a] = split(step(a))
    assert len(graph) == 94 and all(x in graph for r in graph.values() for x in r)
    return graph

G = discover()
COMMON = set(G) - {PU, NP}
IDX = {s:i for i,s in enumerate(sorted(COMMON,key=lambda a:(len(a),a))+[PU,NP])}
BIT = {s:1<<i for s,i in IDX.items()}
ALL = (1<<92)-1

def heads(a):
    # Follow only first children until repetition. Simultaneous induction on
    # time justifies these predictions once the boundary checks below pass.
    seen = set()
    while a not in seen:
        seen.add(a)
        a = G[a][0]
    return {s[0] for s in seen}

HEAD = {s:heads(s) for s in G}

def check_table():
    delays = Counter()
    for a,row in G.items():
        assert ''.join(row) == step(a) == ''.join(map(str,say(list(map(int,a)))))
        for l,r in zip(row,row[1:]):
            assert l[-1] not in HEAD[r]
        for i in range(1,len(a)):
            b = a[i:]
            for t in range(9):
                if a[i-1] == b[0]:
                    delays[t+1] += 1
                    break
                b = step(b)
            else:
                raise AssertionError(('possible internal cut',a,i))
    assert [x for x in G if AS in G[x]] == [SE]
    assert set().union(*(set(G[x]) for x in COMMON)) == COMMON
    print("Closure from 3 yields 92 common elements. Checked 94 rows, including Pu(4) and Np(4).")
    print("Internal cuts by first day of failed independent evolution:",dict(sorted(delays.items())))
    print("Only parent of As is Se. Each common element has a parent among the 92.")

def compare(lean,oeis):
    if oeis:
        table = {int(i):s for i,s in (line.split() for line in oeis.read_text().splitlines() if line.strip() and not line.startswith('#'))}
        assert len(table)==92 and set(table.values())==COMMON and table[33]==AS and table[34]==SE
        print("OEIS A119566 matches all 92 entries, including As and Se.")
    if lean:
        def read(file, name):
            s=(lean/'LookAndSay'/(file+'.lean')).read_text()
            return ast.literal_eval(re.search(r'^def '+name+r' : [^\n]*:= (\[.*?\n\])',s,re.M|re.S)[1])
        elems = [''.join(map(str,a)) for a in read('Defs','elems')]
        assert len(elems)==92 and set(elems)==COMMON
        txt=(lean/'LookAndSay'/'Defs.lean').read_text()
        for name,sp in [('Pu',PU),('Np',NP)]:
            s=re.search(r'def '+name+r' .*?:=\s*\[(.*?)\]', txt)[1]
            assert s.replace(',','').replace('m','4')==sp
        elems.extend([PU,NP])
        rows=read('Lengths','decay')
        assert len(rows)==94
        assert all(G[a]==[elems[i] for i in r] for a,r in zip(elems,rows))
        assert elems[80]==AS and elems[72]==SE
        print("Lean matches all 92 words, both templates and every ordered decay row.")

def union(items):
    m = 0
    for x in items:
        m |= x
    return m

POW = [BIT]
for _t in range(65):
    POW.append({a:union(POW[-1][x] for x in row) for a,row in G.items()})

@cache
def delay(m):
    if m == BIT['22']:
        return None
    words = [a for a in BIT if BIT[a]&m]
    for t,values in enumerate(POW):
        if union(values[a] for a in words)&ALL == ALL:
            return t
    raise AssertionError(('too slow',words))

def singles():
    assert delay(BIT['22']) is None
    d = {a:delay(BIT[a]) for a in G if a!='22'}
    assert min(d.values())==35 and max(d.values())==44
    print("Other single species, days",min(d.values()),"to",max(d.values()),"slowest",sorted(a for a in d if d[a]==44))
    print("Missing transitions at 43 for non-H common seeds:",
          sorted((x,y) for x in COMMON-{'22'} for y in COMMON if POW[43][x]&BIT[y]==0))

def witness():
    s = list(map(int, SEED))
    for n in range(52):
        if n==9:
            z=''.join(map(str,s))
            assert z=='11131'+'22'+'123222112211213322112'
            print("Day 9:",z)
        if n==24:
            es = split(''.join(map(str,s)))
            assert all(x in G for x in es)
            assert all(l[-1] not in HEAD[r] for l,r in zip(es,es[1:]))
            print("Day 24:",len(s),"digits,",len(es),"atoms,",len(set(es)),"distinct")
        if n>=24:
            z=''.join(map(str,s))
            assert len(z)==len(s) and ''.join(es)==z
            if n>=49:
                missing = COMMON-set(es)
                starts=[m.start() for m in re.finditer('(?='+AS+')',z)]
                where,offset=[],0
                for a in es:
                    if a==AS:
                        where.append(offset)
                    offset+=len(a)
                assert missing=={49:{SE},50:{AS},51:set()}[n]
                assert len(s)=={49:721002,50:940264,51:1225348}[n]
                if n==50:
                    assert len(es)==122562 and not starts
                if n==51:
                    assert starts and where
                print(f"Day {n}: {len(s)} digits, {len(es)} atoms, {len(set(es))} species, missing {sorted(missing)}")
                print("  As substring offsets (zero-based, overlaps included)",starts)
                print("  As atom offsets",where,"Se atoms",es.count(SE))
                print("  SHA-256 (ASCII digits, no line ending)",hashlib.sha256(z.encode()).hexdigest())
            if n<51:
                es=[b for a in es for b in G[a]]
        if n<51:
            s=say(s)

# Independent exhaustive search. Split already on day 2, without a grammar,
# seven-stage machine, supplied good pieces or the repository's split predicate.
@cache
def fragment(a,t):
    """All first symbols ever, and exact species support t steps later."""
    if a in G:
        return HEAD[a],POW[t][a]
    assert t>0, ('unresolved fragment',a)
    children=split(step(a))
    support=0
    for i,x in enumerate(children):
        h,m=fragment(x,t-1)
        if i:
            assert children[i-1][-1] not in h
        else:
            first = {a[0]} | h
        support |= m
    return first,support

def day24(u):
    # From day 2 on, exterior symbols sit at data positions, separated
    # by counts in 1..3. Replacing all of them by 4 preserves equality of
    # neighbors, and therefore every later count. Keep Pu and Np apart.
    s=''.join(str(x) if 1<=x<=3 else '4' for x in say(say(u)))
    m=0
    end=len(s)
    for i in range(len(s)-1,-1,-1):
        if i==0 or s[i-1] not in trial_heads(s[i:end]):
            h,z=fragment(s[i:end],22)
            assert i==0 or s[i-1] not in h
            m |= z
            end=i
    return m

def first(u):
    m=day24(u)
    assert m&ALL != ALL  # excludes an earlier full day by persistence
    d=delay(m)
    return None if d is None else d+24

def stress():
    rng=Random(511223)
    seeds=[[0],[10**100],[0]*10001,[2]*22,[1]*10+[10]*10,[22],
           [1,2,3,0,4,11,2,5]*1000,[0,0,2,2,0,0,3,3,3,3,4,4]*500,
           [1,2,3]*4096,[2,2,3,3,3,2,2,2,1,1,0]]
    for m in [0,2,3,4,5,99,10**100]:
        u=list(map(int,SEED[:-1]))+[m]
        assert first(u)==51
        seeds.append(u)
    for _ in range(10000):
        u=rng.choices([0,1,1,2,2,3,3,4,12,10**30],k=rng.randint(1,120))
        if u!=[2,2]:
            seeds.append(u)
    hist=Counter(24+delay(day24(u)) for u in seeds)
    assert None not in hist and max(hist)<=51
    print("Stress tests:",len(seeds),"cases, longest",max(map(len,seeds)),"symbols, latest confirmed full day",max(hist))
    print("Verified first full day 51 for suffixes 0, 2, 3, 4, 5, 99 and 10**100.")

def sweep(n):
    hist=Counter()
    late=[]
    for size in range(1,n+1):
        for u in product((1,2,3,4),repeat=size):
            d=first(u)
            hist[d]+=1
            if d is None:
                assert u==(2,2)
            elif d>=50:
                late.append((d,''.join(map(str,u))))
            assert d is None or d<=51
        print("Through length",size,"tested",sum(hist.values()),"latest",max(d for d in hist if d),flush=True)
    print("Never full",hist.pop(None,0),"histogram",dict(sorted(hist.items())))
    print("All finite days >= 50", sorted(late))
    if n==11:
        assert sorted(late)==[(50,s) for s in ['221','22122','2233322112','2233322113','2233322114']]+[(51,SEED[:-1]+x) for x in '234']



def family_checks():
    # A finite check of the classification's constructive direction.
    # Every displayed block starts with 2 and the longest run has length 3.
    # Its permanent boundary to a subsequent block is justified in the report.
    def block(m):
        return list(map(int,SEED[:-1]))+[m]
    tails=[[],[2,2],block(2),block(3),block(3)+[2,2]]
    count=0
    for k in range(4):
        for labels in product((0,4,10,10**30),repeat=k):
            p=[x for a in labels for x in block(a)]
            for z in tails:
                u=p+z
                if not u or u==[2,2]:
                    continue
                b=day24(u)
                assert ALL ^ (union(POW[26][a] for a in BIT if b & BIT[a]) & ALL) == BIT[AS]
                assert first(u)==51
                count+=1
    print("Predicted slow seeds checked, including concatenated blocks:",count)
    assert first(block(3)+[2,2])==first(block(4)+[2,2])==51
    assert first(block(1))!=51
    # A boundary is essential. Juxtaposing the digit strings need not be a split.
    assert split('312')==['312'] and '312' in G and '3' in G and '12' in G
    assert '3' in HEAD['12']
    a,b,c='312','3','12'
    for i in range(1,10):
        a,b,c=step(a),step(b),step(c)
        if a!=b+c:
            print('The textual alternative 3 | 12 first fails on day',i,'giving',b+c,'instead of',a)
            break
    else:
        raise AssertionError('unexpected permanent cut in 312')

def audit_walk(lean):
    # Reconstruct complete open prefixes afresh instead of running the supplied
    # streaming transducer. At each level the last pair is the pending run.
    tables=(lean/'LookAndSay'/'Tables.lean').read_text()
    def unpack(name):
        blocks=re.findall(r'def '+name+r'\d+ : List Nat := (\[[^\]]+\])',tables)
        digits=[format(i,'o') for b in blocks for i in ast.literal_eval(b)]
        assert all(s[0]=='1' for s in digits)
        assert len(digits)==len(set(digits))
        return {s[1:] for s in digits}
    T,W=unpack('tc'),unpack('gc')
    assert (len(T),len(W))==(1442,666) and '22' in W
    info={w:fragment(w,15)[1] for w in W}
    d={w:15+delay(info[w]) for w in W if w!='22'}
    assert all(m&ALL!=ALL for m in info.values())
    print('Good pieces excluding H:',len(d),'range',min(d.values()),max(d.values()),
          'over 42',sum(t>42 for t in d.values()))
    assert (len(d),min(d.values()),max(d.values()),sum(t>42 for t in d.values()))==(665,33,45,29)
    def stable_start(v):
        # The three possible starting shapes used at an open cut in Split.lean.
        if len(v)<3:
            return False
        if v[0]=='1':
            return ((v[1]!='1' and v[2]!=v[1]) or
                    (len(v)>=4 and v[:3]=='111' and v[3]!='1'))
        return (v[0]=='3' and v[1]!='3' and
                (v[1]!=v[2] or (len(v)>=4 and v[3]!=v[1])))
    def sealed(v):
        pos=0
        for i in range(1,len(v)):
            if v[i-1]=='2':
                ok=stable_start(v[i:])
            else:
                ok=v[i:i+2]=='22' and stable_start(v[i+2:])
            if ok:
                yield v[pos:i]
                pos=i
    def inv(v):
        if len(v)%2 or any(x==y for x,y in zip(v[1::2],v[3::2])):
            return None
        return ''.join(x*int(c) for c,x in zip(v[::2],v[1::2]))
    def coverage(v,extra):
        if not v:
            return 0
        es=split(v)
        mask=0
        for i,a in enumerate(es):
            h,b=fragment(a,15)
            assert i==0 or es[i-1][-1] not in h
            mask|=b
        return union(POW[extra][a] for a in BIT if BIT[a]&mask)&ALL
    for extra in [27,26]:
        cov={w:union(POW[extra][a] for a in BIT if BIT[a]&m)&ALL for w,m in info.items()}
        failed=[]
        for p0 in [1,0]:
            visited=depth=transfers=ended=0
            bad=[]
            def visit(u,p):
                nonlocal visited,depth,transfers,ended
                v=u
                pending=''
                for _ in range(7):
                    y=step(v)
                    pending+=y[-2:] or '00'
                    v=y[:-2]
                pieces=list(sealed(v))
                front=''.join(pieces)
                assert v.startswith(front)
                if union(cov[z] for z in pieces)==ALL:
                    key=str(p)+u[-1]+pending+v[len(front):]
                    assert key in T, ('missing hand-over state',key)
                    transfers+=1
                    return
                visited+=1
                depth=max(depth,len(u)//2)
                counts='123' if p else '12'
                for tail in ['']+[x+'4' for x in counts]:
                    end=u+tail
                    z=end
                    for _ in range(7):
                        z=step(z)
                    assert z.startswith(front)
                    if z in ('','22'):
                        assert not pieces
                        continue
                    ended+=1
                    m=coverage(z,extra)
                    if m!=ALL:
                        missing=sorted(a for a in COMMON if not m&BIT[a])
                        prev=inv(end)
                        orig=inv(prev) if prev else None
                        bad.append((end,prev,orig,z,missing))
                for c in counts:
                    for x in '123':
                        if not u or x!=u[-1]:
                            visit(u+c+x,p^(int(c)%2))
            visit('',p0)
            print('Extra',extra,'start',p0,'nodes',visited,'depth',depth,'hand-overs',transfers,
                  'nontrivial ends',ended,'failed',len(bad))
            for case in bad:
                print('  (day 2, inverse, second inverse, day 9, missing)',case)
            if extra==27:
                assert (visited,depth)==((585,13) if p0 else (440,9))
                assert not bad
            else:
                assert len(bad)==(6 if p0 else 2)
                expected={'2211','221122'}
                if p0:
                    expected|={'2233222112','2233222113','2233222114','223322211322'}
                assert {x for x,_,_,_,_ in bad}==expected
                for word,y,x,z,absent in bad:
                    assert absent==[AS] and y is not None and step(y)==word
                    if x is None:
                        assert len(y)%2==1
                    else:
                        assert step(x)==y
                        assert x in {SEED,'22333222113','22333222114','2233322211322'}
            failed+=bad
        if failed:
            print('Distinct deficient endings:',len({b[0] for b in failed}))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through',type=int,default=0)
    parser.add_argument('--lean',type=Path)
    parser.add_argument('--oeis',type=Path)
    a=parser.parse_args()
    check_table()
    compare(a.lean,a.oeis)
    singles()
    witness()
    stress()
    family_checks()
    if a.lean:
        audit_walk(a.lean)
    if a.through:
        sweep(a.through)
    print("Independent checks passed.")
