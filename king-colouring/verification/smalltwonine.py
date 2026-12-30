"""Nine vertices with sixteen independent internal positions. Pure integer check."""
from collections import Counter, defaultdict
from math import prod
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
import json
import sys

def partitions(d):
    n=len(d)
    return tuple(tuple(i for i in range(n) if d[i]==v) for v in sorted(set(d)))

def advance(P,mask,i):
    out=[]
    for cell in P:
        zeros=tuple(v for v in cell if v!=i and not mask>>v&1)
        ones=tuple(v for v in cell if v!=i and mask>>v&1)
        if zeros:out.append(zeros)
        if ones:out.append(ones)
    return tuple(out)

def canonical(P,G):
    if not P:return ()
    first=P[0]
    opt=None
    for i in first:
        counts=tuple(sum((G[i]>>v)&1 for v in c) for c in P)
        if opt is None or counts<opt[0]:
            opt=(counts,[i])
        elif counts==opt[0]:opt[1].append(i)
    # Equivalent twins give identical branches.
    reps=[]
    for i in opt[1]:
        if any((G[i]^G[j]) & ~((1<<i)|(1<<j)) == 0 for j in reps):continue
        reps.append(i)
    return (opt[0],)+min(canonical(advance(P,G[i],i),G) for i in reps)

def sparse(G,n):
    counts=[0]*(1<<n)
    for m in range(1,(1<<n)-1):
        h=m&-m
        counts[m]=counts[m^h]+(G[h.bit_length()-1]&m).bit_count()
        if counts[m] and counts[m]>2*m.bit_count()-3:return False
    return True

@lru_cache(maxsize=None)
def moves(sizes,d):
    if not sizes:
        return (0,) if d==0 else ()
    left=sum(sizes[1:])
    return tuple(((1<<k)-1)<<(sizes[0]-k) | (m<<sizes[0])
                 for k in range(max(0,d-left),min(sizes[0],d)+1)
                 for m in moves(sizes[1:],d-k))

def sorted_graphs(d):
    n=len(d)
    def rec(i,P,G):
        if i==n:
            yield G
            return
        r=d[i]-G[i].bit_count()
        caps=[len(c) for c in P]
        caps[0]-=1
        for tail in moves(tuple(caps),r):
            H=G.copy()
            H[i]|=tail<<(i+1)
            for j in range(i+1,n):
                H[j]|=((tail>>(j-i-1))&1)<<i
                if not 0<=d[j]-H[j].bit_count()<=n-i-2:break
            else:
                yield from rec(i+1,advance(P,H[i],i),H)
    yield from rec(0,partitions(d),[0]*n)

def enumerate_graphs(n):
    for d in combinations_with_replacement(range(3,min(n,10)),n):
        if sum(d)!=4*n-4:continue
        P=partitions(d)
        seen=set()
        for G in sorted_graphs(d):
            key=canonical(P,G)
            if key in seen:continue
            seen.add(key)
            if sparse(G,n):
                yield tuple((i,j) for i in range(n) for j in range(i+1,n) if G[i]>>j&1)

def split(E,n):
    def score(A):
        cut=sum((i in A)!=(j in A) for i,j in E)
        return cut, sum(i in A and j in A for i,j in E)
    x=min(combinations(range(n),n//2),key=score)
    y=tuple(i for i in range(n) if i not in x)
    return x,y,tuple((u,v) for u,v in E if (u in x)!=(v in x))

@lru_cache(maxsize=26000)
def okay(bits,mask,a):
    # Build the truth table for one row on a prescribed list of edges.
    m=mask.bit_count()
    signs=[int(abs(a+2*k-m)!=1) for k in range(m+1)]
    for j in range(bits):
        w=1<<j
        if mask>>j&1:signs=[x|(y<<w) for x,y in zip(signs,signs[1:])]
        else:signs=[x|(x<<w) for x in signs]
    return signs[0]

def part(E,U,W):
    order=W+tuple(e for e in E if e[0] in U and e[1] in U)
    width=len(order)
    low=(1<<(1<<len(W)))-1
    M=[]
    for i in U:
        mask=sum(1<<k for k,e in enumerate(order) if i in e)
        d=mask.bit_count()
        M.append([(a,okay(width,mask,a)) for a in range(d-9,10-d,2)])
    # The projected bit at an assignment records some extension inside U.
    def step(k,state):
        if k==len(U):
            for j in reversed(range(len(W),width)):
                state|=state>>(1<<j)
            result[state&low].append(tuple(A))
            return
        for x,s in M[k]:
            A[k]=x
            step(k+1,state&s)
    A=[0]*len(U)
    result=defaultdict(list)
    step(0,-1)
    return result

def bad(E,n):
    P,Q,W=split(E,n)
    L=part(E,P,W)
    R=part(E,Q,W)
    out=[]
    for b,U in L.items():
        for c,V in R.items():
            if b&c:continue
            for a,d in product(U,V):
                x=[0]*n
                for j,i in enumerate(P+Q):x[i]=(a+d)[j]
                out.append(tuple(x))
    return out,len(W),len(L)*len(R)

def weights(multiset):
    if not multiset:
        yield ()
        return
    for x in sorted(set(multiset)):
        tail=multiset.copy()
        tail.remove(x)
        for v in weights(tail):
            yield (x,)+v

def verify_labels(pattern):
    # Only the positive labels matter, paired with a zero is also a singleton.
    L=[int(x) for x in pattern if x!='0']
    for target in range(1,2*max(L)+1):
        def max_count(A):
            if not A:return 0
            u=A[0]
            best=(u==target)+max_count(A[1:])
            for i in range(1,len(A)):
                if u+A[i]==target:
                    best=max(best,1+max_count(A[1:i]+A[i+1:]))
            return best
        assert max_count(L)<=4

def witness(shifts,patterns):
    for p,options in patterns.items():
        for h in options:
            seen=set()
            for a in shifts:
                value=sum(u*v for u,v in zip(a,h))
                seen.add(value)
                if len(seen)>9:break
            else:
                return p,len(seen),h,seen
    raise AssertionError('no separating test')

def check(stream=None):
    choices={}
    for p in ('111122334','011112233','022223333'):
        verify_labels(p)
        choices[p]=list(weights(list(map(int,p))))
    graph_count=0
    total=counter=checks=0
    lengths=Counter()
    cuts=Counter()
    used=Counter()
    for E in enumerate_graphs(9):
        graph_count+=1
        d=[sum(i in e for e in E) for i in range(9)]
        total+=prod(10-i for i in d)
        B,c,g=bad(E,9)
        counter+=len(B)
        cuts[c]+=1
        checks+=g
        p,k,h,seen=witness(B,choices)
        used[p]+=1
        lengths[k]+=1
        assert all(sum(v*x for v,x in zip(a,h)) in seen for a in B)
        assert k<=9 and len(h)==9 and h.count(0)<=1
        if stream is not None:
            row=dict(edges=E, degrees=d, cut=c, table_pairs=g, labels=h,
                     forbidden=sorted(seen), bad_offsets=sorted(B))
            print(json.dumps(row,separators=(',',':')),file=stream)
    print('graphs',graph_count,'offsets',total,'bad',counter)
    print('cut sizes',dict(cuts),'pairs of tables',checks)
    print('labels',dict(used),'number of values',dict(lengths))
    assert graph_count==1075 and counter==33716


if __name__=='__main__':
    if len(sys.argv)==1:
        check()
    elif len(sys.argv)==2:
        with open(sys.argv[1],'w',encoding='ascii') as target:
            check(target)
    else:
        raise SystemExit('Usage: smalltwonine.py [output.jsonl]')
