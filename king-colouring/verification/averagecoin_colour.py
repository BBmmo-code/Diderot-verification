"""Exact common-coin sampler for the weighted guarantee. Return red zero-based (block, slot) pairs."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import lcm
from random import Random

from averagecoin import probabilities

def prepare(block_count,rows,weights):
    if not isinstance(block_count,int) or block_count < 0:
        raise ValueError('Invalid block count')
    rows = [tuple(sorted(row)) for row in rows]
    weights = list(map(F,weights if weights is not None else [1]*len(rows)))
    if len(weights) != len(rows) or any(w < 0 for w in weights):
        raise ValueError('Supply one nonnegative weight per row')
    active = {u for u,row in enumerate(rows) if len(row) >= 8 and weights[u]}
    blocks = [[[] for _ in range(8)] for _ in range(block_count)]
    for u,row in enumerate(rows):
        if len(row) > 9 or len(set(b for b,_ in row)) != len(row):
            raise ValueError('Overlong row or repeated block')
        for b,s in row:
            if not (0 <= b < block_count and 0 <= s < 8):
                raise ValueError('Invalid block or slot')
            edge = blocks[b][s]
            if len(edge) == 2:
                raise ValueError('A slot has more than two users')
            edge.append(u)
    dummy = len(rows)
    for edges in blocks:
        for i,edge in enumerate(edges):
            pair_ids = [v for v in edge if v in active]
            while len(pair_ids) < 2:
                pair_ids.append(dummy)
                dummy += 1
            edges[i] = tuple(pair_ids)
    return blocks,rows,weights,active,dummy





@cache
def choices(i,j):
    mixed=8-i-j
    # Probabilities for a blue output at RR, BB, and mixed positions.
    rr=probabilities(0,i-1,j)[0] if i else F(0)
    bb=1-probabilities(0,j-1,i)[0] if j else F(0)
    p,d=probabilities(1,i,j) if mixed else (F(0),F(0))
    assert i*rr+j*bb+mixed*p==4
    return rr,bb,p,d/max(1,mixed-1)


def distribution(edges,bits,sign):
    sums=[bits[x]+bits[y] for x,y in edges]
    rr,bb,p,delta=choices(sums.count(0),sums.count(2))
    m=sums.count(1)
    z=sum(c for c,e in zip(sign,sums) if e==1)
    prob=[rr if e==0 else bb if e==2 else p+delta*(m*c-z)
          for e,c in zip(sums,sign)]
    den=lcm(*(x.denominator for x in prob))
    out=[int(x*den) for x in prob]
    assert sum(out)==4*den and all(0<=x<=den for x in out)
    return den,out


def draw(den,nums,offset):
    red=[]
    for s,p in enumerate(nums):
        if offset>=p:red.append(s)
        offset=(offset-p)%den
    assert len(red)==4
    return red


def colour(block_count,rows,weights=None,seed=None):
    """Repeat until strictly less than 1/4 of the weight on rows of length 8 or 9 fails."""
    _,rows,w,active,_=prepare(block_count,rows,weights)
    groups=Counter()
    for i in sorted(active):groups[rows[i]]+=w[i]
    padded=[]
    n=block_count
    for row in groups:
        if len(row)==8:
            row+=((n,0),)
            n+=1
        padded.append(row)
    blocks,padded,w,_,size=prepare(n,padded,groups.values())
    mult=Counter(e for edges in blocks for e in edges)
    common=[e for e,m in mult.items() if m>=4]
    rng=Random(seed)
    total=sum(w)
    while True:
        bits=[rng.randrange(2) for _ in range(size)]
        signs={e:rng.choice((-1,1)) for e in common}
        red=set()
        for b,edges in enumerate(blocks):
            sign=[signs[e] if e in signs else rng.choice((-1,1)) for e in edges]
            den,nums=distribution(edges,bits,sign)
            for s in draw(den,nums,rng.randrange(den)):red.add((b,s))
        bad=sum(weight for row,weight in zip(padded,w) if sum(e in red for e in row) in (4,5))
        if not total or 4*bad<total:
            return {e for e in red if e[0]<block_count}
