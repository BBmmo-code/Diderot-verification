"""All single-block types and reproducible rank-9, mixed-length and duplicate tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from averagecoin import partitions
from averagecoin_colour import colour, distribution, draw


def example(p, rng):
    # Force precisely this mate profile on row zero and randomly match the others.
    rows = [set() for _ in range(16)]
    b = 0
    for a, count in enumerate(p, 1):
        for _ in range(count):
            ids = [i for i in range(1, 16) if i != a]
            rng.shuffle(ids)
            for j, v in enumerate([0, a]+ids):
                rows[v].add((b, j//2))
            b += 1
    return rows


def local():
    edges=list(zip(range(0,16,2),range(1,16,2)))
    types=0
    for i in range(9):
        for j in range(9-i):
            k=8-i-j
            bits=[0,0]*i+[1,1]*j+[0,1]*k
            for signs in product((-1,1),repeat=k):
                den,nums=distribution(edges,bits,[1]*(i+j)+list(signs))
                d2,other=distribution(edges,[1-x for x in bits],[1]*(i+j)+[-x for x in signs])
                assert all(F(a,den)+F(b,d2)==1 for a,b in zip(nums,other))
                end=0
                cuts={0,den}
                for x in nums:
                    end=(end+x)%den
                    cuts.add(end)
                cuts=sorted(cuts)
                count=[0]*8
                for x,y in zip(cuts,cuts[1:]):
                    red=draw(den,nums,x)
                    assert draw(den,nums,y-1)==red
                    for s in red:count[s]+=y-x
                assert count==[den-x for x in nums]
                types+=1
    print(types,'block types with complement and all interval lengths checked')


def check(n,rows,w,seed):
    red=colour(n,rows,w,seed=seed)
    assert Counter(b for b,s in red)==Counter({b:4 for b in range(n)})
    assert all(0<=s<8 for b,s in red)
    act=sum(m for m,r in zip(w,rows) if len(r)>=8)
    bad=sum(m for m,r in zip(w,rows) if 4<=len(red&r)<=len(r)-4)
    assert not bad or 4*bad<act


def run():
    local()
    rng=Random(93972)
    tests=0
    for p in partitions(9):
        rows=example(p,rng)
        for cut in (False,True):
            if cut:
                rows=[r-{min(r)} if v%3 else r for v,r in enumerate(rows)]
                rows[2]=set()
            for w in ([1]*16,[F(v%7,1+v%5) for v in range(16)]):
                check(9,rows,w,tests)
                tests+=1
    for n in (16,32,128,512):
        rows=[set() for _ in range(n)]
        ids=list(range(n))
        for k in range(9):
            rng.shuffle(ids)
            for j,v in enumerate(ids):rows[v].add(((k*n+j)//16,j//2%8))
        check(n*9//16,rows,[1]*n,tests)
        tests+=1
    check(0,[],[],0)
    check(10,[set(),set()], [0,0],0)
    print(tests+2,'weighted instances checked')


if __name__=='__main__':run()
