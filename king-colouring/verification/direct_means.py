"""Check the weighted bound from the direct preference integration.

Run direct_pairs.py first. Pass its output filename as the only argument.
Uses exact single-block expectations and rounds the conditional two-block
contributions up to the next integer in the scale of the certificate.
"""
import sys
from collections import Counter
from math import comb
from itertools import combinations, product
from functools import cache
from fractions import Fraction as F
from pathlib import Path
import json

from direct_pairs import DATA, GRIDS, vector, reduced


def parts():
    # Positions of cuts in a composition of nine.
    unique=set()
    for mask in range(1,256):
        cuts=[0]+[x+1 for x in range(8) if mask>>x & 1]+[9]
        unique.add(tuple(sorted(b-a for a,b in zip(cuts,cuts[1:]))))
    return sorted(unique)


def layouts(names):
    # Pick actual labels in the seven slots and then all possible internal
    # matches among these labels. Canonicalize only equal repetition counts.
    def pairs(items):
        if not items:
            yield ()
            return
        u=items[0]
        for t in pairs(items[1:]):yield ((0,u),)+t
        for k in range(1,len(items)):
            for t in pairs(items[1:k]+items[k+1:]):yield ((u,items[k]),)+t
    out=set()
    for size in range(len(names)+1):
        for part in set(combinations(names,size)):
            for t in pairs(part):
                if len(t)<=7:out.add(tuple(sorted(t)))
    return sorted(out)


@cache
def anonymous(n):
    return tuple((r,b,comb(n,r)*comb(n-r,b)*2**(n-r-b))
                 for r in range(n+1) for b in range(n+1-r))


def single(index,p,w):
    t=DATA[index]
    grid=GRIDS[index]
    others=list(p)
    others.remove(w)
    duo=p==(1,4,4)
    light='group' in t
    # 9 is never used as an actual multiplicity.
    h=p[-1]
    denom=9-h
    n=sum(map(len,grid[:2]))
    a=len(grid[0])
    states=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

    @cache
    def price(ones,e,rr,bb):
        def at(c,v,offset=0):
            return F(sum(c[k+offset]*u for k,u in v[0]),v[1])
        loc=(e,rr,bb)
        def marginal(sign=0,kind='L'):return vector(grid,loc,0,0,sign,kind)
        if light:
            k=sum(ones)+e*w
            return at(t['C'][k],marginal())
        if duo:
            val=0
            for c,d in product((-1,1),repeat=2):
                if w==4:
                    alpha,beta=e*(1+int(c==1)),int(4 in ones)*(1+int(d==1))
                    col=int(1 in ones)
                    v=marginal(c,'D')
                    off=0
                else:
                    first,second=ones.count(4)>=1,ones.count(4)==2
                    alpha,beta=first*(1+int(c==1)),second*(1+int(d==1))
                    col=e
                    v=marginal()
                    off=2*n-a
                j=states.index(tuple(sorted((alpha,beta))))
                val+=at(t['C'][2*j+col],v,off)
            return val/4
        eh=e if w==h else int(h in ones)
        k=sum(ones)+e*w-h*eh
        val=0
        for c in (-1,1):
            u=t['states'][eh*(1+int(c==1))]
            line=u['C'][str(k)]
            if w==h:
                val+=at(line,reduced(marginal(c,'H'),u['ids']))
            elif p==(4,5):
                val+=sum(at(line,marginal(s),len(u['ids'])) for s in (-1,1))/2
            else:
                val+=at(line,marginal(),len(u['ids']))
        return val/2

    best=None
    cases=layouts(others)
    for edges in cases:
        values=[v for edge in edges for v in edge]
        absent=list(others)
        for v in values:
            if v:absent.remove(v)
        counts=Counter()
        for bits in product(range(2),repeat=len(values)+len(absent)):
            r=b=0
            for i in range(0,len(values),2):
                r+=bits[i]+bits[i+1]==0
                b+=bits[i]+bits[i+1]==2
            blue=tuple(sorted(k for k,y in zip(values+absent,bits) if y and k))
            counts[blue,r,b]+=1
        acc=0
        for (blue,r,b),count in counts.items():
            for x,y,z in anonymous(7-len(edges)):
                acc+=z*count*(price(blue,0,r+x,b+y)+price(blue,1,r+x,b+y))
        acc/=2**(15+len(absent))
        assert isinstance(acc,F)
        if light:
            acc-=F(sum(values)*t['fee'],4)
        elif duo:
            u,v,c,x,y,f,g,o=t['fees']
            if w==1:acc-=(u+o)*values.count(4)
            else:acc-=F((4*c+3*x+g)*values.count(4)+(v+3*y+4*f)*values.count(1),4)
        else:
            u,v,z=t['fees']
            if w==h:acc-=F(v*sum(values),4)
            elif h in values:acc-=F(h*u+(denom-1)*z,4)
        if best is None or best<acc:best=acc
    return best,len(cases)


def main(path):
    maxima=json.loads(Path(path).read_text(encoding='utf-8-sig').splitlines()[-1])
    assert len(maxima)==len(DATA)==19
    checked=0
    worst=F(0)
    for p in parts():
        idx,=[i for i,t in enumerate(DATA) if (p[-1]<4 and
              t.get('group')==('c' if p.count(3)>1 else 'b')) or tuple(t.get('part',()))==p]
        term=0
        for value,freq in Counter(p).items():
            unit,n=single(idx,p,value)
            term+=value*freq*unit/9
            checked+=n
        indices=[j for j,r in enumerate(p) for _ in range(r)]
        weights=[0]*4
        if p[-1]<4:
            for i,j in combinations(range(9),2):
                for k in set(range(9))-{i,j}:
                    weights[2*int(indices[i]!=indices[j])+int(indices[k] not in (indices[i],indices[j]))]+=1
        elif p==(1,4,4):
            weights=[12,12,16,8]
        else:
            for i,j in combinations(indices,2):
                code=(0 if i==j else 1) if j==len(p)-1 else 2+int(i!=j)
                weights[code]+=1
        for number,upper in zip(weights,maxima[idx]):
            if number:term+=F(number*upper,(252 if p[-1]<4 else 36)*2**31)
        term/=10**9
        assert term<F(2499883,10**7),(p,term,float(term))
        print(p,term)
        worst=max(worst,term)
    assert checked==909 and len(parts())==29
    print('29 partitions,',checked,'single-block cases. Worst upper bound',worst)


if __name__=='__main__':
    main(sys.argv[1])
