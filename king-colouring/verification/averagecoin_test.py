"""Direct cross-check of the two-block transform on several slot configurations."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
import json

import averagecoin as a


@cache
def marginal(grid, target, own, red, blue, known, pos, heavy):
    # known shared mixed competitor coins, pos are +1.
    d=7-red-blue-known
    p,t=a.probabilities(target,red,blue)
    out=[F(0)]*sum(map(len,grid[:2]))
    custom=heavy and len(grid)>2
    points=grid[2+target*(1+int(own>0))] if custom else grid[target]
    start=0 if custom else target*len(grid[0])
    for k in range(d+1):
        x=p+t*(own+(2*k-d+2*pos-known)/F(max(d+known,1)))
        for j,c in a.interpolate(points,x):
            out[j+start]+=F(comb(d,k),2**d)*c
    assert sum(out)==1
    return tuple(out)


def block(grid, names, prefs, extra, coin, heavy):
    active=pos=0
    dm=Counter({(0,0):1})
    for x,y in zip(names[1::2],names[2::2]):
        if (min(x,y),max(x,y)) in extra and prefs[x]!=prefs[y]:
            active+=1
            pos+=int(extra[min(x,y),max(x,y)]==1)
        vals=Counter()
        for r,s in product(*[((prefs[q],) if q in prefs else (0,1)) for q in (x,y)]):
            for (i,j),m in dm.items():vals[i+int(r+s==0),j+int(r+s==2)]+=m
        dm=vals
    u=prefs[names[0]]
    den=sum(dm.values())
    out=[F(0)]*sum(map(len,grid[:2]))
    for (i,j),m in dm.items():
        for n,c in enumerate(marginal(grid,u,coin if u else 0,i,j,active,pos,heavy)):
            out[n]+=c*m/den
    assert sum(out)==1
    return tuple(out)


def prices(info, n, state, category, indicator):
    if not category:
        B,D=(a.triangle(info[k],n) for k in ['B','D'])
    else:
        st=info['states'][state]
        h=len(st['ids'])
        if category=='HH':B,D=(a.triangle(st[k],h) for k in ['HH','D'])
        elif category=='HO':return [st['HO'][i:i+n] for i in range(0,n*h,n)]
        else:return a.triangle(st['OO'],n)
    return [[u+indicator*v for u,v in zip(r,s)] for r,s in zip(B,D)]


def direct(item, left, right, label, marked, kind):
    grid,info,part=item
    duo=part==(1,4,4)
    both=part==(4,5)
    fixed=sorted((set(left)&set(right)) | {left[0],right[0],label})
    common={label if kind=='OO' else left[0]} if kind else set()
    if both or (duo and kind!='Z'):common|={left[0],right[0]}
    common=sorted(common)
    sums=Counter()
    cache_blocks={}
    count=0
    for x in product((0,1),repeat=len(fixed)):
        prefs=dict(zip(fixed,x))
        for y in product((-1,1),repeat=len(marked)+len(common)):
            extra=dict(zip(marked,y))
            own=dict(zip(common,y[len(marked):]))
            def get(names,main):
                key=(names,main,tuple(prefs.get(q) for q in names),y[:len(marked)],own.get(names[0],0))
                if key not in cache_blocks:
                    cache_blocks[key]=block(grid,names,prefs,extra,own.get(names[0],0),main)
                out=cache_blocks[key]
                if main and duo:
                    z=(a.F(0),)*len(grid[1])
                    if prefs[names[0]] and own[names[0]]==1:
                        out=out[:len(grid[0])]+z+out[len(grid[0]):]
                    else:out=out+z
                elif main:out=tuple(out[t] for t in info['states'][state]['ids'])
                assert sum(out)==1
                return out
            state=None
            if kind and not duo:
                h=label if kind=='OO' else left[0]
                state=0 if not prefs[h] else 1+int(own[h]==1)
            r=get(left,duo or kind in ('HH','HO'))
            s=get(right,kind in ('HH','U','V','Y'))
            sums[state,prefs[label],r,s]+=1
            count+=1
    value=0
    for (state,l,r,s),k in sums.items():
        if duo:
            n=sum(map(len,grid))
            if kind in ('U','V'):
                B,D=a.duo_triangles(info,n,len(grid[0]))[int(kind=='V')]
            elif kind=='Y':
                B,D=(a.triangle(info[k],len(r)) for k in ('Y','YD'))
            else:
                B,D=([info[k][i:i+n] for i in range(0,n*len(r),n)] for k in ('Z','ZD'))
            mat=[[x+l*y for x,y in zip(row,add)] for row,add in zip(B,D)]
        else:mat=prices(info,len(s) if kind!='HH' else sum(map(len,grid[:2])),state,kind,l)
        value+=sum(x*b*y for x,row in zip(r,mat) if x for b,y in zip(row,s) if b and y)*k
    return value/count


def cross(data):
    # Column 0 is the partner of the row under test.
    L=tuple(range(1,16))
    items=[]
    for info in data:
        grid=tuple(tuple(map(F,row)) for row in info['grid'])
        items.append((grid,info,tuple(info.get('part',()))))
    spectra=[a.matrices_for_t(items,t) for t in range(3)]
    records=0
    worst=F(0)
    for f in (1,2,16):
        R=(f,4,5,6,7,8,19,20,21,22,23,24,25,26,27)
        co=sorted(a.shared(L,R))
        assert len(co)==2
        labels=(1,4,8,10,17,19)
        mats=[a.contractions(L,R,labels,co,t,spectra) for t in range(3)]
        for n in (0,1,2):
            label=labels[(n+f)%len(labels)]
            act=co[:n]
            h=n-int(any(label in c for c in act))
            z=sum(comb(n,t)*mats[t][0]-comb(h,t)*mats[t][1][label] for t in range(n+1))
            out=a.decode(z,spectra[0][3])
            off=0
            for item in items:
                p=item[2]
                both=bool(p and p[-2]>=4)
                if not p:
                    tests=[(None,out[off])]
                elif p==(1,4,4):
                    tests=[]
                    if label not in (1,f):
                        for i,k in enumerate('UVYZ'):
                            if (i<2)==(f==1):tests.append((k,out[off+i]))
                else:
                    tests=[]
                    if label not in (1,f):
                        tests.append(('OO',out[off+2]+(out[off+3] if f==1 and both else 0)))
                        if f==1:tests.append(('HH',out[off]))
                        else:tests.append(('HO',out[off+1]))
                for category,approx in tests:
                    exact=direct(item,L,R,label,act,category)
                    err=approx/a.F(a.UNIT)-exact
                    assert 0<=err<a.F(1,10**10),(category,f,n,err,float(exact),approx/a.UNIT)
                    print('check',json.dumps(dict(table=p or item[1]['group'],right_mate=f,
                                                  shared=n,mark=label,category=category,
                                                  exact=str(exact),upper=str(F(approx,a.UNIT)))))
                    worst=max(worst,err)
                    records+=1
                off+=1 if not p else (4 if both else 3)
    print(records,'direct two-block means checked, maximum upward error',float(worst))


if __name__=='__main__':
    source=json.loads((a.ROOT/'averagecoin.json').read_text(encoding='ascii'))
    cross([source[0],next(t for t in source if t.get('part')==[1,1,3,4]),
           next(t for t in source if t.get('part')==[4,5]),
           next(t for t in source if t.get('part')==[1,2,6]),
           next(t for t in source if t.get('part')==[1,4,4])])
