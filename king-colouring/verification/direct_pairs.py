"""Second calculation of the two-block upper bounds without Walsh transforms.

Read the certificate, integrate the actual shared coin count, and sum preferences
directly on alternating components. No imports from the main verifier.
"""
from collections import Counter
from functools import cache, lru_cache
from fractions import Fraction as F
from math import comb, lcm
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
DATA = json.loads((Path(__file__).parent / 'averagecoin.json').read_text('ascii'))

def sym(values, n, offset=0):
    out = [[0]*n for _ in range(n)]
    k = offset
    for i in range(n):
        for j in range(i, n):
            out[i][j] = out[j][i] = values[k] * (2 if i == j else 1)
            k += 1
    assert k == offset + n*(n+1)//2
    return out

def rect(t, n):
    assert not len(t) % n
    return [t[i:i+n] for i in range(0,len(t),n)]

def blocks(v, a, b):
    m = a+2*b
    w = [[0]*m for _ in range(m)]
    p = t = 0
    for d in [a,b,b]:
        small = sym(v,d,t)
        for i in range(d):
            w[p+i][p:p+d] = small[i]
        p += d
        t += d*(d+1)//2
    assert t==len(v)
    return w

@cache
def matrices(index):
    rec = DATA[index]
    a, b = map(len, rec['grid'][:2])
    n = a+b
    if 'group' in rec:
        return [(sym(rec['B'],n),sym(rec['D'],n))]
    if rec['part']==[1,4,4]:
        return [(blocks(rec[c],a,b),blocks(rec[c+'D'],a,b)) for c in 'UV'] + [
            (sym(rec['Y'],a+2*b),sym(rec['YD'],a+2*b)),
            (rect(rec['Z'],n),rect(rec['ZD'],n))]
    out=[]
    for s in rec['states']:
        h=len(s['ids'])
        out.append((sym(s['HH'],h),sym(s['D'],h),rect(s['HO'],n),sym(s['OO'],n)))
    return out

@cache
def blue(e, i, j):
    # Preference of the target is red. e is the mate's bit.
    rr,bb=i+1-e,j
    q=8-rr-bb
    minority=min(rr,bb)
    share=min(q*min(41,25+9*abs(rr-bb)),50*(4-minority))
    if e==0:
        return (F(4-bb,rr)-F(share,50*rr) if rr>=bb else F(0)),F(0)
    p=F(share,50*q)
    if rr<bb:p=1-p
    d=min(F(4,25), (p-F(9,50))/2, (F(41,50)-p)/2) if q>=4 else F(0)
    assert d>=0
    return p,d

@cache
def vector(grid, block, g, z, own, kind):
    # g shared mixed competitor signs, z of them positive. own=0 means
    # the target position's private bit has been integrated before rounding.
    e,i,j=block
    p,d=blue(e,i,j)
    m=7-i-j
    left=m-g
    first,second=grid[:2]
    if kind=='H' and len(grid)==5:
        line=grid[2 if not e else 3+int(own==1)]
        start=0
    else:
        line=grid[e]
        start=e*len(first)
        if kind=='D' and e and own==1:start+=len(second)
    bins=Counter()
    for k in range(left+1):
        bias=F(2*(k+z)-m,max(m,1))
        x=p+d*(own-bias)
        assert line[0]<=x<=line[-1]
        a=next(u for u in range(1,len(line)) if line[u]>=x)
        b=F(comb(left,k),1<<left)
        y=(x-line[a-1])/(line[a]-line[a-1])
        bins[start+a-1]+=b*(1-y)
        bins[start+a]+=b*y
    assert sum(bins.values())==1
    den=lcm(*(v.denominator for v in bins.values()))
    return tuple((a,int(v*den)) for a,v in bins.items() if v),den

def bil(x,y,mat):
    return sum(r*s*mat[i][j] for i,r in x[0] for j,s in y[0])

def reduced(vec, ids):
    return tuple((ids.index(i),v) for i,v in vec[0]),vec[1]

GRIDS = [tuple(tuple(map(F,row)) for row in t['grid']) for t in DATA]

def expected(index, A, B, g, same):
    """Upper bounds in units of the stored integer prices, conditional on
    both blocks' preference counts. Each result is (price at bit 0, at bit 1).
    """
    data=DATA[index]
    part=data.get('part',[])
    grid=GRIDS[index]
    mat=matrices(index)
    duo=part==[1,4,4]
    L=4 if duo else 3 if part else 1
    nums=[0]*(2*L)
    denominator=1
    # Every loop adds outcomes of an explicit coin experiment, with small
    # common denominators. No floats, sampled values or cancellation heuristics.
    def add(t,u,v,w,signs=0,delta=None,channel=None):
        nonlocal denominator
        amount=bil(u,v,w)*multiplicity
        extra=bil(u,v,delta)*multiplicity if delta else 0
        d=u[1]*v[1]<<(g+signs)
        if denominator%d:
            k=lcm(denominator,d)//denominator
            nums[:]=[a*k for a in nums]
            denominator*=k
        k=denominator//d
        if channel!=1: nums[2*t]+=amount*k
        if channel!=0: nums[2*t+1]+=(amount+extra)*k
    for z in range(g+1):
        multiplicity=comb(g,z)
        def vec(site,sign=0,kind='L'):
            return vector(grid,site,g,z,sign,kind)
        if not part:
            add(0,vec(A),vec(B),mat[0][0],delta=mat[0][1])
        elif duo:
            if same:
                for c in (-1,1):
                    a,b=vec(A,c,'D'),vec(B,c,'D')
                    for i in (0,1):add(i,a,b,mat[i][0],1,mat[i][1])
            else:
                for c in (-1,1):
                    a=vec(A,c,'D')
                    add(3,a,vec(B),mat[3][0],1,mat[3][1])
                    for d in (-1,1):add(2,a,vec(B,d,'D'),mat[2][0],2,mat[2][1])
        else:
            # One distinguished mate. Its sign is common on H. In (4,5)
            # the remaining four incidences have another shared sign.
            second=part==[4,5]
            for c in (-1,1):
                state=A[0]*(1+int(c==1))
                ids=data['states'][state]['ids']
                a=reduced(vec(A,c,'H'),ids)
                if same:
                    b=reduced(vec(B,c,'H'),ids)
                    add(0,a,b,mat[state][0],1,mat[state][1])
                else:
                    if second:
                        for d in (-1,1):add(1,a,vec(B,d),mat[state][2],2)
                    else:add(1,a,vec(B),mat[state][2],1)
                if second and not same:continue
                for d in ((-1,1) if second else (0,)):
                    for bit in (0,1):
                        w=mat[bit*(1+int(c==1))][3]
                        add(2,vec(A,d),vec(B,d),w,1+int(second),channel=bit)
    return tuple(-(-v//denominator) for v in nums[::2]),tuple(-(-v//denominator) for v in nums[1::2])

# A state is a preference histogram encoded additively in mixed radix.
# Two mate bits, four fields of 3 bits for the RR, BB counts on each
# side, then the number of shared competitor edges with mixed colours.
RADIX = 1 << 71
largest_field = 0

def unpack(x, count):
    out=[]
    for _ in range(count):
        c=(x+RADIX//2)%RADIX-RADIX//2
        out.append(c)
        x=(x-c)//RADIX
    assert x==0
    return out

def pack(prices):
    global largest_field
    r=0
    for v in reversed(prices):
        # A block pair has at most 30 named preference bits.
        assert abs(v)<(1<<33)
        largest_field=max(largest_field,abs(v))
        r=r*RADIX+v
    return r

@cache
def terminal(code, same):
    q=code//4
    e,f=code&1,(code>>1)&1
    A=(e,q&7,(q>>3)&7)
    B=(f,(q>>6)&7,(q>>9)&7)
    g=q>>12
    assert not same or e==f
    val=[expected(i,A,B,g,same) for i in range(len(DATA))]
    a,b=[pack([x for pair in val for x in pair[j]]) for j in (0,1)]
    return a,b-a

def component(r, t, root=False, cycle=False, shared=False):
    """For a rooted path the root separates arms of lengths r,t.
    Otherwise r is the edge count and t is the first colour (0 or 1).
    """
    if root and not cycle:
        start=(r-1)%2
        center=r
        length=r+t
    else:
        start=t
        center=0 if root else -1
        length=r
    length_vertices=length+1-int(cycle)
    E=tuple((i,(i+1)%length_vertices, (start+i)%2) for i in range(length))
    def mark(v):
        if v==center:return None
        side=0
        mate=0
        for x,y,c in E:
            if v in (x,y):
                side|=1<<c
                if center in (x,y):mate|=1<<c
        return side,mate
    return E,center,shared,tuple(map(mark,range(length_vertices)))

@cache
def distribution(C, mark=-1):
    E,center,shared,flags=C
    def bits(v):
        if v==center:return (0,)
        return (1,) if v==mark else (0,1)
    # Only the previous and first preference bits need to be kept along a path.
    out=Counter()
    for first in bits(0):
        table={(0,first):1}
        for i,j,c in E:
            after=Counter()
            for (code,previous),cnt in table.items():
                for bit in ((first,) if j==0 else bits(j)):
                    if center in (i,j):
                        k=(previous+bit)<<c
                    elif previous==bit:
                        k=4<<(6*c+3*bit)
                    else:
                        k=(1<<14) if shared and c==0 else 0
                    after[code+k,bit]+=cnt
            table=after
        for (code,_),cnt in table.items():out[code]+=cnt
    assert sum(out.values())==1<<(len(flags)-int(center>=0)-int(mark>=0))
    return tuple(sorted(out.items()))

def convolve(A,B):
    if len(A)>len(B):A,B=B,A
    out={}
    for k,n in A:
        for l,m in B:
            out[k+l]=out.get(k+l,0)+n*m
    return tuple(out.items())

@lru_cache(maxsize=300)
def others(parts):
    if not parts:return ((0,1),)
    return convolve(distribution(parts[0]),others(parts[1:]))

@cache
def partial(a,b,minimum=0):
    # All non-root components of a pair of matchings.
    if a==b==0:return ((),)
    parts=[]
    for length in range(1,a+b+1):
        for first in range(1+length%2):
            x=length//2+int(length%2 and first==0)
            if x>a or length-x>b:continue
            for ring in range(1+int(length%2==0)):
                k=4*length+2*first+ring
                if k<minimum:continue
                for tail in partial(a-x,b-length+x,k):
                    parts.append(((length,first,False,bool(ring)),)+tail)
    return tuple(parts)

def layouts():
    for h in range(1,9):
        for rest in partial(8-h,8-h):yield (2*h,0,True,True),rest
    for x,y in product(range(1,17),repeat=2):
        a,b=(x+1)//2+y//2,x//2+(y+1)//2
        if max(a,b)>8:continue
        for rest in partial(8-a,8-b):yield (x,y,True,False),rest

def all_marks(parts,same):
    width=sum(len(c[-1])-int(c[1]>=0) for c in parts)
    # First compute the unconditional score at bit 0, then the correction
    # for the marked label. A fresh mark is independent with probability 1/2.
    base=diff=0
    for k,m in convolve(distribution(parts[0]),others(parts[1:])):
        a,b=terminal(k,same)
        base+=a*m
        diff+=b*m
    yield (0,0),2*base+diff,width+1
    previous=set()
    for i,c in enumerate(parts):
        if c in previous:continue
        previous.add(c)
        remaining=parts[:i]+parts[i+1:]
        tail=others(remaining)
        used=set()
        for l,flag in enumerate(c[-1]):
            if flag is None:continue
            head=distribution(c,l)
            key=(flag,head)
            if key in used:continue
            used.add(key)
            difference=sum(terminal(k,same)[1]*m for k,m in convolve(head,tail))
            yield flag,base+difference,width

def solve():
    cnt=cases=0
    size=sum(1 if 'group' in t else 4 if t['part']==[1,4,4] else 3 for t in DATA)
    top=[[None]*4 for _ in DATA]
    classes=Counter()
    for root,tail in layouts():
        same=root==(2,0,True,True)
        root=component(*root)
        aa,bb=[int(any(f and f[0]==3 and f[1]&bit for f in root[-1])) for bit in (1,2)]
        sharedpairs=tail.count((2,0,False,True))
        classes[same]+=1
        cnt+=1
        for j in range(sharedpairs+1):
            marked=[component(2,0,False,True,True)]*j
            rest=[component(*c) for c in tail]
            for c in marked:rest.remove(component(2,0,False,True))
            parts=(root,)+tuple(marked+rest)
            for (sites,mate),numer,bits in all_marks(parts,same):
                cases+=1
                # Use a common denominator 2^31 for all means.
                vals=unpack(numer,size)
                def update(i,k,v,f=0):
                    y=(v<<(31-bits))+(f<<31)
                    if top[i][k] is None or top[i][k]<y:top[i][k]=y
                offset=0
                for i,rec in enumerate(DATA):
                    if 'group' in rec:
                        update(i,2*int(not same)+int(not mate),vals[offset],0 if same else rec['fee']*(aa+bb))
                        offset+=1
                    elif rec['part']==[1,4,4]:
                        u,v,w,x,y,f,g,r=rec['fees']
                        if not mate:
                            if same:
                                update(i,0,vals[offset],x*sites.bit_count())
                                update(i,1,vals[offset+1],y*sites.bit_count())
                            else:
                                update(i,2,vals[offset+2],w*(aa+bb)+f*sites.bit_count())
                                update(i,3,vals[offset+3],u*aa+v*bb+g*(sites&1)+r*(sites>>1))
                        offset+=4
                    else:
                        x,y,z=rec['fees']
                        if not mate:
                            if same:update(i,0,vals[offset])
                            elif not sites:update(i,1,vals[offset+1],x*aa+y*bb)
                            if same or rec['part']!=[4,5]:
                                update(i,2+int(not same),vals[offset+2],z*sites.bit_count())
                        offset+=3
                assert offset==size
        if cnt%1000==0:print(cnt,cases,terminal.cache_info(),flush=True)
    assert classes=={True:767,False:7001}
    print('graphs',cnt,'distinct marked contexts visited after symmetry pruning',cases)
    print('largest absolute conditional integer before packing',largest_field)
    return top

if __name__=='__main__':
    print(json.dumps(solve()))
