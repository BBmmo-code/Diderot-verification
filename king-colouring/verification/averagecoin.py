"""Recheck common-coin bounds using only integer arithmetic after building the local tables."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as multisets, product
from math import comb, lcm
from pathlib import Path
import json
from functools import lru_cache
from collections import defaultdict

if not __debug__:
    raise SystemExit("Assertions must be enabled for verification.")

ROOT = Path(__file__).resolve().parent
SCALE = 10**9
HALF, LOW, SLOPE, DEV = F(1,2), F(9,50), F(9,50), F(4,25)


def partitions(n, low=1):
    if n == 0:
        yield ()
    for m in range(low, n+1):
        for rest in partitions(n-m, m):
            yield (m,) + rest


@lru_cache(None)
def arrangements(rest):
    """Other partners: absent, sharing with a nonpartner, or paired together."""
    if not rest:
        return {((), ())}
    a, tail = rest[0], rest[1:]
    result = set()
    for pairs, absent in arrangements(tail):
        result.add((pairs, (a,)+absent))
        result.add((tuple(sorted(((0, a),)+pairs)), absent))
    for t, b in enumerate(tail):
        for pairs, absent in arrangements(tail[:t]+tail[t+1:]):
            result.add((tuple(sorted(((a, b),)+pairs)), absent))
    return result


@lru_cache(None)
def pair_counts(pairs):
    """Coefficients by (partner mismatch multiplicity, double red, double blue)."""
    if not pairs:
        return {(0, 0, 0): 1}
    a, b = pairs[0]
    counts = defaultdict(int)
    for (k, i, j), c in pair_counts(pairs[1:]).items():
        counts[k, i+1, j] += c
        counts[k+a, i, j] += c
        counts[k+b, i, j] += c
        counts[k+a+b, i, j+1] += c
    return counts


# A and B are the two block labels. The union has maximum degree two.
REST=[]
for r in range(8):
    if r:REST.extend([('cycle',r,r),('path',r,r)])
    REST.extend([('path',r+1,r),('path',r,r+1)])


@lru_cache(None)
def tails(a,b,j=0):
    if a==b==0:return [()]
    out=[]
    for i in range(j,len(REST)):
        t,u,v=REST[i]
        if u<=a and v<=b:
            out.extend(((t,u,v),)+s for s in tails(a-u,b-v,i))
    return out


def graphs():
    # First specify the component containing row 0.
    for r in range(1,9):
        for rest in tails(8-r,8-r):
            yield ('cycle',2*r,0),rest
    for s in range(1,16):
        for t in range(1,17-s):
            a=(s+1)//2+t//2
            b=(t+1)//2+s//2
            if max(a,b)<=8:
                for rest in tails(8-a,8-b):
                    yield ('path',s,t),rest


def indices(main,rest):
    e=[[],[]]
    def add(vertices,first):
        for j,uv in enumerate(zip(vertices,vertices[1:])):
            e[(first+j)%2].append(uv)
    kind,s,t=main
    if kind=='cycle':
        add(list(range(s))+[0],0)
        n=s
    else:
        add(list(range(s+1)),0)
        add([0]+list(range(s+1,s+t+1)),1)
        n=s+t+1
    for kind,u,v in rest:
        length=u+v
        if kind=='cycle':
            add(list(range(n,n+length))+[n],0)
            n+=length
        else:
            add(list(range(n,n+length+1)),int(u<v))
            n+=length+1
    def order(edges):
        assert len(edges)==8
        a=sum((tuple(sorted(z)) for z in sorted(edges,key=lambda z:0 not in z)),())
        assert len(set(a))==16 and a[0]==0
        return a[1:]
    return order(e[0]),order(e[1])


def triangle(row, n):
    out = [[0]*n for _ in range(n)]
    assert len(row) == comb(n+1, 2)
    for (i,j), v in zip(multisets(range(n), 2), row):
        out[i][j] = out[j][i] = v * (1+(i==j))
    return out


def probabilities(e, i, j):
    # Other slots include i red pairs, j blue pairs and q mixed pairs.
    q = 7-i-j
    I = i+1-e
    a,b = max(I,j), min(I,j)
    h = min(F(4-b), (q+e)*min(1-LOW, HALF+SLOPE*(a-b)))
    assert max(0,4-b-a) <= h <= min(q+e,4-b)
    if not e:
        p = (4-j-h)/I if I>=j else F(0)
        return p, F(0)
    p = h/(q+1) if I>=j else 1-h/(q+1)
    d = min(DEV, (p-LOW)/2, (1-LOW-p)/2) if q>=3 else F(0)
    assert d>=0 and p-2*d>=LOW and p+2*d<=1-LOW
    return p,d


def interpolate(grid, x):
    for i,(a,b) in enumerate(zip(grid,grid[1:])):
        if a<=x<=b:
            r = (x-a)/(b-a)
            return [(i,1-r), (i+1,r)]
    raise AssertionError(x)


@cache
def local(grid, e, i, j, own, t):
    """Walsh coefficient for a chosen set of t out of q OTHER mixed coins."""
    q = 7-i-j
    p,d = probabilities(e,i,j)
    vals = [F(0)]*len(grid)
    for k in range(q+1):
        x = p + d*(own+1-F(2*k,max(q,1)))
        w = sum((-1)**r * comb(t,r) * comb(q-t,k-r)
                for r in range(max(0,k-q+t),min(t,k)+1))
        for h,r in interpolate(grid,x):
            vals[h] += F(w,2**q)*r
    assert sum(vals) == int(not t)
    return tuple(vals)


@cache
def table(grid):
    out, den = {}, 1
    n=len(grid[0])+len(grid[1])
    for e,own in [(0,0),(0,2),(1,0),(1,1),(1,-1)]:
        custom=len(grid)>2 and own!=0
        points=grid[{2:2,-1:3,1:4}[own]] if custom else grid[e]
        for i in range(8):
            for j in range(8-i):
                for t in range(8-i-j):
                    a = local(points,e,i,j,own if e else 0,t)
                    den = lcm(den, *[v.denominator for v in a])
                    start=len(grid[0]) if e and not custom else 0
                    assert start+len(a)<=n
                    out[e,i,j,own,t] = [F(0)]*start + list(a) + [F(0)]*(n-start-len(a))
    return {(e,i,j,o,t):tuple(int(den*x) for x in vals)
            for (e,i,j,o,t),vals in out.items()}, den


def poly(t, X, d):
    a=[1,0,0,0,0,0]
    for i in t:
        x=X[i]
        for j in range(5,0,-1):
            a[j]=(d-x)*a[j]+x*a[j-1]
        a[0]*=d-x
    return a


def pairsum(t,M):
    return sum(M[i][j] for h,i in enumerate(t) for j in t[:h])


def grids(grid):
    d = lcm(*(x.denominator for z in grid for x in z))
    return d, [int(v*d) for a in grid[:2] for v in a], [0]*len(grid[0])+[1]*len(grid[1])


def check_light(grid, info):
    d,X,E = grids(grid)
    n=len(X)
    B,D = (triangle(info[k],n) for k in ('B','D'))
    count=0
    for t in multisets(range(n),9):
        k=sum(E[i] for i in t)
        c=sum(info['C'][k][i] for i in t)
        a=sum(7*B[i][j]+(k-E[i]-E[j])*D[i][j] for h,i in enumerate(t) for j in t[:h])
        p=poly(t,X,d)
        assert 252*SCALE*(p[4]+p[5]) <= d**9*(28*c+a), (t,k)
        count+=1
    return count


def check_marked(grid, info, part):
    d,X,E = grids(grid)
    m,n = part[-1],len(X)
    q=9-m
    K={sum(b*w for b,w in zip(v,part[:-1])) for v in product((0,1),repeat=len(part)-1)}
    count=0
    assert len(info['states'])==3
    for s,st in enumerate(info['states']):
        assert set(map(int,st['C']))==K
        ids=st['ids']
        assert len(ids)==len(set(ids))
        Hvalues=[int(x*d) for x in grid[2+s]] if len(grid)>2 else X
        h=len(ids)
        HH,D,OO=triangle(st['HH'],h),triangle(st['D'],h),triangle(st['OO'],n)
        heavy=[]
        for t in multisets(range(h),m):
            heavy.append((poly([ids[i] for i in t],Hvalues,d), pairsum(t,HH),pairsum(t,D),
                          {k:sum(st['C'][str(k)][i] for i in t) for k in K},
                          [sum(st['HO'][n*i+j] for i in t) for j in range(n)]))
        for u in multisets(range(n),q):
            k=sum(E[i] for i in u)
            if k not in K:continue
            a=poly(u,X,d)
            z=[a[4-i]+a[5-i] for i in range(5)]+[a[0]]
            b=4*sum(st['C'][str(k)][j+h] for j in u)+pairsum(u,OO)
            for p,r,w,c,l in heavy:
                loss=sum(x*y for x,y in zip(z,p))
                price=q*(4*c[k]+r+sum(l[j] for j in u)+b)+k*w
                assert 36*q*SCALE*loss<=d**9*price,(part,u)
                count+=1
    return count



# In (1,4,4), use two four-block groups with symmetric roles.
DUO_STATES = list(multisets(range(3),2))


def duo_check(grid,info):
    d,X,E=grids(grid)
    n=len(X)
    a=len(grid[0])
    pts=grid[0]+grid[1]*2
    h=len(pts)
    p=[int(d*x) for x in pts]+X
    ids=(range(a),range(a,n),range(n,h))
    Y,YD=[triangle(info[name],h) for name in ('Y','YD')]
    U,V=duo_triangles(info,n,a)
    c=0
    ways=[list(multisets(x,4)) for x in ids]
    for k,(u,v) in enumerate(DUO_STATES):
        for r in ways[u]:
            for s in ways[v]:
                t=r+s
                f=poly(t,p,d)
                fixed=sum(Y[i][j] for i in r for j in s)
                z0=sum(YD[i][j] for i in r for j in s)
                fixed+=pairsum(r,U[0])+pairsum(s,U[0])
                if v:fixed+=pairsum(r,U[1])
                if u:fixed+=pairsum(s,U[1])
                fixed+=pairsum(r,V[0])+pairsum(s,V[0])
                z=z0+pairsum(r,V[1])+pairsum(s,V[1])
                for j in range(n):
                    C=info['C'][2*k+E[j]]
                    a0=4*(sum(C[i] for i in t)+C[h+j])
                    b0=fixed+E[j]*z+sum(info['Z'][i*n+j] for i in t)
                    if v:b0+=sum(info['ZD'][i*n+j] for i in r)
                    if u:b0+=sum(info['ZD'][i*n+j] for i in s)
                    loss=(d-X[j])*(f[4]+f[5])+X[j]*(f[3]+f[4])
                    assert 36*SCALE*loss<=d**9*(a0+b0), (u,v,r,s,j)
                    c+=1
    return c


def duo_triangles(info,n,a):
    # Each same-mate price has three diagonal blocks, one per state.
    def expand(name):
        z=zeros(2*n-a)
        pos=0
        start=0
        for m in (a,n-a,n-a):
            end=pos+comb(m+1,2)
            small=triangle(info[name][pos:end],m)
            for i,row in enumerate(small):
                z[start+i][start:start+m]=row
            pos=end
            start+=m
        assert pos==len(info[name])
        return z
    return [(expand(k),expand(k+'D')) for k in ('U','V')]


def duo_stars(grid, info, evidence):
    R,den=table(grid)
    n=sum(map(len,grid))
    h=2*n-len(grid[0])
    u,v,w,x,y,f,g,r=info['fees']
    count=0
    total=F(0)
    for singleton in (0,1):
        best=None
        for pairs,absent in sorted(arrangements((3,3) if singleton else (1,3))):
            T=pair_counts(((0,0),)*(7-len(pairs))+pairs).copy()
            for a in absent:
                extra=T.copy()
                for (k,i,j),cnt in T.items():
                    extra[k+a,i,j]+=cnt
                T=extra
            z=0
            for (k,i,j),cnt in T.items():
                b=k//3
                for l in range(b+1):
                    other=[0]*(1+singleton-b)+[1]*(b-l)+[2]*l
                    weight=F(cnt*comb(b,l),2**b)
                    if singleton:
                        for e in (0,1):
                            C=info['C'][2*DUO_STATES.index(tuple(other))+e]
                            z+=weight*sum(g*t for g,t in zip(C[h:],R[e,i,j,0,0]))
                    else:
                        for state in range(3):
                            key=tuple(sorted([*other,state]))
                            C=info['C'][2*DUO_STATES.index(key)+k%3]
                            e=int(state>0)
                            shift=(n-len(grid[0]))*int(state==2)
                            rc=R[e,i,j,(0,-1,1)[state],0]
                            z+=weight*sum(g*t for g,t in zip(C[shift:],rc))/(1+e)
            assert sum(T.values())==2**(14+len(absent))
            val=z/(den*2**(15+len(absent)))
            d=sum(a+b for a,b in pairs)
            if singleton:val-=(u+r)*(d//3)
            else:val-=F((d//3)*(4*w+3*x+g)+(d%3)*(v+3*y+4*f),4)
            evidence[1 if singleton else 4].append(str(val))
            if best is None or best<val:best=val
            count+=1
        total+=(1 if singleton else 8)*best/9
    return total,count


def duo_matrices(grid,info,pool,S):
    n=len(S[0])
    a=len(grid[0])
    h=2*n-a
    v=len(S)
    R,W=[],[]
    for z in pool:
        r=z[n:2*n]
        m=z[2*n:3*n]
        p=z[3*n:]
        assert not any(r[a:]+m[:a]+p[:a])
        R.append(tuple(2*x for x in r[:a])+m[a:]+p[a:])
        W.append((0,)*a+m[a:]+tuple(-x for x in p[a:]))
    out=[]
    for A,D in duo_triangles(info,n,a):
        B,J=zeros(v),zeros(v)
        for T in (R,W):
            accum(B,T,T,A,2)
            accum(J,T,T,D)
        out.append(([[x+y for x,y in zip(r,t)] for r,t in zip(B,J)],J))
    for name in ('Y','Z'):
        B,J=zeros(v),zeros(v)
        for A,k in ((B,name),(J,name+'D')):
            if name=='Y':
                accum(A,R,R,triangle(info[k],h),2 if A is B else 1)
            else:
                accum(A,R,S,[info[k][i:i+n] for i in range(0,h*n,n)],4 if A is B else 2)
        out.append(([[x+y for x,y in zip(r,t)] for r,t in zip(B,J)],J))
    return out


def stars(part, grid, info, evidence):
    """Coefficient expectation on one target block, including single-slot charges."""
    R,den=table(grid)
    if part==(1,4,4):return duo_stars(grid,info,evidence)
    marked='states' in info
    ls=list(part)
    M=ls[-1]
    if marked:ls[-1]=10
    total=F(0)
    count=0
    for w,rep in Counter(ls).items():
        rest=ls.copy()
        rest.remove(w)
        best=None
        for pairs,absent in sorted(arrangements(tuple(rest))):
            if len(pairs)>7: continue
            T=pair_counts(((0,0),)*(7-len(pairs))+pairs).copy()
            for a in absent:
                new=T.copy()
                for (k,i,j),v in T.items():
                    new[k+a,i,j]+=v
                T=new
            num=0
            for (k,i,j),v in T.items():
                for e in (0,1):
                    s=k+e*w
                    if not marked:
                        c=info['C'][s]
                        num+=4*v*sum(x*y for x,y in zip(c,R[e,i,j,0,0]))
                    else:
                        for a,(eh,coin) in enumerate(((0,0),(1,-1),(1,1))):
                            if eh!=s//10:continue
                            st=info['states'][a]
                            c=st['C'][str(s%10)]
                            h=len(st['ids'])
                            if w==10:
                                r=R[e,i,j,coin if e else 2,0]
                                assert sum(r[jj] for jj in st['ids'])==den
                                val=sum(x*r[jj] for x,jj in zip(c,st['ids']))
                            else:
                                if e and part[-2]>=4:
                                    val=F(sum(x*y for coin2 in (-1,1)
                                              for x,y in zip(c[h:],R[e,i,j,coin2,0])),2)
                                else:
                                    val=sum(x*y for x,y in zip(c[h:],R[e,i,j,0,0]))
                            num+=(4 if eh==0 else 2)*v*val
            assert sum(T.values())==2**(14+len(absent))
            out=F(num,4*den*2**(15+len(absent)))
            if marked:
                u,v,z=info['fees']
                usage=sum(a+b for a,b in pairs)
                if w==10:
                    out-=F(v*usage,4)
                elif usage>=10:
                    out-=F(u*M+z*(8-M),4)
            else:
                out-=F(info['fee']*sum(a+b for a,b in pairs),4)
            evidence[M if w==10 else w].append(str(out))
            if best is None or best<out:best=out
            count+=1
        total+=(M if w==10 else w)*rep*best/9
    return total,count


@cache
def walsh(grid,t):
    """Choose t mixed competitor slots. Transform in the preferences of the remaining names."""
    R,den=table(grid)
    n=15-2*t
    mask=0x2aaa & ((1<<n)-1)
    data=[]
    for s in range(2**n):
        i=(~(s|(s>>1))&mask).bit_count()
        j=(s&(s>>1)&mask).bit_count()
        e=s&1
        base=R[e,i,j,0,t]
        zero=(0,)*len(base)
        data.append(base+(R[e,i,j,2,t] if not e else zero)
                    +(zero if not e else R[e,i,j,-1,t])
                    +(zero if not e else R[e,i,j,1,t]))
    for j in range(n):
        for a in range(0,2**n,2<<j):
            for c in range(a,a+(1<<j)):
                b=c+(1<<j)
                x,y=data[c],data[b]
                data[c]=tuple(u+v for u,v in zip(x,y))
                data[b]=tuple(u-v for u,v in zip(x,y))
    # Only target bit, number of doubled and number of single selected names matter.
    pool={}
    code=[]
    for s,val in enumerate(data):
        k=((s&1),(s&(s>>1)&mask).bit_count(),((s^(s>>1))&mask).bit_count())
        if k not in pool:pool[k]=(len(pool),val)
        assert pool[k][1]==val
        code.append(pool[k][0])
    return code,[z for _,z in pool.values()]


def form(A,B,M):
    x=[[sum(u*v for u,v in zip(a,b)) for b in zip(*M)] for a in A]
    return [[sum(u*v for u,v in zip(a,b)) for b in B] for a in x]


def zeros(m):
    return [[0]*m for _ in range(m)]


def accum(X,A,B,M,w=1):
    Y=form(A,B,M)
    for x,y in zip(X,Y):
        for k,v in enumerate(y):x[k]+=w*v


def score_matrices(grid,t,info,both):
    """Coefficients for 8 times the score, using base minus Walsh-flipped matrix."""
    ids,pool=walsh(grid,t)
    n=sum(map(len,grid[:2]))
    S=[v[:n] for v in pool]
    if info.get('part')==[1,4,4]:return duo_matrices(grid,info,pool,S)
    v=len(S)
    b=[zeros(v) for _ in range(3)]
    d=[zeros(v) for _ in range(3)]
    if 'states' not in info:
        B,D=triangle(info['B'],n),triangle(info['D'],n)
        accum(b[0],S,S,B,8)
        accum(b[0],S,S,D,4)
        accum(d[0],S,S,D,4)
        return [(b[0],d[0])]
    if both:
        assert len(grid)==2
        # Twice the ordinary-slot spectrum. Keep its own coin before interpolation.
        S=[tuple(2*x+y+z for x,y,z in zip(v[n:2*n],v[2*n:3*n],v[3*n:])) for v in pool]
    for r,st in enumerate(info['states']):
        h=len(st['ids'])
        U=[z[(r+1)*n:(r+2)*n] for z in pool]
        H=[tuple(a[j] for j in st['ids']) for a in U]
        assert all(sum(abs(x) for x in a)==sum(abs(x) for x in b0) for a,b0 in zip(U,H))
        w=2 if r==0 else 1
        # H already contains the indicator of the prescribed preference.
        # Conditional HH and HO means divide by its probability 1/2.
        accum(b[0],H,H,triangle(st['HH'],h),4*w)
        DD=triangle(st['D'],h)
        accum(b[0],H,H,DD,2*w)
        accum(d[0],H,H,DD,2*w)
        accum(b[1],H,S,[st['HO'][i:i+n] for i in range(0,h*n,n)],(2 if both else 4)*w)
        M=triangle(st['OO'],n)
        accum(b[2],S,S,M,2*w)
        accum(d[2],S,S,M,-2*w if r==0 else 2*w)
    output=list(zip(b,d))
    if both:
        # For two identical ordinary mates, the secondary coin is shared as well.
        L=[tuple(a-b1 for a,b1 in zip(z[3*n:],z[2*n:3*n])) for z in pool]
        W,J=zeros(v),zeros(v)
        for r,st in enumerate(info['states']):
            M=triangle(st['OO'],n)
            w=2 if r==0 else 1
            # The price below uses one extra factor 4, removed after the transform.
            accum(W,L,L,M,2*w)
            accum(J,L,L,M,-2*w if r==0 else 2*w)
        output.append((W,J))
    return output


# Each entry is a directed bound, on a fixed 2^-60 grid, in scaled-price units.
UNIT = 1 << 60
BASE = 1 << 140
largest_field = 0


def matrices_for_t(items,t):
    packed=[]
    first=None
    for grid,info,part in items:
        ids,pool=walsh(grid,t)
        if first is None:first=ids
        assert first==ids
        den=table(grid)[1]
        denom=8*(den*2**15)**2
        planes=score_matrices(grid,t,info,bool(part and part[-2]>=4))
        for i,(B,D) in enumerate(planes):
            div=denom*(4 if part==(4,5) and i>=2 else 1)
            mul=UNIT << (3*t)
            def quantize(X,sign):
                global largest_field
                Y=[[(sign*x*mul//div)*sign for x in row] for row in X]
                peak=max(abs(x) for row in Y for x in row)
                assert peak<1<<108
                largest_field=max(largest_field,peak)
                return Y
            packed.append((quantize(B,-1),quantize(D,1)))
    def stack(k):
        Z=zeros(len(pool))
        for pair in reversed(packed):
            for row,src in zip(Z,pair[k]):
                for i,x in enumerate(src):row[i]=row[i]*BASE+x
        return Z
    return first,stack(0),stack(1),len(packed)


def decode(num,n):
    out=[]
    for i in range(n):
        x=(num+BASE//2)%BASE-BASE//2
        assert abs(x)<1<<135
        out.append(x)
        num=(num-x)//BASE
    assert not num
    return out


def shared(a,b):
    return {tuple(sorted(z)) for z in zip(a[1::2],a[2::2])}&{tuple(sorted(z)) for z in zip(b[1::2],b[2::2])}


def contractions(a,b,labs,common,t,store):
    ids,M,N,_=store[t]
    gone=set(u for edge in common[:t] for u in edge)
    a=tuple(x for x in a if x not in gone)
    b=tuple(x for x in b if x not in gone)
    x,y=[0],[0]
    for i,v in enumerate(a):
        if v in b:
            x+=[z+(1<<i) for z in x]
            y+=[z+(1<<b.index(v)) for z in y]
    left,right=[ids[i] for i in x],[ids[j] for j in y]
    val=sum(M[i][j] for i,j in zip(left,right))
    ds={}
    for l in labs:
        if l in gone:
            if t==len(common):
                ds[l]=0
                continue
            v=common[t][0]
        else:
            v=l
        if v in a:
            bit=1<<a.index(v)
            ds[l]=sum(N[ids[i^bit]][j] for i,j in zip(x,right))
        elif v in b:
            bit=1<<b.index(v)
            ds[l]=sum(N[i][ids[j^bit]] for i,j in zip(left,y))
        else:
            ds[l]=0
    return val,ds


def all_pairs(items):
    store=[matrices_for_t(items,t) for t in range(8)]
    best=[[None]*4 for _ in items]
    def push(i,k,x):
        if best[i][k] is None or x>best[i][k]:best[i][k]=x
    tot=nn=0
    for main,rest in graphs():
        a,b=indices(main,rest)
        same=a[0]==b[0]
        co=sorted(shared(a,b))
        h=len(co)
        names={u for pair in co for u in pair}
        labs=set(a+b)|{None}
        mat=[contractions(a,b,labs,co,t,store) for t in range(h+1)]
        tot+=1
        # h is the number of common competitor slots. j of them carry shared coins.
        for j in range(h+1):
            val=sum(comb(j,t)*mat[t][0] for t in range(j+1))
            for l in labs:
                other=l not in (a[0],b[0])
                for active in range(int(l in names and j>0)+1):
                    if l in names and j==h and not active:continue
                    rem=j-active
                    d=sum(comb(rem,t)*mat[t][1][l] for t in range(rem+1))
                    R=decode(val-d,store[0][3])
                    nn+=1
                    p=0
                    for i,(_,info,part) in enumerate(items):
                        if not part:
                            f=0 if same else info['fee']*((a[0] in b)+(b[0] in a))
                            push(i,2*int(not same)+int(other),R[p]+UNIT*f)
                            p+=1
                            continue
                        if part==(1,4,4):
                            if other:
                                u,v,w,x,y,f,g,r=info['fees']
                                sites=(l in a)+(l in b)
                                if same:
                                    push(i,0,R[p]+UNIT*x*sites)
                                    push(i,1,R[p+1]+UNIT*y*sites)
                                else:
                                    ab,ba=a[0] in b,b[0] in a
                                    push(i,2,R[p+2]+UNIT*(w*(ab+ba)+f*sites))
                                    push(i,3,R[p+3]+UNIT*(u*ab+v*ba+g*(l in a)+r*(l in b)))
                            p+=4
                            continue
                        count=3+int(part[-2]>=4)
                        if other:
                            x,y,z=info['fees']
                            if same:
                                push(i,0,R[p])
                            elif l is None:
                                push(i,1,R[p+1]+UNIT*(x*(a[0] in b)+y*(b[0] in a)))
                            r=R[p+2]+UNIT*z*((l in a)+(l in b))
                            if count==4 and same:
                                # A repeated ordinary mate in this class is always marked.
                                assert all(u==1 or u>=4 for u in part[:-1])
                                r+=R[p+3]
                            push(i,2+int(not same),r)
                        p+=count
                    assert p==len(R)
    assert (tot,nn)==(7768,279314)
    print(tot,'two-block graphs,',nn,'marked records',flush=True)
    print('largest absolute directed integer before packing',largest_field)
    return best


def verify(data, use_grid=True):
    items=[]
    seen=set()
    gridcounts=[]
    for info in data:
        grid=tuple(tuple(map(F,row)) for row in info['grid'])
        assert all(all(a<b for a,b in zip(g,g[1:])) for g in grid)
        part=tuple(info.get('part',[]))
        items.append((grid,info,part))
        if use_grid:
            if part==(1,4,4): num=duo_check(grid,info)
            elif part: num=check_marked(grid,info,part)
            else: num=check_light(grid,info)
            gridcounts.append(num)
            print(part or info['group'], num, 'grids',flush=True)
    if use_grid:
        print(len(items),'tables,',sum(gridcounts),'grid cases')
        assert len(items)==19 and sum(gridcounts)==11256375
    bounds=all_pairs(items)
    results={}
    starcount=0
    for (grid,info,part),B in zip(items,bounds):
        for p in partitions(9):
            if part:
                if part!=p:continue
                m=p[-1]
                q=9-m
                j=sum(comb(r,2) for r in p[:-1])
                mass=[comb(m,2),m*q,j,comb(q,2)-j]
                if part==(1,4,4):mass=[12,12,16,8]
            else:
                if p[-1]>3 or (p.count(3)>=2)!=(info['group']=='c'):continue
                h=sum(comb(m,2)*(m-2) for m in p)
                s=sum(comb(m,2)*(9-m) for m in p)
                mass=[h,s,2*s,252-h-3*s]
            assert p not in seen
            seen.add(p)
            evidence=defaultdict(list)
            base,k=stars(p,grid,info,evidence)
            assert sum(map(len,evidence.values()))==k
            starcount+=k
            c=(base+F(sum(x*y for x,y in zip(mass,B)),(36 if part else 252)*UNIT))/SCALE
            print('terms',json.dumps(dict(partition=p,singles=evidence,pair_units=B,
                                          counts=mass,denominator=36 if part else 252)))
            results[p]=c
            print(p,k,'stars',str(c),flush=True)
    assert starcount==909
    print(starcount,'single-block configurations')
    return results


if __name__=='__main__':
    data=json.loads((ROOT/'averagecoin.json').read_text(encoding='ascii'))
    results=verify(data)
    assert set(results)=={p for p in partitions(9) if p!=(9,)}
    worst=max(results.values())
    print('worst',max(results,key=results.get),worst)
    assert 4*worst<1
    assert worst < F(2499883,10000000)
