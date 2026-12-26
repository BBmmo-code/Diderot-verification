"""Finite consistency checks specific to WreathBounds, with no third-party imports."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check import check_kernel, check_witnesses, check_lamps


def check_moments():
    x = F(1, 16)
    series = x / (1-x)**2 - x
    assert series / 16 < F(1, 1000)
    assert F(1, 64) - F(1, 1000) > F(1, 70)
    assert F(1, 70) - F(1, 200) > F(1, 120)
    # No rounding required when Q is a multiple of 600*s.
    for s in range(1, 201):
        for per_block in (1, 2, 17, 151):
            q = 600*s*per_block
            assert F(q, 200) == 3*s*per_block
    # On three leaves enumerate every binary trial: three private atoms
    # and four shared atoms indexed by subsets of size at least two.
    groups = [(0,), (1,), (2,), (0,1), (1,2), (0,2), (0,1,2)]
    probs = [F(1,16)]*3 + [F(1,100000)]*4
    # 1/2 in place of exp(-1) gives an exact rational test of the loss bound.
    paired = F(0)
    actual = F(0)
    for bits in product((0,1), repeat=len(groups)):
        prob = F(1)
        for b,p in zip(bits,probs):
            prob *= p if b else 1-p
        private = sum(bits[:3])
        loss = sum(b*len(g) for b,g in zip(bits[3:],groups[3:]))
        hits = sum(bits[i] and not any(b and i in g for b,g in zip(bits[3:],groups[3:]))
                   for i in range(3))
        assert hits >= private-loss
        actual += prob*F(1,2)**hits
        paired += prob*F(1,2)**(private-loss)
    factored = F(1)
    for i,(p,g) in enumerate(zip(probs,groups)):
        factored *= 1-p+p*(F(1,2) if i<3 else 2**len(g))
    assert actual <= paired == factored


def check_tree_bands():
    # Reduced words on two generators and their inverses, to depth 5.
    nodes = [()]
    for k in range(5):
        nodes += [u+(c,) for u in nodes if len(u)==k for c in (1,2,-1,-2)
                  if not u or u[-1] != -c]
    assert len(nodes) == 485
    examined = 0
    for i,u in enumerate(nodes):
        for v in nodes[:i+1]:
            common = 0
            for a,b in zip(u,v):
                if a != b:
                    break
                common += 1
            d = len(u)+len(v)-2*common
            for s in range(1,7):
                if d > s or (len(u)//s-len(v)//s)%2:
                    continue
                assert len(u)//s == len(v)//s
                depth = max(0,(len(u)//s-1)*s)
                assert u[:depth] == v[:depth] and d <= 4*s
                examined += 1
    return examined


def check_fold():
    rng = Random(190208561)
    # Test all possible forbidden blocks in a small system, including wrap-around.
    for s in range(1,9):
        blocks = 3*s+1
        mod = 2*s*blocks
        for block in range(blocks):
            start = 2*s*(block+1)-2*mod
            allowed = range(start, start+mod-2*s)
            assert all((x%mod)//(2*s) != block for x in allowed)
            expanded = range(start-s, start+mod-s)
            assert len({x%mod for x in expanded}) == len(expanded) == mod
            assert allowed[-1]+s < allowed[0]+mod
    # In the system with the manuscript constants include collisions between
    # changing sites inside the enlarged box and stationary sites outside it.
    for s in range(1,13):
        blocks = 600*s
        mod = 2*s*blocks
        interval = range(-s,2*s)
        for _ in range(25):
            old = [rng.randrange(-3*mod,3*mod) for _ in interval]
            forbidden = {(x%mod)//(2*s) for x in old}
            block = next(i for i in range(3*s+1) if i not in forbidden)
            base = (block+1)*2*s
            starts = [base+((x-base)//mod)*mod for x in old]
            assert all(a<=x<a+mod-2*s for x,a in zip(old,starts))
            def project(site):
                j,values = site
                return j,tuple(x%mod for x in values)
            f,g = {},{}
            for _ in range(28):
                j = rng.choice(interval)
                val = tuple(lo+rng.randrange(-s,mod-s) for lo in starts)
                h = j,val
                h2 = j,(val[0]+mod,)+val[1:]
                assert h != h2 and project(h) == project(h2)
                f[h],g[h] = rng.randint(-8,8),rng.randint(-8,8)
                f[h2] = g[h2] = rng.randint(-8,8)
            agg = defaultdict(int)
            for h in f:
                agg[project(h)] += f[h]-g[h]
            assert sum(map(abs,agg.values())) == sum(abs(f[h]-g[h]) for h in f)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_kernel()
    check_witnesses()
    check_lamps()
    check_moments()
    count = check_tree_bands()
    check_fold()
    print("Old tests passed. New checks passed: 128 trial outcomes,",
          count, "tree transitions, 300 folding tests, and integer constants.")
