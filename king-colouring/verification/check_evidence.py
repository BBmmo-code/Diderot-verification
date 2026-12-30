"""Check the published arithmetic and graph witnesses from the raw logs.

This is a fast audit of supplied results. It does not by itself establish
that no configuration is omitted. For that use the enumeration programs.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit('Use assertions for verification.')


def read(file):
    return file.read_text(encoding='utf-8-sig').splitlines()


def verify_prices(folder):
    totals = {}
    terms = {}
    for line in read(folder/'averagecoin.txt'):
        if line.startswith('terms '):
            raw = json.loads(line[6:])
            p = tuple(raw['partition'])
            assert p not in terms
            terms[p] = raw
        elif ' stars ' in line:
            prefix, score = line.split(' stars ')
            labels, n = prefix.rsplit(' ', 1)
            totals[literal_eval(labels)] = (int(n), F(score))
        elif line.startswith('largest absolute '):
            assert 0 < int(line.split()[-1]) < 2**108
    assert len(terms) == 29 and terms.keys() == totals.keys()
    tables = json.loads((Path(__file__).parent/'averagecoin.json').read_text('ascii'))
    direct = read(folder/'direct_pairs.txt')
    assert 0 < int(direct[-2].split()[-1]) < 2**33
    maxima = json.loads(direct[-1])
    values = {literal_eval(row.rsplit(' ',1)[0]):F(row.rsplit(' ',1)[1])
              for row in read(folder/'direct_means.txt') if row.startswith('(')}
    assert len(tables) == len(maxima) == 19 and values.keys() == totals.keys()
    checked = 0
    for p, raw in terms.items():
        n, score = totals[p]
        scores = {int(w):list(map(F,items)) for w,items in raw['singles'].items()}
        assert set(scores) == set(p)
        assert sum(map(len,scores.values())) == n
        checked += n
        first = sum(w*max(scores[w]) for w in p)/9
        weights = raw['counts']
        assert len(weights) == len(raw['pair_units']) == 4
        assert sum(weights) == (48 if p==(1,4,4) else raw['denominator'])
        second = F(sum(w*v for w,v in zip(weights,raw['pair_units'])),
                   raw['denominator']*2**60)
        assert (first+second)/10**9 == score
        i, = [i for i,t in enumerate(tables) if tuple(t.get('part', ())) == p
              or (p[-1]<4 and t.get('group')==('c' if p.count(3)>1 else 'b'))]
        direct_sum = sum(w*v for w,v in zip(weights,maxima[i]) if w)
        alternative = F(direct_sum,raw['denominator']*2**31)
        assert (first+alternative)/10**9 == values[p]
        assert score <= values[p] < F(2499883,10000000)
    assert checked == 909
    slack = [F(line.split()[-1]) for line in read(folder/'direct_grids.txt')
             if line.startswith('table ')]
    assert len(slack)==19 and min(slack)>=0
    trials = [json.loads(line[6:]) for line in read(folder/'averagecoin_test.txt')
              if line.startswith('check ')]
    assert len(trials)==73
    for t in trials:
        assert 0<=F(t['upper'])-F(t['exact'])<F(1,10**10)
    print('All 29 pairs of aggregate bounds, 909 singles, 19 minima and 73 sample comparisons checked.')


def verify_witnesses(file):
    # One bit for each of the 2^16 sign assignments. Build independent
    # bit planes for individual edges, then exact incident-degree masks.
    full = (1 << (1<<16)) - 1
    yes = []
    for e in range(16):
        step = 1 << e
        yes.append((full//((1<<step)+1)) << step)
    total = bad = tables = empty = 0
    families = Counter()
    unique = set()
    for line in read(file):
        row = json.loads(line)
        edges = tuple(map(tuple,row['edges']))
        assert len(set(edges))==16 and len(edges)==16 and edges not in unique
        unique.add(edges)
        assert all(0<=i<j<9 for i,j in edges)
        for n in range(2,9):
            for vertices in combinations(range(9),n):
                assert sum(i in vertices and j in vertices for i,j in edges)<=2*n-3
        d = [sum(i in edge for edge in edges) for i in range(9)]
        assert d==row['degrees']
        h = row['labels']
        families[tuple(sorted(h))]+=1
        offsets = list(map(tuple,row['bad_offsets']))
        assert len(offsets)==len(set(offsets))
        forb = {sum(x*y for x,y in zip(h,a)) for a in offsets}
        assert sorted(forb)==row['forbidden'] and len(forb)<=9
        masks = []
        for i in range(9):
            counts = [full]
            for k,edge in enumerate(edges):
                if i not in edge:
                    continue
                on = yes[k]
                counts = [(a & (full ^ on)) | (b & on)
                          for a,b in zip(counts+[0],[0]+counts)]
            assert sum(counts)==full
            masks.append({a:sum(m for j,m in enumerate(counts) if abs(a+2*j-d[i])!=1)
                          for a in range(d[i]-9,10-d[i],2)})
        for a in offsets:
            assert len(a)==9
            candidates = full
            for m,x in zip(masks,a):
                candidates &= m[x]
            assert not candidates
        total += prod(10-v for v in d)
        bad += len(offsets)
        tables += row['table_pairs']
        empty += not offsets
    assert (len(unique),total,bad,tables,empty)==(1075,19347824636,33716,278326155,35)
    assert families=={(1,1,1,1,2,2,3,3,4):1072,(0,1,1,1,1,2,2,3,3):2,(0,2,2,2,2,3,3,3,3):1}
    print('1075 graph records checked. Every one of the 33716 listed bad offsets fails all 65536 sign assignments.')


if __name__ == '__main__':
    directory = Path(sys.argv[1])
    verify_witnesses(directory/'nine_witnesses.jsonl')
    verify_prices(directory)
