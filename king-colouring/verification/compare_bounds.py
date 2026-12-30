"""Reconcile the two output files and rebuild the worked example for (2,2,5).

Run after both verification routes, passing a directory holding their text
outputs. Only this comparison step reads the saved numerical answers.
"""
import sys
import json
import ast
from pathlib import Path
from fractions import Fraction
from math import ceil
from direct_means import single, parts, DATA


def bounds(file):
    result = {}
    for line in file.read_text(encoding='utf-8-sig').splitlines():
        if not (line.startswith('(') and '/' in line):
            continue
        key = ast.literal_eval(line[:line.index(')')+1])
        assert key not in result
        result[key] = Fraction(line.split()[-1])
    assert sorted(result) == parts()
    return result


if __name__ == '__main__':
    source = Path(sys.argv[1])
    a = bounds(source/'averagecoin.txt')
    b = bounds(source/'direct_means.txt')
    p = (2, 2, 5)
    assert max(a, key=a.get) == max(b, key=b.get) == p
    for key in sorted(a):
        assert a[key] <= b[key] < Fraction(2499883, 10**7)
        assert b[key]-a[key] < Fraction(1, 2*10**9)
        print(''.join(map(str, key)), 'Walsh ceiling in 1e-7 units', ceil(a[key]*10**7))
    print('29 bounds agree within 5e-10.')
    index, = [i for i, row in enumerate(DATA) if tuple(row.get('part', ())) == p]
    data = json.loads((source/'direct_pairs.txt').read_text(encoding='utf-8-sig').splitlines()[-1])
    scores = data[index]
    first = (4*single(index, p, 2)[0] + 5*single(index, p, 5)[0])/9
    second = Fraction(sum(k*v for k, v in zip((10, 20, 2, 4), scores)), 36*2**31)
    print('Direct calculation for', p)
    print('Singles', first)
    print('Pairs', second)
    print('Combined', (first+second)/10**9)
    assert (first+second)/10**9 == b[p]
    print('Finer bound', a[p])
    assert 1/(1-4*a[p]) < 21342
    print('Trial bound', 1/(1-4*a[p]))
