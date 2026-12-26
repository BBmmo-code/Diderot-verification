"""Validate the six certificates, their prefix counts and one Hall extension.
Run with ordinary Python 3 (standard library only, assertions enabled).
"""
from collections import Counter, deque
from itertools import combinations
import json
from math import comb
from pathlib import Path


def read_tree(m, d):
    filename = Path(__file__).with_name(f"seed4_{m}_{d}.json")
    return json.loads(filename.read_text(encoding="utf-8"))


def inspect(tree, m, d):
    """Read each path independently, from the leaf up to the fixed root."""
    k = m - d
    assert len(tree) == (2 << k) - 1
    assert type(tree[0]) is int and tree[0] == m
    assert all(type(x) is int and 0 <= x < m for x in tree[1:])
    outputs = []
    for pos in range(1 << k, 2 << k):
        available = (1 << m) - 1
        while pos > 1:
            bit = 1 << tree[pos - 1]
            assert available & bit, "label repeated on the path"
            available ^= bit
            pos //= 2
        assert available.bit_count() == d
        outputs.append(available)
    return outputs


def accessible(tree, m, d, j):
    """Enumerate all j-subsets avoided by some path of length d-1."""
    paths = [0]
    for level in range(1, d):
        paths = [paths[i // 2] | (1 << tree[(1 << level) - 1 + i])
                 for i in range(1 << level)]
    for labels in combinations(range(m), j):
        subset = sum(1 << label for label in labels)
        if any(path & subset == 0 for path in paths):
            yield subset


def hall_extend(tree, m, d, outputs):
    """Match reachable (d-1)-sets to old d-sets by augmenting paths."""
    allowed = set(outputs)
    left, right = {}, {}
    for start in accessible(tree, m, d, d - 1):
        queue = deque([start])
        parent = {}
        while queue:
            e = queue.popleft()
            for x in range(m):
                target = e | (1 << x)
                if target not in allowed or target in parent:
                    continue
                parent[target] = e
                if target not in right:
                    break
                queue.append(right[target])
            else:
                continue
            break
        else:
            raise AssertionError("Hall extension failed")
        while target is not None:
            e = parent[target]
            right[target] = e
            target, left[e] = left.get(e), target
    assert len(left) == len(right)
    children = []
    for old in outputs:
        e = right.pop(old, None)
        second = m if e is None else (old ^ e).bit_length() - 1
        children.extend((m, second))
    assert not right
    return [m + 1] + tree[1:] + children


def verify(d, b):
    for m in (b - 1, b):
        tree = read_tree(m, d)
        outputs = inspect(tree, m, d)
        counts = Counter(outputs)
        print(f"m={m}, d={d}, distinct={len(counts)}, "
              f"multiplicities={dict(sorted(Counter(counts.values()).items()))}")
        if m == b - 1:
            assert len(counts) == 1 << (m - d)
    if d == 4:
        assert len(set(tree[1:15])) == 14
    failed = []
    for j in range(d + 1):
        reached = set(accessible(tree, b, d, j))
        failed.append(comb(b, j) - len(reached))
        assert failed[-1] == (comb(b, j - 2) if j >= 2 else 0)
    assert reached == counts.keys()
    print("  prefix failure counts:", failed)
    assert b >= 3 * d - 2
    extended = hall_extend(tree, b, d, outputs)
    more = set(inspect(extended, b + 1, d))
    assert len(more) == comb(b + 1, d) - comb(b + 1, d - 2)
    assert more == set(accessible(extended, b + 1, d, d))
    print(f"  Hall extension m={b+1}, distinct={len(more)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    for d, b in [(4, 14), (5, 18), (6, 23)]:
        verify(d, b)
