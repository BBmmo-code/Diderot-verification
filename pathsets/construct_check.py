"""Recheck the fixed tree without a solver. Run python -B construct_check.py."""
from itertools import combinations
from math import comb
from random import Random

from construct_mod import layout, path


def ordinary_cut(d, missing):
    """Independent direct expansion with full prefixes and no state merging."""
    p, start, _ = layout(d)
    alive = [0]
    for i in range(1, d):
        alive = [x for v in alive for x in (2*v, 2*v + 1)
                 if start[i] + x % p[i] not in missing]
    return not alive


def check_path(m, d, answer):
    """Decode bits independently using the uncompressed integer prefix."""
    bits, labels = answer
    assert len(bits) == m - d and set(bits) <= {"0", "1"}
    assert labels[0] == m and len(labels) == len(set(labels)) == m - d + 1
    assert all(0 <= a < m for a in labels[1:])
    p, start, _ = layout(d)
    for i in range(1, d + 1):
        block = int(bits[:i], 2) % p[i]
        assert labels[i] == start[i] + block * (d if i == d else 1)
    spare = labels[d] + 1
    end = labels[d] + d
    taken = set(labels[:d+1]) | set(range(spare, end))
    ordered = [a for a in range(m) if a not in taken]
    left, right = 0, len(ordered) - 1
    for bit, output in zip(bits[d:], labels[d+1:]):
        if bit == "0":
            assert output == ordered[left]
            left += 1
        elif spare < end:
            assert output == spare
            left += 1
            spare += 1
        else:
            assert output == ordered[right]
            right -= 1
    assert left == right
    return frozenset(range(m)).difference(labels)


def check_target(m, d, missing):
    answer = path(m, d, missing=missing)
    if d <= 12:
        assert (answer is None) == ordinary_cut(d, missing)
    if answer is None:
        return False
    assert check_path(m, d, answer) == frozenset(missing)
    assert path(m, d, bits=answer[0]) == answer
    return True


def main():
    for d in range(2, 101):
        p, offsets, threshold = layout(d)
        assert threshold >= d * d
        assert all(p[i] % p[i+1] == 0 for i in range(1, d))
        for i in range(1, d + 1):
            assert p[i] % 2 == 1 and p[i] >= max(d+1, 1 << (d+1-i))
            if i < d:
                assert offsets[i+1] - offsets[i] == min(1 << i, p[i])
    print("moduli and label counts checked for 2 <= d <= 100")

    for d in range(2, 5):
        threshold = layout(d)[2]
        for m in (threshold, threshold + 2):
            kept = sum(check_target(m, d, missing)
                       for missing in combinations(range(m), d))
            assert kept == comb(m, d) - comb(m, d-2)
            print(f"all targets: d={d} m={m} reached={kept}/{comb(m,d)}")
        if d <= 3:
            m = threshold
            k = m - d
            reached = set()
            for word in range(1 << k):
                answer = path(m, d, bits=f"{word:0{k}b}")
                reached.add(check_path(m, d, answer))
            assert len(reached) == comb(m, d) - comb(m, d-2)
            print(f"all paths: d={d} m={m} paths={1 << k} distinct={len(reached)}")

    rng = Random(2795835)
    for d in (*range(5, 13), 16, 20, 24):
        p, start, threshold = layout(d)
        trials = 100 if d <= 12 else 8
        for t in range(trials):
            m = threshold + (t % 4)
            k = m - d
            bits = "".join(rng.choices("01", k=k))
            omitted = check_path(m, d, path(m, d, bits=bits))
            assert check_target(m, d, omitted)
            forced = {start[i] + ((int(bits[:i], 2) ^ 1) % p[i])
                      for i in range(1, 1 + t % d)}
            pool = sorted(set(range(m)) - forced)
            missing = forced.union(rng.sample(pool, d - len(forced)))
            check_target(m, d, missing)
            assert not check_target(m, d, set(range(d)))
        print(f"sampled: d={d} threshold={threshold} trials={trials}")


if __name__ == "__main__":
    main()
