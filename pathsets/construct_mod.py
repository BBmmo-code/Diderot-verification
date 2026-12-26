"""Deterministic construction in Part I, Section 4, with the root labelled m."""
from argparse import ArgumentParser
from collections import deque
from json import dumps


def layout(d):
    """Return (moduli, first label at each depth, total labels needed)."""
    if d < 2:
        raise ValueError("the modular construction requires d >= 2")
    p = [0] * (d + 1)
    p[d] = (d + 1) | 1
    for i in range(d - 1, 0, -1):
        p[i] = p[i + 1]
        if p[i] < 1 << (d + 1 - i):
            p[i] *= 3
    offset = [0] * (d + 1)
    for i in range(1, d):
        offset[i + 1] = offset[i] + min(1 << i, p[i])
    return p, offset, offset[d] + d * p[d]


def _prefix(d, p, offset, missing):
    """One predecessor per reachable residue suffices by p[i] | p[i-1]."""
    forbidden = {(a - offset[d]) // d for a in missing if a >= offset[d]}
    parents = [{0: None}]
    for i in range(1, d + 1):
        layer = {}
        for x in parents[-1]:
            for bit in (0, 1):
                y = (2 * x + bit) % p[i]
                if (y in forbidden if i == d else offset[i] + y in missing):
                    continue
                layer.setdefault(y, (x, bit))
        if not layer:
            return None
        parents.append(layer)
    y = next(iter(parents[-1]))
    bits = []
    for i in range(d, 0, -1):
        y, bit = parents[i][y]
        bits.append(str(bit))
    return bits[::-1]


def path(m, d, *, missing=None, bits=None):
    """Route a target or evaluate a given bit string in the same fixed tree."""
    p, offset, threshold = layout(d)
    if m < threshold:
        raise ValueError(f"need m >= T_{d} = {threshold}")
    if (missing is None) == (bits is None):
        raise ValueError("supply exactly one of missing and bits")
    if missing is not None:
        missing = set(missing)
        if len(missing) != d or not all(0 <= a < m for a in missing):
            raise ValueError(f"expected {d} distinct labels from 0 to {m - 1}")
        bits = _prefix(d, p, offset, missing)
        if bits is None:
            return None
    elif len(bits) != m - d or set(bits) - {"0", "1"}:
        raise ValueError(f"expected {m - d} bits")

    labels = [m]
    residue = 0
    for i in range(1, d + 1):
        residue = (2 * residue + int(bits[i - 1])) % p[i]
        labels.append(offset[i] + residue * (d if i == d else 1))

    reserve = deque(range(labels[-1] + 1, labels[-1] + d))
    excluded = set(labels).union(reserve)
    outside = deque(x for x in range(m) if x not in excluded)
    for i in range(d, m - d):
        if missing is not None:
            bits.append("1" if outside[0] in missing else "0")
        left = outside.popleft()
        if bits[i] == "0":
            labels.append(left)
        elif reserve:
            labels.append(reserve.popleft())
        else:
            outside.appendleft(left)
            labels.append(outside.pop())
    return "".join(bits), labels


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, help="number of omitted labels")
    parser.add_argument("--m", type=int, help="number of labels excluding the root")
    request = parser.add_mutually_exclusive_group()
    request.add_argument("--missing", nargs="+", type=int, help="target omitted labels")
    request.add_argument("--bits", help="root-to-leaf path, left 0 and right 1")
    args = parser.parse_args()
    p, offset, threshold = layout(args.d)
    if args.bits is None and args.missing is None:
        print(dumps({"d": args.d, "threshold": threshold, "moduli": p[1:],
                     "first_label": offset[1:]}))
        return
    m = threshold if args.m is None else args.m
    result = path(m, args.d, missing=args.missing, bits=args.bits)
    if result is None:
        print(dumps({"m": m, "d": args.d, "reachable": False}))
        return
    bits, labels = result
    print(dumps({"m": m, "d": args.d, "reachable": True, "bits": bits,
                 "labels": labels, "missing": sorted(set(range(m)) - set(labels))}))


if __name__ == "__main__":
    main()
