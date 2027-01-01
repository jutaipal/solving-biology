"""Exhaustive flat partition search on complete binary truth tables of 1–8 axes.

Table position x is an input word. Axis i is bit i, low bit first.
Groups are nonempty disjoint subsets. Every other axis addresses the
shared table directly. Only literal labels, never code, are transmitted.
"""
import argparse
import itertools
import json
import random
from functools import lru_cache


def layouts(n):
    """Introduce a fresh group only after all earlier groups, avoiding aliases."""
    def extend(i, groups):
        if i == n:
            yield groups
            return
        yield from extend(i + 1, groups)  # direct input
        for j, mask in enumerate(groups):
            yield from extend(i + 1, groups[:j] + (mask | (1 << i),) + groups[j + 1:])
        yield from extend(i + 1, groups + (1 << i,))
    return extend(0, ())


@lru_cache(None)
def words(mask):
    return tuple(x for x in range(mask + 1) if x & mask == x)


def summarize(table, mask):
    rows = []
    labels = []
    for x in words(mask):
        row = tuple(table[x | y] for y in words((len(table) - 1) ^ mask))
        if row not in rows:
            rows.append(row)
        labels.append(rows.index(row))
    return len(rows), labels


def addresses(n, groups, entries):
    """Each complete packed address has a representative input word."""
    factors = []
    for mask in groups:
        r, labels = entries[mask]
        factors.append([words(mask)[labels.index(i)] for i in range(r)])
    factors.append(words(((1 << n) - 1) ^ sum(groups)))
    for values in itertools.product(*factors):
        yield sum(values)


def pack(table, n, groups, entries):
    if not groups:
        return '0' + table
    parts = ['1']

    def put(value, width):
        assert 0 <= value < (1 << width)
        if width:
            parts.append(format(value, f'0{width}b'))

    for i in range(n):
        put(next((j for j, m in enumerate(groups, 1) if m & (1 << i)), 0), n.bit_length())
    for m in groups:
        r, labels = entries[m]
        put(r - 1, m.bit_count())
        for a in labels:
            put(a, (r - 1).bit_length())
    parts.extend(table[x] for x in addresses(n, groups, entries))
    return ''.join(parts)


def unpack(bits, n):
    """Decoder receives only a message, the number of axes and the public format."""
    stream = iter(bits)

    def take(k):
        return int(''.join(next(stream) for _ in range(k)), 2) if k else 0

    if not take(1):
        assert len(bits) == 1 + (1 << n)
        return bits[1:]
    ids = [take(n.bit_length()) for _ in range(n)]
    groups = [sum(1 << i for i, v in enumerate(ids) if v == j)
              for j in range(1, max(ids) + 1)]
    assert groups and all(groups)
    assert list(dict.fromkeys(j for j in ids if j)) == list(range(1, len(groups) + 1))
    banks = []
    for mask in groups:
        r = 1 + take(mask.bit_count())
        labels = {x: take((r - 1).bit_length()) for x in words(mask)}
        assert max(labels.values()) < r
        banks.append((mask, r, labels))
    direct = ((1 << n) - 1) ^ sum(groups)
    raw = {x: j for j, x in enumerate(words(direct))}
    cells = ''.join(stream)
    count = len(raw)
    for _, r, _ in banks:
        count *= r
    assert len(cells) == count
    result = []
    for x in range(1 << n):
        z = 0
        for mask, r, labels in banks:
            z = z * r + labels[x & mask]
        result.append(cells[z * len(raw) + raw[x & direct]])
    return ''.join(result)


def search(table, max_reads=9):
    n = len(table).bit_length() - 1
    if not (1 <= n <= 8 and len(table) == 1 << n and set(table) <= set('01')):
        raise ValueError('Supply 2^n binary entries for 1 to 8 axes')
    if not 1 <= max_reads <= 9:
        raise ValueError('Expected a read limit in 1..9')
    entries = {m: summarize(table, m) for m in range(1, 1 << n)} if max_reads > 1 else {}
    payload = {m: m.bit_count() + len(a)*(r - 1).bit_length()
               for m, (r, a) in entries.items()}
    scores = []
    for groups in layouts(n):
        if len(groups) + 1 > max_reads:
            continue
        size = 1 + (n * n.bit_length() if groups else 0)
        s = 1 << (n - sum(groups).bit_count())
        for m in groups:
            size += payload[m]
            s *= entries[m][0]
        scores.append((size + s, groups))
    scores.sort()
    optimum = scores[0][0]
    wins = [groups for score, groups in scores if score == optimum]
    for groups in wins:
        data = pack(table, n, groups, entries)
        assert len(data) == optimum and unpack(data, n) == table
    return dict(input=table, max_reads=max_reads, evaluated=len(scores),
                best_by_number_of_groups=[min(v for v, g in scores if len(g) == k)
                                          for k in range(min(max_reads, n+1))],
                bits=optimum, next_layout_bits=scores[1][0] if len(scores) > 1 else None,
                winners=[[[i for i in range(n) if m & (1 << i)] for m in group] for group in wins],
                counts=[[entries[m][0] for m in group] for group in wins],
                message=pack(table, n, wins[0], entries))


def synthetic(seed, masks):
    """Generate independent test fixtures. Only the final bit string enters search."""
    rng = random.Random(seed)
    labels = {}
    for mask in masks:
        vals = [0, 1] * (len(words(mask)) // 2)
        rng.shuffle(vals)
        labels[mask] = dict(zip(words(mask), vals))
    direct = 255 ^ sum(masks)
    answers = {(x, params): rng.choice('01') for x in words(direct)
               for params in itertools.product([0, 1], repeat=len(masks))}
    return ''.join(answers[x & direct, tuple(labels[m][x & m] for m in masks)]
                   for x in range(256))


def audit():
    for n in range(1, 9):
        ps = list(layouts(n))
        assert len(ps) == len(set(ps)) == [2, 5, 15, 52, 203, 877, 4140, 21147][n-1]
    # Round-trip every candidate on every two-axis truth table.
    for v in range(16):
        f = format(v, '04b')
        entries = {m: summarize(f, m) for m in range(1, 4)}
        for g in layouts(2):
            assert unpack(pack(f, 2, g, entries), 2) == f
    one = synthetic(8021, [0b10100101])
    two = synthetic(8022, [0b00100101, 0b10010010])
    parity = ''.join(str(x.bit_count() % 2) for x in range(256))
    records = dict(single=search(one), double=search(two),
                   double_two_reads=search(two, 2), symmetry=search(parity))
    for seed in range(9101, 9120):
        y = list(one)
        random.Random(seed).shuffle(y)
        records[f'permutation_{seed}'] = search(''.join(y))
    return records


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table')
    parser.add_argument('--max-reads', type=int, default=9)
    args = parser.parse_args()
    if args.table is not None:
        print(json.dumps(search(args.table, args.max_reads), indent=2, sort_keys=True))
    else:
        if args.max_reads != 9:
            parser.error('--max-reads requires --table')
        records = audit()
        lines = [json.dumps(k) + ': ' + json.dumps(v, separators=(',', ':'), sort_keys=True)
                 for k, v in records.items()]
        print('{\n' + ',\n'.join(lines) + '\n}')
