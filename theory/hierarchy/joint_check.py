"""Independent finite check by attainable payoff coefficients, with no random sampling."""
from functools import lru_cache
from itertools import product
from collections import defaultdict

# Ordered as in AdaptiveChoice and the earlier five-plan ledger.
ABC = ((0,0,0), (0,0,2), (0,2,0), (0,2,2), (2,0,2), (2,2,0))
WIN = ("Y", "J", "J", "J", "S", "J")
BITS = (27, 29, 29, 29, 25, 29)
PLANS = ("R", "X", "Y", "J", "S")
BASE = (0, 1, 2, 3, 4)
OTHER = (0, 2, 2, 5, 4)
H, B = 24, 5


def groups():
    out = set()
    for labels in product(range(4), repeat=3):
        blocks = tuple(sorted("".join(c for c,k in zip("ABC",labels) if k == j)
                              for j in sorted(set(labels) - {0})))
        if blocks and max(map(len, blocks)) <= 2:
            out.add(blocks)
    assert len(out) == 13
    return tuple(sorted(out))


def read(w, q):
    t = dict(zip("ABC", ABC[w]))
    return tuple(t[s[-1]] - (t[s[0]] if len(s) == 2 else 0) for s in q)


def rows(archive, cap=29, pilot=()):
    return tuple((i, WIN[i]) for i in archive
                 if BITS[i] <= cap and all(read(i, q) == a for q,a in pilot))


@lru_cache(None)
def attainable(data, cash, depth, designs):
    """No utility maximisation in the recursion. Keep every attainable triple.

    Each row contributes (correct, rounds if correct else 0, money spent).
    Identical triples have identical payoff at every common duration.
    """
    by_first = {"stop "+p: {(sum(y == p for _,y in data), 0, 0)} for p in PLANS}
    for q in designs:
        fee = 2*len(q)
        if fee > cash or not depth:
            continue
        branches = defaultdict(list)
        for w,y in data:
            branches[read(w,q)].append((w,y))
        sets = []
        for child in branches.values():
            choices = attainable(tuple(child), cash-fee, depth-1, designs)
            sets.append(set().union(*choices.values()))
        triples = set()
        for children in product(*sets):
            correct, later, spent = map(sum, zip(*children))
            triples.add((correct, correct+later, fee*len(data)+spent))
        by_first["+".join(q)] = triples
    return by_first


def best(data, t, designs=groups(), cash=B):
    assert data and t > 0
    choices = attainable(data, cash, H//t, designs)
    possibilities = [(H*k - t*r + cash*len(data) - cost, name, cost)
                     for name,points in choices.items() for k,r,cost in points]
    v = max(x[0] for x in possibilities)
    return v, sorted((a, cost) for value,a,cost in possibilities if value == v)


if __name__ == "__main__":
    data = rows(BASE)
    print("Independent enumeration. Each result lists summed benefit, first design and summed spend.")
    print("Budget per case", B, "horizon", H, "population size", len(data))
    for t in range(1,H+2):
        answer = best(data,t)
        expected = ((131-7*t,[("AB",14)]) if t<3 else
                    (110,[("AB",14),("AB+C",20)]) if t==3 else
                    (125-5*t,[("AB+C",20)]) if t<6 else (97,[("stop J",0)]))
        assert answer == expected, (t,answer,expected)
        print("t", t, answer)
    assert best(rows(OTHER),4) == (115,[("BC",10)])
    assert best(rows(BASE,27),4) == (46,[("A",4),("AB",4),("BC",4),("C",4)])
    assert best(rows(BASE,pilot=((("AB",),(2,)),)),4) == (58,[("stop J",0)])
    assert not rows(BASE,pilot=((("AB",),(1,)),))
    print("alternative archive at t=4", best(rows(OTHER),4))
    print("cap 27 at t=4", best(rows(BASE,27),4))
    for tag, ds in [("one run per round",tuple(q for q in groups() if len(q)==1)),
                    ("single targets only",tuple(q for q in groups() if all(len(s)==1 for s in q)))]:
        print(tag, "at t=4", best(data,4,ds))
        assert best(data,4,ds)[0] < 105
    for b in (1,2,3,4,5,6):
        print("budget",b,"at t=4",best(data,4,cash=b))
    # Exact product of response and decision marginals. No association remains.
    null = tuple((w,y) for w,_ in data for _,y in data)
    assert best(null,1) == (485,[("stop J",0)])
    print("independent labels at t=1",best(null,1))
    print("All checks passed.")
