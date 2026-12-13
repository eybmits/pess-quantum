"""Finite row, label, type-filter and exact-root tests for Appendix F.
Use small moduli and plant some labels to exercise the success branch.
The direct oracle enumerates the Cartesian product after the first label.
"""

from functools import lru_cache
from collections import Counter
from itertools import product, combinations
from random import Random
from math import prod
from rates import J2, J4, Z, R


def labels(p, j, rng):
    a = [rng.randrange(p) for _ in range(j - 1)]
    return a + [(-sum(a)) % p]


def masks(n):
    k = (n * Z.numerator + Z.denominator - 1) // Z.denominator
    for r in range(k + 1):
        for positions in combinations(range(n), r):
            for vals in product((-1, 1), repeat=r):
                m = dict(zip(positions, vals))
                yield tuple(m.get(i, 0) for i in range(n))


def dot(w, x):
    return sum(a * b for a, b in zip(w, x))


@lru_cache(None)
def Hpass(n, counts, cap):
    # Compare n^n / prod_i(c_i^c_i) <= 2^(n*cap/R) by integers.
    # Reduce the exponent denominator first.
    from math import gcd

    a = cap * n
    g = gcd(a, R)
    return (n**n) ** (R // g) <= (prod(c**c for c in counts) ** (R // g)) << (a // g)


def keep(X):
    if len(X) not in (2, 4):
        return True
    counts = tuple(sorted(Counter(zip(*X)).values()))
    return Hpass(len(X[0]), counts, J2 if len(X) == 2 else J4)


def tree(w, ps, labs, counters):
    n = len(w)
    s = n // 2
    P = [(dot(w[:s], u), u) for u in masks(s)]
    Q = [(dot(w[s:], v), v) for v in masks(n - s)]
    L = []
    for t in labs[0]:
        rows = [(a + b, (u + v,)) for a, u in P for b, v in Q if (a + b) % ps[0] == t]
        L.append(rows)
    first = [set(X[0] for _, X in row) for row in L]
    for p, lab in zip(ps[1:] + (0,), labs[1:] + [[0]]):
        out = []
        for i, t in enumerate(lab):
            by = {}
            for a, X in L[2 * i]:
                by.setdefault(a % p if p else a, []).append((a, X))
            block = []
            for b, Y in L[2 * i + 1]:
                for a, X in by.get((t - b) % p if p else -b, []):
                    if keep(X + Y):
                        block.append((a + b, X + Y))
                    else:
                        counters["rejected " + str(len(X + Y))] += 1
            out.append(block)
        L = out
    assert len(set(L[0])) == len(L[0])
    return first, {X for a, X in L[0] if a == 0}


def direct(w, ps, labs):
    n = len(w)
    s = n // 2
    # In the tested sizes the two halves each have cap one.
    assert 0 < Z * s <= 1 and 0 < Z * (n - s) <= 1
    base = []
    for i, j, u, v in product(range(s + 1), range(s, n + 1), (-1, 1), (-1, 1)):
        if (i == s and u < 0) or (j == n and v < 0):
            continue
        row = tuple(
            u if pos == i and i < s else v if pos == j else 0 for pos in range(n)
        )
        base.append((dot(w, row), row))
    assert len(base) == len(set(base)) == (2 * s + 1) * (2 * (n - s) + 1)
    L = [[pair for pair in base if pair[0] % ps[0] == t] for t in labs[0]]
    first = [set(x for _, x in row) for row in L]
    size = prod(map(len, L))
    assert size <= 500000
    hits = set()
    for raw in product(*L):
        sums = [v for v, x in raw]
        if sum(sums):
            continue
        if any(
            sum(sums[i * d : (i + 1) * d]) % p != t
            for d, p, lab in zip((2, 4, 8), ps[1:], labs[1:])
            for i, t in enumerate(lab)
        ):
            continue
        X = tuple(x for v, x in raw)
        if all(keep(X[i : i + d]) for d in (2, 4) for i in range(0, 16, d)):
            hits.add(X)
    return first, hits, size


def fourth_filter():
    # A deterministic high-precision type with row frequencies under the caps.
    # Both child pairs pass while the combined 4-tuple fails.
    m = 150000
    from fractions import Fraction

    rate = Fraction(5958, 100000)

    def weight(x):
        return rate / 2 if x else 1 - rate

    C = {
        c: round(m * prod(weight(x) for x in c)) for c in product((-1, 0, 1), repeat=4)
    }
    C[0, 0, 0, 0] += m - sum(C.values())
    X = tuple(tuple(c[i] for c in C for _ in range(C[c])) * 2 for i in range(4))
    assert all(len(v) == 2 * m and sum(map(abs, v[:m])) < m * Z for v in X)
    assert keep(X[:2]) and keep(X[2:]) and not keep(X)
    print("separate 4-row fixture passed, length", 2 * m)


def main():
    fourth_filter()
    rng = Random(620031)
    results = Counter()
    for n in (10, 16, 18):
        w = [1, 2, 3] + rng.sample(range(4, 70), n - 3)
        assert sum(w) < 2**n - 1
        for ps in [
            (149, 1, 1, 1),
            (163, 3, 5, 7),
            (211, 2, 7, 3),
            (139, 1, 1, 1),
            (151, 1, 1, 1),
        ]:
            for case in range(6):
                v = [0] * 16
                if case == 0:
                    v[0], v[4], v[8] = 1, 2, -3
                if case == 1:
                    v[0], v[4], v[8] = 1, 1, -2
                if case == 2:
                    v[0], v[12] = 2, -2
                if case == 3:
                    v[0], v[1], v[4] = 1, 2, -3
                if case == 4:
                    v[0], v[1], v[2], v[3] = w[3], w[n // 2], -w[3], -w[n // 2]
                labs = [
                    [sum(v[i : i + d]) % p for i in range(0, 16, d)]
                    for p, d in zip(ps, (1, 2, 4, 8))
                ]
                if case == 5:
                    labs = [labels(p, k, rng) for p, k in zip(ps, (16, 8, 4, 2))]
                    # Only randomize half of the 16 row labels to bound the direct oracle.
                    labs[0] = labels(ps[0], 8, rng) + [0] * 8
                first, hits, N = direct(w, ps, labs)
                leaves, got = tree(w, ps, labs, results)
                assert first == leaves and hits == got
                results["instances"] += 1
                results["assignments after row labels"] += N
                for X in hits:
                    d = list(map(sum, zip(*X)))
                    assert dot(w, d) == 0
                    if not any(d):
                        results["zero"] += 1
                    elif max(map(abs, d)) > 1:
                        results["nonternary"] += 1
                    else:
                        results["valid"] += 1
                        a = [w[i] for i, v in enumerate(d) if v == 1]
                        b = [w[i] for i, v in enumerate(d) if v == -1]
                        assert a and b and sum(a) == sum(b)
    assert all(results[k] > 0 for k in ("zero", "nonternary", "valid", "rejected 2"))
    for k in sorted(results):
        print(k, results[k])


if __name__ == "__main__":
    main()
