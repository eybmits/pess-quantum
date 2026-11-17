"""Exact checks of the finite facts used for random inputs (notes/random-inputs: second moment, balanced pairs).

Exact rational arithmetic throughout. Checks:
  * the subspaces of Q^4 spanned by 0/1 patterns (117, by dimension 1, 15, 55, 45, 1);
  * the key inequality of the second-moment proof, alpha^2 beta^2 gamma / 2 <= 2^(d_L+ + d_R + d_V + 3 d_delta), for every
    pair of such subspaces whose two difference rows are non-zero (13,066 pairs; the 10,002
    pairs with d_L+, d_R >= 2 are the ones the proof needs);
  * the two six-pattern hyperplanes used when d_delta = 1;
  * for k = 2 (n = 10): 48,620 balanced pairs with x_T = z and 30,024 admissible ones.
Exits with an assertion error on any mismatch.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb

PATTERNS = list(product((0, 1), repeat=4))


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def boolean_subspaces():
    """Map each Boolean-spanned subspace (as its set of 0/1 points) to its dimension."""
    spaces = {}
    for size in range(5):
        for gens in combinations(PATTERNS, size):
            g = [list(w) for w in gens]
            base = rank(g) if g else 0
            points = frozenset(w for w in PATTERNS
                               if (rank(g + [list(w)]) == base if g else not any(w)))
            spaces.setdefault(points, base)
    return spaces


def basis(points):
    b = []
    for w in sorted(points):
        if rank(b + [list(w)]) > len(b):
            b.append(list(w))
    return b


def check_subspaces():
    spaces = boolean_subspaces()
    dims = [0] * 5
    for d in spaces.values():
        dims[d] += 1
    assert len(spaces) == 117 and dims == [1, 15, 55, 45, 1], (len(spaces), dims)
    pairs = {'all': [0, 0, 0], 'needed': [0, 0, 0]}
    for VL, dl in spaces.items():
        for VR, dr in spaces.items():
            gens = basis(VL) + basis(VR)
            if not gens or all(w[0] == w[1] for w in gens) or all(w[2] == w[3] for w in gens):
                continue
            dv = rank(gens)
            dd = rank([[w[0] - w[1], w[2] - w[3]] for w in gens])
            gamma = sum(1 for w in VL if w[0] == w[2])
            ok = Fraction(len(VL) ** 2 * len(VR) ** 2 * gamma, 2) <= 2 ** (dl + dr + dv + 3 * dd)
            for key in ('all', 'needed') if dl >= 2 and dr >= 2 else ('all',):
                pairs[key][0] += 1
                pairs[key][dd] += 1
                assert ok, (sorted(VL), sorted(VR))
    assert pairs['all'] == [13066, 288, 12778], pairs
    assert pairs['needed'] == [10002, 96, 9906], pairs
    return pairs


def check_hyperplanes():
    hp = [w for w in PATTERNS if w[0] - w[1] == w[2] - w[3]]
    hm = [w for w in PATTERNS if w[0] - w[1] == -(w[2] - w[3])]
    assert len(hp) == len(hm) == 6
    assert sum(w[0] == w[2] for w in hp) == 4 and sum(w[0] == w[2] for w in hm) == 2


def check_balanced(k=2):
    n = 5 * k
    L, R, T = range(0, 2 * k), range(2 * k, 4 * k), range(4 * k, n)
    Lp = list(L) + list(T)
    z = tuple(1 if j < k // 2 else 0 for j in range(k))
    part = lambda x, idx: tuple(x >> i & 1 for i in idx)
    balanced = admissible = 0
    for x in range(1 << n):
        if part(x, T) != z:
            continue
        wx = bin(x).count('1')
        for y in range(1 << n):
            if bin(y).count('1') != wx:
                continue
            balanced += 1
            xR, yR, yLp = part(x, R), part(y, R), part(y, Lp)
            if part(y, T) != z and any(yLp) and any(xR) and any(yR) and xR != yR:
                admissible += 1
    assert balanced == comb(9 * k, 9 * k // 2) == 48620, balanced
    assert admissible == 30024, admissible
    return balanced, admissible


if __name__ == '__main__':
    pairs = check_subspaces()
    check_hyperplanes()
    balanced, admissible = check_balanced()
    print('subspaces 117 (dims 1, 15, 55, 45, 1); the key second-moment inequality holds on',
          pairs['all'][0], 'pairs (d=1:', pairs['all'][1], ', d=2:', pairs['all'][2], ');',
          pairs['needed'][0], 'with d_L+, d_R >= 2')
    print('hyperplanes: 6 and 6 patterns, 4 and 2 with pi_1 = pi_3')
    print('k=2: balanced pairs', balanced, ', admissible', admissible)
    print('PASS')
