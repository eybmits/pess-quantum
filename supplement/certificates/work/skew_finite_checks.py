"""Finite exact checks of identities used by the analytic skew-shell proof."""

from fractions import Fraction
from itertools import product
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def check_noise():
    count = 0
    for m in range(1, 13):
        for h in range(1, m + 1):
            for degree in range(m + 1):
                for rho in [Fraction(0), Fraction(2, 5), Fraction(5, 6), Fraction(1)]:
                    moment = sum(choose(degree, j) * choose(m - degree, h - j)
                                 * rho ** (2*j) for j in range(h + 1)) / comb(m, h)
                    bound = ((m - h + h*rho**2) / m) ** degree
                    assert moment <= bound
                    count += 1
    return count


def check_support_intersections():
    checked = 0
    for n in range(2, 7):
        words = list(product((-1, 0, 1), repeat=n))
        by_weight = {}
        for word in words:
            by_weight.setdefault(sum(a != 0 for a in word), []).append(word)
        for w, directions in by_weight.items():
            for i, e in enumerate(directions):
                for f in directions[i+1:]:
                    if any(a*b == -1 for a, b in zip(e, f)):
                        continue
                    diff = tuple(a-b for a, b in zip(e, f))
                    assert all(abs(a) <= 1 for a in diff)
                    union = sum(bool(a or b) for a, b in zip(e, f))
                    assert 2*union == 2*w + sum(a != 0 for a in diff)
                    checked += 1
    return checked


def check_sign_filter():
    checked = 0
    for s in range(1, 26):
        positive = s // 2
        for k in range(s + 1):
            for positive_misses in range(k + 1):
                left = comb(s, k) * choose(k, positive_misses) * choose(s-k, positive-positive_misses)
                right = comb(s, positive) * choose(positive, positive_misses) * choose(s-positive, k-positive_misses)
                assert left == right
                checked += 1
    return checked


if __name__ == "__main__":
    print("Noise multiplier bounds:", check_noise())
    print("Compatible pairs of equal-support directions:", check_support_intersections())
    print("Sign-filter counting identities:", check_sign_filter())
