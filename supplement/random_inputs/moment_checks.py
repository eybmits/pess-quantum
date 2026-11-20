"""Finite checks for the proof of the random-inputs theorem (Theorem 1.4 of the paper).

1. Counting inequalities in the proof of the moment bounds, exhaustively over all pairs
   (V_J, V_R) of subspaces of Q^4 that are spanned by 0/1 vectors:
     alpha^2 * beta^2 * m <= 2^(a+b+v+3d),   and   a+b+v-2d <= 7 outside (4,4,4,2),
   where alpha, beta count the 0/1 vectors in V_J, V_R, m is the largest number of
   patterns in V_J with prescribed first and third bit (the middle block), a, b, v are
   the dimensions of V_J, V_R, V_J+V_R and d is the rank of the two difference rows.
2. The local estimate for sums of uniform digits, d = 1 and d = 2, against exact
   probabilities computed by fast Fourier transform.

Fixed parameters, no randomness beyond a fixed seed. Exits non-zero on any failure.
"""
from fractions import Fraction
from itertools import product
import math
import sys

import numpy as np

VECS = [v for v in product((0, 1), repeat=4)]


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for col in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def spaces():
    """All subspaces of Q^4 spanned by 0/1 vectors, as (dimension, frozenset of their 0/1 vectors)."""
    found = {}
    nonzero = [v for v in VECS if any(v)]
    stack = [()]
    seen = set()
    while stack:
        basis = stack.pop()
        dim = len(basis)
        members = frozenset(v for v in VECS if rank(list(basis) + [v]) == dim) if dim else frozenset([VECS[0]])
        if members in seen:
            continue
        seen.add(members)
        found[members] = (dim, basis)
        for v in nonzero:
            if v not in members:
                stack.append(basis + (v,))
    return [(dim, basis, members) for members, (dim, basis) in found.items()]


def check_counting():
    S = spaces()
    assert sorted(set(d for d, _, _ in S)) == [0, 1, 2, 3, 4]
    delta = lambda p: (p[0] - p[1], p[2] - p[3])
    checked = worst = 0
    for a, bj, mj in S:
        for b, br, mr in S:
            if a < 2 or b < 2:
                continue
            both = list(bj) + list(br)
            v = rank(both)
            d = rank([delta(p) for p in both])
            if d == 0:
                continue
            if d == 1:
                # Both difference rows of an admissible q are non-zero, so they are equal or
                # opposite: the image of the patterns is the line spanned by (1,1) or (1,-1).
                image = [delta(p) for p in both if delta(p) != (0, 0)]
                if any(abs(e[0]) != abs(e[1]) for e in image):
                    continue
            alpha, beta = len(mj), len(mr)
            m = max(sum(1 for p in mj if (p[0], p[2]) == fixed) for fixed in product((0, 1), repeat=2))
            lhs, rhs = alpha ** 2 * beta ** 2 * m, 2 ** (a + b + v + 3 * d)
            assert lhs <= rhs, ('count', a, b, v, d, alpha, beta, m)
            assert (a, b, v, d) == (4, 4, 4, 2) or a + b + v - 2 * d <= 7, ('exponent', a, b, v, d)
            assert alpha <= 2 ** a and beta <= 2 ** b
            if d == 1:
                assert a <= 3 and b <= 3 and v <= 3 and alpha <= 6 and beta <= 6 and m <= 2
            checked += 1
            worst = max(worst, lhs / rhs)
    return len(S), checked, worst


def f(s, rho):
    s = np.asarray(s, dtype=float)
    den = rho * np.sin(np.pi * s)
    with np.errstate(divide='ignore', invalid='ignore'):
        out = np.where(np.abs(den) < 1e-12, np.cos(np.pi * (rho - 1) * np.round(s)), np.sin(np.pi * rho * s) / den)
    return out


def check_local():
    rng = np.random.default_rng(20261119)
    results = []
    # d = 1: balanced c with entries in {-1,0,1}.
    for n, rho in ((60, 64), (120, 128), (240, 256)):
        c = np.array([1] * (n // 4) + [-1] * (n // 4) + [0] * (n // 2))
        size = 1 << int(math.ceil(math.log2(2 * n * rho)))
        freq = np.fft.fftfreq(size)
        phi = np.ones(size, dtype=complex)
        for ci in c:
            if ci:
                phi *= np.exp(1j * np.pi * (rho - 1) * ci * freq) * f(ci * freq, rho)
        pmf = np.fft.fft(phi).real / size          # pmf[u mod size] = Pr[sum = u]
        G = (c ** 2).sum() / n
        formula = math.sqrt(6 / math.pi) / (rho * math.sqrt(n) * math.sqrt(G))
        for u in (0, n // 2, -(n // 2)):
            results.append(('d=1', n, rho, u, pmf[u % size] / formula))
    # d = 2: two balanced rows, nearly orthogonal.
    for n, rho in ((24, 24), (32, 32)):          # the lemma assumes rho >= n
        while True:
            cols = rng.integers(-1, 2, size=(n, 2))
            cols[-1] = -cols[:-1].sum(axis=0)
            if np.abs(cols[-1]).max() <= 1:
                break
        size = 1 << int(math.ceil(math.log2(2 * n * rho)))
        fr = np.fft.fftfreq(size)
        v1, v2 = np.meshgrid(fr, fr, indexing='ij')
        phi = np.ones((size, size), dtype=complex)
        for c1, c2 in cols:
            s = c1 * v1 + c2 * v2
            if c1 or c2:
                phi *= np.exp(1j * np.pi * (rho - 1) * s) * f(s, rho)
        pmf = np.fft.fft2(phi).real / size ** 2
        G = cols.T @ cols / n
        formula = (6 / math.pi) / (rho ** 2 * n * math.sqrt(np.linalg.det(G)))
        for u in ((0, 0), (n // 8, -(n // 8))):
            results.append(('d=2', n, rho, u, pmf[u[0] % size, u[1] % size] / formula))
    return results


def main():
    n_spaces, checked, worst = check_counting()
    print(f'counting: {n_spaces} subspaces spanned by 0/1 vectors, {checked} pairs with a,b >= 2 and d >= 1 checked; '
          f'largest ratio count bound / 2^(a+b+v+3d) = {worst:.4f}')
    ok = True
    ratios = check_local()
    for kind, n, rho, u, ratio in ratios:
        print(f'local estimate {kind}: n={n}, rho={rho}, u={u}: exact / formula = {ratio:.4f}')
    last1 = [r[4] for r in ratios if r[0] == 'd=1' and r[1] == 240]
    last2 = [r[4] for r in ratios if r[0] == 'd=2' and r[1] == 32]
    if not all(abs(r - 1) < 0.02 for r in last1) or not all(abs(r - 1) < 0.08 for r in last2):
        ok = False
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
