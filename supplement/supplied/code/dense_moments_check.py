"""
Exact check of the probabilistic core of the proof of the dense route (proposition "Dense
route", step "few pairs") on structured and random lists.

For a list of non-negative integers and a memory parameter S, the proof draws a prime p from
the first J_pr primes and a label t < R, and looks at the bin {x : g(x) = t mod p}, with size
b and collision excess Y.  With Delta = F, it claims in the few-pairs regime
(sum of (f_v - 1)^2 < F^2 / S):

    E[b] = M/R,   E[Y] = F/R,   E[Y^2] <= 2 F^2 / (S R),
    Pr[ b <= 32 M / S  and  Y >= Delta / (4R) ]  >=  S / (8R).

All expectations and the probability are computed exactly, by going through all primes and all
labels.  The lists need not satisfy the pigeonhole promise: the dense route is a statement
about integer keys.  S is limited to 64 to keep the running time small.
"""
import math, random
import numpy as np


def primes_first(k):
    m = max(30, int(k * (math.log(k + 2) + math.log(math.log(k + 3)) + 3)))
    s = np.ones(m + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(m ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    P = np.nonzero(s)[0]
    assert len(P) >= k
    return P[:k]


def subset_sums(a):
    s = np.zeros(1, dtype=np.int64)
    for x in a:
        s = np.concatenate([s, s + x])
    return s


stats = {'n': 0, 'min_good': float('inf'), 'max_m2': 0.0}


def check(a, smax=64, verbose=False):
    n = len(a)
    M = 1 << n
    vals, cnt = np.unique(subset_sums(a), return_counts=True)
    w = (cnt - 1).astype(np.int64)
    F = int(w.sum())
    C2 = int((cnt * (cnt - 1)).sum())
    if F == 0:
        return
    lam = int(sum(a)).bit_length() + 1                 # 2^lam > sum of the coefficients
    S = 2
    while S < M and S <= smax:
        Delta = F
        if M / S <= Delta < M and (C2 - F) * S < F * F:   # admissible Delta, few-pairs regime
            Jpr = 1 << (S * lam - 1).bit_length()
            P = primes_first(Jpr)
            R = 1 << (int(P[-1]) - 1).bit_length()
            bmax = 32 * M / S
            K = Delta / (4 * R)
            good = 0
            Eb = EY = EY2 = 0.0
            for p in P:
                p = int(p)
                r = vals % p
                b = np.bincount(r, weights=cnt, minlength=p)
                Y = np.bincount(r, weights=w, minlength=p)
                good += int(((b <= bmax) & (Y >= K)).sum())
                Eb += b.sum()
                EY += Y.sum()
                EY2 += float((Y ** 2).sum())
            tot = Jpr * R
            pg = good / tot
            m2 = EY2 / tot / (2.0 * F * F / (S * R))
            assert abs(Eb / tot - M / R) < 1e-9 * M and abs(EY / tot - F / R) < 1e-9 * F
            assert m2 <= 1 + 1e-12, ("second moment", a, S)
            assert pg >= S / (8.0 * R) - 1e-15, ("good trials", a, S)
            stats['n'] += 1
            stats['min_good'] = min(stats['min_good'], pg / (S / (8.0 * R)))
            stats['max_m2'] = max(stats['max_m2'], m2)
            if verbose:
                print(f"  n={n:2d} S={S:3d}: F={F}, R={R}, Pr[good]={pg:.4f} (bound {S / (8.0 * R):.5f}), "
                      f"E[Y^2] / bound = {m2:.3f}")
        S *= 2


if __name__ == '__main__':
    random.seed(1)
    families = {
        "doubled powers of two": [1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32],
        "1, 2, ..., 12": list(range(1, 13)),
        "two values": [3] * 6 + [5] * 6,
        "near-binary with extras": [1, 2, 4, 8, 16, 32, 64, 128, 256, 100, 200, 300, 77],
        "arithmetic progression": [97 * k + 13 for k in range(1, 13)],
        "tight cluster": [1000 + k for k in range(12)],
    }
    for name, a in families.items():
        print(name, a)
        check(a, verbose=True)
    for _ in range(200):
        n = random.randint(8, 13)
        typ = random.random()
        if typ < 0.3:
            a = [random.randint(1, 40) for _ in range(n)]
        elif typ < 0.6:
            a = [random.randint(1, 1 << (n // 2)) for _ in range(n)]
        elif typ < 0.8:
            a = [random.choice([3, 5, 7, 11, 13]) * random.randint(1, 6) for _ in range(n)]
        else:
            a = [max(1, (1 << i) + random.randint(-(1 << max(0, i - 2)), 3)) for i in range(n)]
        check(a)
    print(f"{stats['n']} configurations (list, S) in the few-pairs regime: all moment bounds hold;")
    print(f"smallest Pr[good] / (S/(8R)) = {stats['min_good']:.1f};  largest E[Y^2] / (2F^2/(SR)) = {stats['max_m2']:.3f}")
