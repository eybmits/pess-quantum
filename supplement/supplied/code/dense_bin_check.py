"""
Two checks for the dense route (proposition "Dense route") on random dense instances.

(1) Collision search in a residue bin really costs about sqrt(N)/p:
    for random inputs with sum about N/2 we take a random residue bin modulo a prime p,
    measure its size b and the number U of its elements that share their sum with another
    element, and report the Grover cost  b / sqrt(s * U)  with s = p stored samples,
    normalised by sqrt(N)/p.  A value of order 1 for all p shows that the analysis
    S + sqrt(N)/S has no hidden slack on these instances.

(2) The moment bounds in the proof of the dense route, computed exactly over all primes of
    the set P and all labels:  E[b] = M/R,  E[Y] = F/R  and  E[Y^2] <= 2F^2/(S R)  in the
    few-pairs regime.
"""
import math, sys
import numpy as np

rng = np.random.default_rng(5)

def primes_upto(m):
    s = np.ones(m + 1, dtype=bool); s[:2] = False
    for i in range(2, int(m ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]

def all_sums(w):
    s = np.zeros(1, dtype=np.int64)
    for x in w: s = np.concatenate([s, s + x])
    return s

def run(n, trials=20):
    N = 1 << n
    B = int(N / n)                      # W ~ N/2
    out = {}
    for _ in range(trials):
        w = rng.integers(1, B + 1, size=n).astype(np.int64)
        if w.sum() >= N - 1: continue
        s = all_sums(w)
        vals, cnt = np.unique(s, return_counts=True)
        F = N - len(vals)
        multi = dict(zip(vals.tolist(), cnt.tolist()))
        for e in range(2, n // 2 + 1):
            p = int(primes_upto(2 ** (e + 1))[-1])
            t = int(rng.integers(0, p))
            inbin = s[s % p == t]
            b = len(inbin)
            if b == 0: continue
            v2, c2 = np.unique(inbin, return_counts=True)
            U = int(c2[c2 >= 2].sum()); Y = int((c2 - 1).sum())
            smp = p
            cost = b / math.sqrt(smp * U) if U > 0 else float('inf')
            out.setdefault(e, []).append((b * p / N, Y * p / F, cost / (math.sqrt(N) / p)))
    print(f"n={n}  (N=2^{n}, weights uniform in [1, N/n])")
    print(f"  {'p':>8} {'b*p/N':>8} {'Y*p/F':>8} {'Grover cost / (sqrt(N)/p)':>28}")
    for e in sorted(out):
        a = np.array(out[e]); a = a[np.isfinite(a[:, 2])]
        print(f"  {'~2^'+str(e+1):>8} {a[:,0].mean():>8.2f} {a[:,1].mean():>8.2f} {np.median(a[:,2]):>28.2f}")

def moments(n, S):
    """Exact expectations over all primes of the list and all labels (no sampling noise)."""
    N = 1 << n; B = int(N / n)
    w = rng.integers(1, B + 1, size=n).astype(np.int64)
    while w.sum() >= N - 1: w = rng.integers(1, B + 1, size=n).astype(np.int64)
    s = all_sums(w)
    vals, cnt = np.unique(s, return_counts=True)
    wv = (cnt - 1).astype(float); F = int(wv.sum()); C2 = int((cnt * (cnt - 1)).sum())
    lam = n + int(math.log2(n)) + 2                 # 2^lam > sum of the input
    J = 1 << int(math.ceil(math.log2(S * lam)))     # number of primes: least power of two >= S*lam
    P = primes_upto(60 * J)[:J]; assert len(P) == J
    R = 1 << int(math.ceil(math.log2(int(P[-1]))))
    Eb = EY = EY2 = 0.0
    for p in P:
        r = vals % int(p)
        Eb += float(cnt.sum())
        Yp = np.bincount(r, weights=wv, minlength=int(p))
        EY += Yp.sum(); EY2 += float((Yp ** 2).sum())
    Eb /= J * R; EY /= J * R; EY2 /= J * R
    print(f"n={n} S={S}: F={F}, sum w^2 = C2-F = {C2-F}, F^2/S = {F*F/S:.0f} (few-pairs regime: {C2-F < F*F/S}); {J} primes, R={R}")
    print(f"   E[b] R/M = {Eb*R/N:.3f}   E[Y] R/F = {EY*R/F:.3f}   E[Y^2] / (2F^2/(S R)) = {EY2 / (2.0*F*F/(S*R)):.3f}  (the proof needs <= 1)")

if __name__ == '__main__':
    run(20); run(22)
    moments(18, 16); moments(20, 32); moments(20, 128); moments(20, 512)
