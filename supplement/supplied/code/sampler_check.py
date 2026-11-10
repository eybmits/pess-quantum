"""
Checks for the excess sampler over finite abelian groups (section "Vectors and groups"),
for the capped search lemma, and for the running example.

Setting: G = Z_{q_1} x ... x Z_{q_d}; ell random elements beta_j of G; M = 2^ell subsets;
f_r = number of subsets with sum r, E_r = f_r - 1.

  (a) product formula     X_k = prod_j (1 + chi_k(beta_j)) - |G| [k = 0]  equals the Fourier
                          transform of E over G
  (b) norm facts          h <= F,  ||E||_1 = F + h <= 2F,  energy >= F,
                          repeated elements carry at least half of the energy,  max |X_k| <= 2F
  (c) flag probability    p = |G| energy / (16 Gamma^2 Q') >= max(energy/(128 F^2), 1/(64 Gamma))
                          for F <= Gamma < 2F, where Q' is the least power of two >= |G|
                          (ONE frequency register in mixed radix, padded once)
  (d) packing             corollary "Equal vector sums": the packed integers sum to
                          prod (W_c + 1) - 1, and equal packed sums <=> equal vector sums
  (e) linear bins         for a prime p, a uniform matrix in Z_p^{j x d} sends two distinct keys
                          to the same value with probability p^-j
  (f) lemma "Search with a cap": for every L and every p >= 1/L^2 the two-step procedure
                          succeeds with probability at least 1/4 (before implementation error)
  (g) running example     (1+w^k)(1+w^2k)(1+w^4k)(1+w^7k) = w^7k for k != 0 mod 15
"""
import itertools, math
import numpy as np

rng = np.random.default_rng(7)


def check_fourier(qs, ell):
    d = len(qs)
    beta = np.array([[int(rng.integers(0, q)) for q in qs] for _ in range(ell)])
    f = np.zeros(qs, dtype=np.int64)
    for x in itertools.product([0, 1], repeat=ell):
        r = tuple(int(sum(x[i] * beta[i][c] for i in range(ell)) % qs[c]) for c in range(d))
        f[r] += 1
    M = 1 << ell
    G = int(np.prod(qs))
    E = f - 1
    F = M - int((f > 0).sum())
    h = G - int((f > 0).sum())
    X = np.ones(qs, dtype=complex)
    grids = np.meshgrid(*[np.arange(q) for q in qs], indexing='ij')
    for i in range(ell):
        phase = sum(grids[c] * int(beta[i][c]) / qs[c] for c in range(d))
        X *= 1 + np.exp(-2j * np.pi * phase)
    X[(0,) * d] -= G
    assert np.allclose(X, np.fft.fftn(E.astype(float)), atol=1e-6 * M), "product formula"
    En = float((E.astype(float) ** 2).sum())
    rep = float((E[E > 0].astype(float) ** 2).sum())
    assert h <= F and int(np.abs(E).sum()) == F + h <= 2 * F
    assert F >= 1 and En >= F and rep >= En / 2 - 1e-9
    assert np.abs(X).max() <= 2 * F + 1e-6
    Qp = 1 << (G - 1).bit_length()
    for Gam in {F, 2 * F - 1}:
        p = float((np.abs(X) ** 2).sum()) / (16.0 * Gam * Gam * Qp)
        assert p >= max(En / (128.0 * F * F), 1 / (64.0 * Gam)) - 1e-12, "flag probability"


def check_packing(trials=300):
    for _ in range(trials):
        m = int(rng.integers(2, 8))
        d = int(rng.integers(1, 4))
        v = rng.integers(0, 6, size=(m, d))
        Wc = v.sum(axis=0)
        Pc = np.cumprod(np.concatenate([[1], Wc[:-1] + 1]))
        a = (v * Pc).sum(axis=1)
        assert int(a.sum()) == int(np.prod(Wc + 1)) - 1
        seen = {}
        for x in itertools.product([0, 1], repeat=m):
            x = np.array(x)
            key = int((a * x).sum())
            vec = tuple((v * x[:, None]).sum(axis=0))
            assert seen.setdefault(key, vec) == vec
        assert len(set(seen.values())) == len(seen)


def check_bins(p, d, j, pairs=200, samples=4000):
    worst = 0.0
    for _ in range(pairs):
        delta = rng.integers(0, p, size=d)
        if not delta.any():
            continue
        Lam = rng.integers(0, p, size=(samples, j, d))
        hit = ((Lam @ delta) % p == 0).all(axis=1).mean()
        worst = max(worst, abs(hit - p ** (-j)))
    return worst


def check_cap():
    worst = 1.0
    for L in list(range(1, 200)) + [500, 1000, 5000]:
        ps = np.unique(np.concatenate([np.geomspace(1.0 / L ** 2, 1.0, 400), [1.0 / L ** 2, 0.75, 1.0]]))
        ps = ps[ps <= 1.0]
        theta = np.arcsin(np.sqrt(ps))
        j = np.arange(L)[:, None]
        avg = (np.sin((2 * j + 1) * theta[None, :]) ** 2).mean(axis=0)
        succ = ps + (1 - ps) * avg          # first measurement, then one amplified attempt
        worst = min(worst, float(succ.min()))
        # the bound used in the proof: p >= 3/4, or the average is at least 1/4
        assert np.all((ps >= 0.75) | (avg >= 0.25 - 1e-12))
    return worst


if __name__ == '__main__':
    cases = [([7], 3), ([15], 4), ([5, 7], 6), ([3, 3, 3], 5), ([4, 6], 5), ([11, 3], 6),
             ([8, 9], 7), ([2] * 6, 7), ([31], 5), ([13, 5], 7), ([127], 7), ([9, 7, 2], 7)]
    n = 0
    for qs, ell in cases:
        assert np.prod(qs) <= 2 ** ell
        for _ in range(50):
            check_fourier(qs, ell)
            n += 1
    print(f"(a)-(c) product formula, norm facts, flag probability: {n} random instances over {len(cases)} groups, all pass")
    check_packing()
    print("(d) packing of vector sums: 300 random instances, all pass")
    for (p, d, j) in [(3, 4, 2), (5, 3, 1), (7, 5, 2), (2, 8, 3)]:
        print(f"(e) linear bins p={p} d={d} j={j}: max |empirical - p^-j| = {check_bins(p, d, j):.4f}  (p^-j = {p ** -j:.4f})")
    print(f"(f) capped search: smallest success probability over all tested L and p >= 1/L^2: {check_cap():.4f}")
    w = np.exp(2j * np.pi / 15)
    k = np.arange(1, 15)
    lhs = (1 + w ** k) * (1 + w ** (2 * k)) * (1 + w ** (4 * k)) * (1 + w ** (7 * k))
    print(f"(g) running example: max |product - w^(7k)| = {float(np.abs(lhs - w ** (7 * k)).max()):.1e}")
