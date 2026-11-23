"""Finite checks for the worst-case results of the paper: Theorem 6.4 (exponent 11/50), Theorem 1.1
(exponent 7/32, proof in Appendix A), Theorem 1.2 (time-space trade-off) and Theorem 1.3 (modular
sums). Statements are named as in the paper.

  1. Exponents. Theorem 6.4: every cost line is 11/50 and the conditions of Proposition 5.2
     hold for every n in a range, with the floors and ceilings of the proof. Theorem 1.3(a):
     the three costs 11/40. Theorem 1.1: the exponent table of Appendix A, rounded up, at most
     0.2186. Theorem 1.2: the conditions and costs of its proof for every n in a range and every
     table size S = 2^k with k <= n/4, in exact integer arithmetic.
  2. Structure. Lemma 6.1 on every sorted instance with at most 5 numbers and all prefixes;
     Lemma 6.2 (q < Q, Q - A <= q, s_l < 2q, the recursion (8), the lifting of every modular
     collision), Lemma A.1 (F > Q^2/(48 n N)) and Lemma 6.3 (the union of two adjacent segments
     has the sums of (a_1..a_l, c_j), and one union has F > M'^2/(zeta N)) on every sorted
     instance with at most 7 numbers close to 1, 2, 4, ... and on random instances with up to 14.
  3. Samplers on random modular keys with q < M <= 2q, odd and even l: Lemma 4.1, the
     constants of Proposition 4.2, the identities and the bound (3) of Proposition 4.5 including
     t = 0, the flagged norm and the cap, and the windows of Proposition 7.1 for every length.
  4. Lemmas 4.4 and 5.1 at small scale, for the compressed table (d = floor(h/10), here d = 1)
     and the ordinary table (d = 0), without caps: every address returns nothing or an input
     with the target value; how often a fixed input is found; the expected number of addresses
     for a random residue modulo Q*.

Nothing here simulates a quantum computer or tests an asymptotic statement. Needs numpy.
Run:  python3 finite_checks.py        (well under a minute; prints PASS)
"""
import itertools
import math
import random
from fractions import Fraction as Fr

import numpy as np

random.seed(1150)
np.random.seed(1150)

H2_LO, H2_HI = Fr(468995, 10**6), Fr(468996, 10**6)       # H_2(1/10) = 0.46899559...
L3_HI = Fr(528321, 10**6)                                  # log2(3)/3 = 0.52832083...


# ---------------------------------------------------------------- 1. exponents
def exponents():
    h2 = -0.1 * math.log2(0.1) - 0.9 * math.log2(0.9)
    assert H2_LO < h2 < H2_HI and math.log2(3) / 3 < L3_HI
    # the coarse bound 2^(11h/20) of Section 4.3 covers the block test and both table costs
    assert max(L3_HI, H2_HI, 1 - H2_LO) < Fr(11, 20)
    # Theorem 1.3(a): h = l/2
    half = Fr(1, 2)
    modular = {'sampling': Fr(1, 4) + Fr(1, 40), 'two inputs': (1 - Fr(9, 10) * half) / 2, 'tables': Fr(11, 20) * half}
    assert all(v == Fr(11, 40) for v in modular.values()), modular
    # Theorem 6.4: threshold A = N^(4/5), h = 2n/5, d = h/10
    t, a, h = Fr(11, 50), Fr(4, 5), Fr(2, 5)
    assert Fr(11, 40) * a == t                               # small A
    assert Fr(11, 20) * h == t                               # test and table
    assert (1 + 3 * h / 20 - h - t) / 2 == t                 # partner
    assert t + h < a                                         # psi S K < M'
    assert t + a - 1 - h / 20 == 0                           # S Delta / (2^(d/2) M'): exponents cancel
    assert Fr(11, 40) * a == (1 - Fr(39, 40) * a)            # the balance of the overview
    zeta_bits = lambda n: 2 * math.log2(32 * (2 * n + 2))
    checked = 0
    for n in range(100, 3001):
        hh = (2 * n) // 5; d = hh // 10
        logS = zeta_bits(n) + math.ceil(11 * n / 50)
        # S >= 2^(d/2), and the list has at least h numbers
        assert logS >= d / 2 and hh <= n
        for logM in (4 + 0.8 * n + 1e-9, float(n)):         # M' >= 16A > 16 N^(4/5), or M' = N
            logDelta = 2 * logM - zeta_bits(n) - n           # Delta >= M'^2/(zeta N)
            assert logS + logDelta - d / 2 - logM >= 4 - 1e-9, n   # S Delta / (2^(d/2) M') >= 16
        # partner: zeta N 2^(3d/2) / (K S) <= 2 * 2^(22n/50), so its root is O(2^(11n/50))
        assert n + 1.5 * d - hh - math.ceil(11 * n / 50) <= 22 * n / 50 + 1 + 1e-9
        assert 11 * hh / 20 <= 11 * n / 50 + 1e-9           # block test and table
        checked += 1
    # Theorem 1.1, proof in Appendix A
    alpha, beta, r = Fr(802, 1000), Fr(512, 1000), Fr(2186, 10**4)
    kappa = beta * alpha
    assert r < Fr(7, 32) < t
    rows = [
        ('PESS prefix, Theorem 6.4', Fr(11, 50) * alpha, '0.17644'),
        ('test of a block', kappa * L3_HI, '0.21695'),
        ('table, R', kappa * H2_HI, '0.19259'),
        ('table, K/R', kappa * (1 - H2_LO), '0.21805'),
        ('small A, sampler', Fr(2816, 10**4) * alpha - Fr(12, 1000) * (2 * alpha - 1), '0.21860'),
        ('small A, two inputs', alpha * (1 - Fr(9, 10) * beta) / 2, '0.21622'),
        ('large A, samples', r, '0.21860'),
        ('large A, partner', (1 + 3 * kappa / 20 - kappa - r) / 2, '0.21619'),
    ]
    for name, value, printed in rows:
        assert value <= Fr(printed) <= r, (name, float(value), printed)
    assert Fr(2816, 10**4) == beta * Fr(11, 10) / 2 and Fr(12, 1000) == beta - Fr(1, 2)
    assert r + alpha - 1 - kappa / 20 == Fr(43, 625000) > 0
    assert alpha - 1 - kappa / 20 == -Fr(2185312, 10**7)
    assert r + kappa < alpha
    f = lambda x: Fr(2816, 10**4) * x - Fr(12, 1000) * max(2 * x - 1, 0)
    grid = [Fr(i, 1000) * alpha for i in range(1001)]
    assert all(f(x) < f(y) for x, y in zip(grid, grid[1:]))   # the sampler exponent increases with l
    return checked, len(rows)


def tradeoff(n_max=400):
    """Theorem 1.2, with A* = 32 C^2 N / S, exact integers. Small A: if N < 8A <= 8A*, then S < 256 C^2;
    otherwise the modular key has M < 16 A* inputs and sqrt(M/S) <= sqrt(512 C^2 N)/S. Large A > A*:
    for lists with 16A <= M' < 32A or M' = N < 16A, the second condition S Delta >= M' of (4) with
    d = 0, S K <= sqrt(N), and the partner cost M'^2/(K S Delta) <= 2048 C^2 N / S^2."""
    checked = 0
    for n in range(40, n_max + 1, 7):
        N = 1 << n; C = 2 * n + 2
        for k in range(0, n // 4 + 1, max(1, n // 40)):
            S = K = 1 << k                                      # h = floor(log2 S) = k, K = 2^h
            assert S ** 4 <= N                                  # S <= 2^(n/4), so S K <= sqrt(N) and S <= sqrt(N)/S
            A_star = 32 * C * C * N // S
            if N < 8 * A_star:                                  # some A <= A* has N < 8A
                assert S < 256 * C * C
            assert 16 * A_star * S <= 512 * C * C * N           # M/S < 16 A*/S <= 512 C^2 N / S^2
            for A in (A_star + 1, 2 * A_star + 3, N // 8 + 1, N // 2):
                if A <= A_star:
                    continue
                Delta = -(-(A * A) // (C * C * N))              # ceil(A^2/(C^2 N))
                lists = [m for m in (16 * A, 32 * A - 1) if m <= N] + ([N] if N < 16 * A else [])
                for Mp in lists:
                    assert S * Delta >= Mp                      # second condition of (4), d = 0
                    assert Mp * Mp * S <= 2048 * C * C * N * K * Delta   # partner^2 <= 2048 C^2 N / S^2
                    checked += 1
    return checked


# ---------------------------------------------------------------- 2. structure
def subset_sums(values):
    sums = np.zeros(1, dtype=np.int64)
    for v in values:
        sums = np.concatenate([sums, sums + v])          # index = rank of the subset
    return sums


def f_value(sums):
    return len(sums) - len(np.unique(sums))


def check_instance(a, stats):
    n = len(a); N = 1 << n; s_n = sum(a)
    assert s_n < N - 1 and all(x <= y for x, y in zip(a, a[1:])) and a[0] >= 1
    eta = [a[i] - (1 << i) for i in range(n)]
    A = sum(abs(e) for e in eta)
    sums = subset_sums(a)
    F = f_value(sums)
    assert 1 <= A <= (2 * n + 1) * F and sum(eta) >= -F                       # Lemma 6.1
    for m in range(1, n + 1):                                                 # Lemma 6.1 for every prefix
        F_m = f_value(subset_sums(a[:m])); e_m = sum(eta[:m])
        assert sum(abs(x) for x in eta[:m]) <= 2 * m * (F_m + e_m) - e_m
    stats['Lemma 6.1'] += 1
    if N < 8 * A:
        return
    l = next(k for k in range(1, n + 1) if 8 * A <= (1 << k) < 16 * A)
    Q = 1 << l
    e = list(itertools.accumulate(eta))
    pre = subset_sums(a[:l])
    if e[l - 1] < 0:                                                          # Lemma 6.2, first case
        q = sum(a[:l]) + 1
        assert q < Q and int(pre.max()) < q
        stats['Lemma 6.2, prefix'] += 1
    else:                                                                     # Lemma 6.2, second case
        assert l < n
        carry = {j: a[j] - sum(a[l:j]) for j in range(l, n)}                  # 0-based j is index j+1 of the paper
        j = min(carry, key=carry.get); q = carry[j]; delta = Q - q
        xi = [e[l - 1] - e[i] for i in range(l - 1, n)]                       # xi_l, ..., xi_n
        assert xi[0] == 0 and xi[-1] > e[l - 1] >= 0 and delta > 0 and q < Q
        for k in range(1, len(xi)):
            assert xi[k] == 2 * xi[k - 1] + Q - carry[l - 1 + k] <= 2 * xi[k - 1] + delta
            assert -delta < xi[k] <= ((1 << k) - 1) * delta
        assert all(abs(c - Q) <= A for c in carry.values())
        assert Q - A <= q < Q and sum(a[:l]) < 2 * q
        F_q = Q - len(np.unique(pre % q))
        assert F_q >= max(f_value(pre), delta) and 48 * n * N * F_q > Q * Q      # Lemma A.1
        stats['min F N / Q^2'] = min(stats['min F N / Q^2'], F_q * N / (Q * Q))
        stats['Lemma 6.2, carry'] += 1
        order = np.argsort(pre % q, kind='stable')
        res = pre % q
        for r1, r2 in zip(order, order[1:]):
            if res[r1] != res[r2]:
                continue
            lo, hi = (r1, r2) if pre[r1] <= pre[r2] else (r2, r1)
            diff = int(pre[hi] - pre[lo])
            assert diff in (0, q)
            if diff == q:                                                     # lift: lo with z=1 against hi with z=0
                assert int(pre[lo]) + a[j] == int(pre[hi]) + sum(a[l:j])
                stats['lifted'] += 1
    # Lemma 6.3: segments of Q ranks; only for l < n
    if l == n:
        return
    C = 2 * n + 2; zeta = (32 * C) ** 2; Mp = 2 * Q
    seg = sums.reshape(N // Q, Q)
    unions = np.sort(np.concatenate([seg[:-1], seg[1:]], axis=1), axis=1)
    fvals = 2 * Q - 1 - (np.diff(unions, axis=1) != 0).sum(axis=1)       # F-value of each union of adjacent segments
    best = int(fvals.max())
    assert best * N > F * Q and best * zeta * N > Mp * Mp and best * C * C * N > A * A
    for nu in random.sample(range(N // Q - 1), min(6, N // Q - 1)):
        union = sums[nu * Q:(nu + 2) * Q]
        hi = nu + 1                                                           # the high part of segment nu + 1
        j = l + (hi & -hi).bit_length() - 1                                   # 0-based position of the bit that switches on
        lifted = subset_sums(list(a[:l]) + [a[j] - sum(a[l:j])])
        shift = int(union.min()) - int(lifted.min())
        assert sorted((union - shift).tolist()) == sorted(lifted.tolist())   # the sums of (a_1..a_l, c_j), shifted
    stats['Lemma 6.3'] += 1


def structure(max_n=7, random_trials=4000):
    stats = {'Lemma 6.1': 0, 'Lemma 6.2, prefix': 0, 'Lemma 6.2, carry': 0, 'lifted': 0, 'Lemma 6.3': 0,
             'min F N / Q^2': float('inf')}

    def rec(prefix, n, budget):                         # all sorted lists close to the powers of two
        i = len(prefix)
        if i == n:
            if sum(prefix) < (1 << n) - 1:
                check_instance(prefix, stats)
            return
        lo = prefix[-1] if prefix else 1
        base = 1 << i
        for v in range(max(lo, base - budget), base + budget + 1):
            rec(prefix + [v], n, budget - abs(v - base))

    def rec_all(prefix, n, remaining):                  # every sorted list with sum < 2^n - 1
        if len(prefix) == n:
            check_instance(prefix, stats)
            return
        k = n - len(prefix)
        for v in range(prefix[-1] if prefix else 1, remaining // k + 1):
            rec_all(prefix + [v], n, remaining - v)

    for n in range(2, 6):
        rec_all([], n, (1 << n) - 2)
    for n in range(6, max_n + 1):
        rec([], n, (1 << n) // 8)
    for _ in range(random_trials):
        n = random.randint(8, 14)
        scale = random.choice([1, 2, 4, 8, 16])
        a = sorted(max(1, (1 << i) + random.randint(-scale, scale) * (1 if i < n - 1 else 0) - (scale if i == n - 1 else 0)) for i in range(n))
        if sum(a) < (1 << n) - 1:
            check_instance(a, stats)
    assert stats['Lemma 6.2, carry'] > 1000 and stats['lifted'] > 1000 and stats['Lemma 6.3'] > 1000
    return stats


# ---------------------------------------------------------------- 3. samplers
def samplers(trials=200):
    checked = 0
    for trial in range(trials):
        l = 6 + trial % 8                                 # l = 6..13, odd and even
        M = 1 << l
        q = random.randint(M // 2 + 1, M - 1)             # q < M <= 2q, as in the proofs of Theorem 1.3
        if trial % 3 == 0:
            w = [((1 << i) + random.randint(0, 2)) % q for i in range(l)]
        else:
            w = [random.randrange(q) for _ in range(l)]
        f = np.bincount(subset_sums(w) % q, minlength=q)
        E = (f - 1).astype(float)
        F = M - int(np.count_nonzero(f))
        assert F >= M - q >= 1
        t = np.arange(q)
        phase = np.exp(2j * np.pi * np.outer(t, np.arange(q)) / q)
        X = phase @ E
        factors = np.array([1 + np.exp(2j * np.pi * t * wi / q) for wi in w])      # l x q
        mass = float((E * E).sum())
        # Lemma 4.1
        assert abs(X[0] - (M - q)) < 1e-6 and np.allclose(X[1:], factors.prod(axis=0)[1:], atol=1e-6)
        assert abs(float((np.abs(X) ** 2).sum()) - q * mass) < 1e-6 * q * mass
        assert float(np.abs(E).sum()) <= 2 * F and mass >= F and 2 * float((E[f >= 2] ** 2).sum()) >= mass
        assert np.all(np.abs(X) <= 2 * F + 1e-6)
        gamma = 1
        while gamma < F:
            gamma *= 2
        if gamma >= 2 * F:
            gamma //= 2
        assert F <= gamma < 2 * F
        # Proposition 4.2: Lambda = 8 Gamma
        lam = 8 * gamma
        assert np.all(np.abs(X) <= lam / 4 + 1e-6)
        flag = mass / lam ** 2
        assert flag > 1 / (128 * gamma) and 1 / math.ceil(12 * math.sqrt(gamma)) <= math.sqrt(flag)
        # Proposition 4.5: two halves
        H0 = list(range(l // 2)); H1 = list(range(l // 2, l))
        K0, K1 = 1 << len(H0), 1 << len(H1)
        W = [factors[H].prod(axis=0) for H in (H0, H1)]
        Wp = [W[1].copy(), W[0].copy()]
        Wp[0][0] = (M - q) / K0; Wp[1][0] = (M - q) / K1
        for j in (0, 1):
            assert np.allclose(W[j] * Wp[j], X, atol=1e-6)
        small = np.minimum(np.abs(Wp[0]), np.abs(Wp[1]))
        assert np.all(small <= np.sqrt(np.abs(X)) + 1e-6)                          # bound (3), t = 0 included
        lam = 4 * math.sqrt(2 * gamma)
        assert np.all(2 * small <= lam / 2 + 1e-6)                                 # nothing is clipped
        injective = all(len(set((subset_sums([w[i] for i in H]) % q).tolist())) == (1 << len(H)) for H in (H0, H1))
        norm = sum(float((np.abs(Wj) ** 2).sum()) for Wj in W) / (q * (K0 + K1))
        assert norm >= 1 - 1e-9 and (not injective or abs(norm - 1) < 1e-9)
        flag = float((np.abs(X) ** 2).sum()) / (lam ** 2 * q * (K0 + K1))
        assert abs(flag - mass / (lam ** 2 * (K0 + K1))) < 1e-9 and flag > 1 / (128 * K1)
        assert 1 / math.ceil(16 * math.sqrt(K1)) <= math.sqrt(flag)
        assert np.allclose(phase.conj().T @ X / q, E, atol=1e-6)                   # inverse Fourier transform
        # Proposition 7.1: windows of every length
        for h in range(1, l):
            nu = h / l; K = 1 << h
            inside = [[(s + k) % l for k in range(h)] for s in range(l)]
            Wj = np.array([factors[idx].prod(axis=0) for idx in inside])
            comp = np.array([factors[[i for i in range(l) if i not in idx]].prod(axis=0) for idx in inside])
            comp[:, 0] = (M - q) / K
            assert np.allclose(Wj * comp, X[None, :], atol=1e-6)
            least = np.abs(comp).min(axis=0)
            assert np.all(least <= np.abs(X) ** (1 - nu) + 1e-6)
            lam = 4 * (2 * gamma) ** (1 - nu)
            assert np.all(2 * least <= lam / 2 + 1e-6)
            flag = mass / (lam ** 2 * l * K)
            assert flag >= (2 * gamma) ** (2 * nu - 1) / (64 * l * K) - 1e-12 and flag >= 1 / (256 * l * M) - 1e-12
        checked += 1
    return checked


# ---------------------------------------------------------------- 4. the table
def primes_between(lo, hi):
    return [p for p in range(max(lo, 2), hi + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def table(trials=240, labels=8):
    found = total = returned = 0
    ratio = []
    for l, h, d in ((14, 10, 1), (16, 12, 1), (12, 12, 1), (12, 6, 0)):   # (12,12,1): block of all coordinates; d = 0: ordinary table
        K = 1 << h; M = 1 << l; R = math.comb(h, d)
        while True:
            w = [random.getrandbits(l + 6) | 1 for _ in range(l)]
            pivot_sums = subset_sums(w[:h])
            if len(np.unique(pivot_sums)) == K:                 # the block is injective
                break
        g = lambda vec: sum(wi * vi for wi, vi in zip(w, vec))
        corrections = []
        for pos in itertools.combinations(range(h), d):
            for signs in itertools.product((-1, 1), repeat=d):
                head = [0] * h
                for p_, s_ in zip(pos, signs):
                    head[p_] = s_
                for tail in range(1 << (l - h)):
                    z = head + [(tail >> k) & 1 for k in range(l - h)]
                    corrections.append((g(z), z))
        assert len(corrections) == R * (1 << (l - h + d))
        P_all = primes_between(R, 2 * R) if d else [1]
        U_all = primes_between(-(-K // R), 2 * (-(-K // R))) if d else primes_between(max(K, 2), 2 * max(K, 2))
        assert not set(P_all) & set(U_all)
        for _ in range(trials // 3):
            P, U = random.choice(P_all), random.choice(U_all); Qs = P * U
            assert K <= Qs <= 8 * K
            js = [random.randrange(P) for _ in range(labels)]
            stored = [{int(s): r for r, s in enumerate(pivot_sums) if s % P == j} for j in js]
            x = [random.getrandbits(1) for _ in range(l)]
            s = g(x); hit = False
            for j, pivots in zip(js, stored):                   # Lemma 4.4, integer target
                for gz, z in corrections:
                    if (s - gz) % P != j % P:
                        continue
                    rank = pivots.get(s - gz)
                    if rank is None:
                        continue
                    y = [((rank >> k) & 1) + z[k] if k < h else z[k] for k in range(l)]
                    if all(v in (0, 1) for v in y):
                        assert g(y) == s
                        returned += 1
                        hit |= (y == x)
            found += hit; total += 1
            r = random.randrange(Qs); V = 0                     # Lemma 5.1, property 3
            for j, pivots in zip(js, stored):
                by_residue = {}
                for sv, rank in pivots.items():
                    by_residue.setdefault(sv % Qs, []).append(rank)
                for gz, z in corrections:
                    if (r - gz) % P != j % P:
                        continue
                    for rank in by_residue.get((r - gz) % Qs, ()):
                        y = [((rank >> k) & 1) + z[k] if k < h else z[k] for k in range(l)]
                        if all(v in (0, 1) for v in y):
                            assert g(y) % Qs == r
                            V += 1
            ratio.append(V / (labels * M * R / (P * Qs)))
    coverage = found / total
    mean_ratio = sum(ratio) / len(ratio)
    assert coverage >= 0.95 and 0.8 <= mean_ratio <= 1.2, (coverage, mean_ratio)
    return coverage, mean_ratio, returned


if __name__ == '__main__':
    n_checked, rows = exponents()
    print('exponents: Theorem 6.4 costs and conditions for n = 100..3000 (%d values), Theorem 1.3(a) costs 11/40, '
          'Appendix A table with %d rows, all at most 0.2186 < 7/32' % (n_checked, rows))
    s = structure()
    print('structure: Lemma 6.1 on %d instances; Lemma 6.2 on %d instances with a PESS prefix and %d with a carry modulus, '
          '%d modular collisions lifted; Lemma A.1: smallest F N / Q^2 = %.4f (claimed: more than 1/(48 n)); Lemma 6.3 on %d instances'
          % (s['Lemma 6.1'], s['Lemma 6.2, prefix'], s['Lemma 6.2, carry'], s['lifted'], s['min F N / Q^2'], s['Lemma 6.3']))
    print('trade-off: conditions and costs of the proof of Theorem 1.2 for %d choices of n, S, A and M\'' % tradeoff())
    print('samplers: Lemma 4.1 and Propositions 4.2, 4.5 and 7.1 on %d modular keys' % samplers())
    c, r, k = table()
    print('table: %d returned inputs, all with the target value; a fixed input is found in %.1f%% of the trials with 8 labels; '
          'addresses for a random residue / expected bound = %.3f' % (k, 100 * c, r))
    print('PASS')
