"""Finite checks for the proof of the theorem with exponent 7/32 and for the elementary
structural lemma. Statements are named, not numbered.

  1. The exponents in the proof of the theorem, and the exponents for the modular problem.
  2. The elementary lemma A <= (2n+1)F on every sorted instance with at most 5 numbers, and
     the lemma "Reduction for small A, with many collisions" on every sorted instance with at
     most 7 numbers to which it applies (N >= 16A); both also on random instances with up to
     14 numbers. For the second lemma: the recurrence for xi_i, delta > 0, Q - A <= q < Q,
     W_l < 2q, F > Q^2/(48 n N) for the modular key, and the lifting of collisions.
  3. The identities in the proof of the proposition "Modular keys" on random modular keys:
     the product formula, W_j * complement = X_t, the geometric-mean bound, the norm of the
     prepared state, the flag probability, and the inverse Fourier transform.
  4. The lemma "Table with representations" at small scale, without caps: every address
     returns nothing or an input with the target key value; how often a fixed input is found;
     the expected number of addresses for a random residue.

Nothing here simulates a quantum computer or tests an asymptotic statement. Needs numpy.
Run:  python3 finite_checks.py        (a few seconds; prints PASS)
"""
import itertools
import math
import random
from fractions import Fraction as Fr

import numpy as np

random.seed(732)
np.random.seed(732)


# ---------------------------------------------------------------- 1. exponents
def exponents():
    alpha, beta, t = Fr(802, 1000), Fr(512, 1000), Fr(2186, 10**4)     # t: the exponent that the proof gives
    assert t < Fr(7, 32)
    kappa = beta * alpha
    h2 = -0.1 * math.log2(0.1) - 0.9 * math.log2(0.9)          # H_2(1/10) = 0.46899559...
    h2_lo, h2_hi = Fr(468995, 10**6), Fr(468996, 10**6)
    assert h2_lo < h2 < h2_hi
    l3_hi = Fr(528321, 10**6)                                   # log2(3)/3 = 0.52832083...
    assert math.log2(3) / 3 < l3_hi
    rows = [
        ('small A, PESS prefix', alpha / 4, '0.20050'),
        ('relations', kappa * l3_hi, '0.21695'),
        ('tables, R', kappa * h2_hi, '0.19259'),
        ('tables, K/R', kappa * (1 - h2_lo), '0.21805'),
        ('small A, sampler', Fr(2816, 10**4) * alpha - Fr(12, 1000) * (2 * alpha - 1), '0.21860'),
        ('small A, two inputs', alpha * (1 - Fr(9, 10) * beta) / 2, '0.21622'),
        ('large A, samples', t, '0.21860'),
        ('large A, partner', (1 + 3 * kappa / 20 - kappa - t) / 2, '0.21619'),
    ]
    for name, value, printed in rows:
        assert value <= Fr(printed) <= t, (name, float(value), printed)
    assert Fr(2816, 10**4) == beta * Fr(11, 10) / 2 and Fr(12, 1000) == beta - Fr(1, 2)
    assert t + alpha - 1 - kappa / 20 == Fr(43, 625000) > 0         # second condition of the proposition
    assert alpha - 1 - kappa / 20 == -Fr(2185312, 10**7)
    assert t + kappa < alpha                                          # first condition
    # the sampler exponent increases with the size of the prefix
    f = lambda a: Fr(2816, 10**4) * a - Fr(12, 1000) * max(2 * a - 1, 0)
    grid = [Fr(i, 1000) * alpha for i in range(1001)]
    assert all(f(x) < f(y) for x, y in zip(grid, grid[1:]))
    # modular problem, window of half the positions
    half = Fr(1, 2)
    modular = [half * l3_hi, half * h2_hi, half * (1 - h2_lo), half * Fr(11, 10) / 2, (1 - half + half / 10) / 2]
    assert max(modular) == Fr(11, 40) and modular[0] < Fr(265, 1000) and modular[1] < Fr(235, 1000) and modular[2] < Fr(266, 1000)
    return len(rows)


# ---------------------------------------------------------------- 2. the two lemmas on structure
def subset_sums(values):
    sums = np.zeros(1, dtype=np.int64)
    for v in values:
        sums = np.concatenate([sums, sums + v])          # index = rank of the subset
    return sums


def check_instance(a, stats):
    n = len(a); N = 1 << n; W = sum(a)
    assert W < N - 1 and all(x <= y for x, y in zip(a, a[1:])) and a[0] >= 1
    eta = [a[i] - (1 << i) for i in range(n)]
    A = sum(abs(e) for e in eta)
    F = N - len(np.unique(subset_sums(a)))
    assert 1 <= A <= (2 * n + 1) * F and all(e < F for e in eta) and sum(eta) >= -F     # elementary lemma
    for m in range(1, n + 1):                             # the same lemma for every prefix, without the promise
        F_m = (1 << m) - len(np.unique(subset_sums(a[:m]))); e_m = sum(eta[:m])
        assert sum(abs(x) for x in eta[:m]) <= 2 * m * (F_m + e_m) - e_m
    stats['elementary'] += 1
    if N < 16 * A:
        return
    l = next(k for k in range(1, n) if 8 * A <= (1 << k) < 16 * A)
    Q = 1 << l
    e = list(itertools.accumulate(eta))
    if e[l - 1] < 0:
        assert sum(a[:l]) < Q - 1                         # the prefix is a PESS instance
        stats['pess prefix'] += 1
        return
    stats['many collisions'] += 1
    carry = {j: a[j] - sum(a[l:j]) for j in range(l, n)}  # 0-based position j is index j+1 of the paper
    j = min(carry, key=carry.get); q = carry[j]; delta = Q - q
    x = [e[l - 1] - e[i] for i in range(l - 1, n)]        # x_l, ..., x_n
    assert x[0] == 0 and x[-1] > e[l - 1] >= 0 and delta > 0
    for k in range(1, len(x)):
        c = carry[l - 1 + k]
        assert x[k] == 2 * x[k - 1] + Q - c <= 2 * x[k - 1] + delta
        assert -delta < x[k] <= ((1 << k) - 1) * delta
    assert Q - A <= q < Q and sum(a[:l]) < 2 * q
    sums = subset_sums(a[:l])
    residues = sums % q
    F_mod = Q - len(np.unique(residues))
    F_pre = Q - len(np.unique(sums))
    assert F_mod >= max(F_pre, delta) and 48 * n * N * F_mod > Q * Q
    stats['min F N / Q^2'] = min(stats['min F N / Q^2'], F_mod * N / (Q * Q))
    # lifting: two prefix subsets with equal residues have equal sums or sums that differ by q
    order = np.argsort(residues, kind='stable')
    for r1, r2 in zip(order, order[1:]):
        if residues[r1] != residues[r2]:
            continue
        lo, hi = (r1, r2) if sums[r1] <= sums[r2] else (r2, r1)
        diff = int(sums[hi] - sums[lo])
        assert diff in (0, q)
        if diff == q:                                     # lo plus item j  versus  hi plus the items between
            left = int(sums[lo]) + a[j]
            right = int(sums[hi]) + sum(a[l:j])
            assert left == right
            stats['lifted pairs'] += 1


def structure(max_n=7, random_trials=4000):
    stats = {'elementary': 0, 'pess prefix': 0, 'many collisions': 0, 'lifted pairs': 0, 'min F N / Q^2': float('inf')}

    def rec(prefix, n, budget):                           # all sorted lists close to the powers of two, and all for small n
        i = len(prefix)
        if i == n:
            if sum(prefix) < (1 << n) - 1:
                check_instance(prefix, stats)
            return
        lo = prefix[-1] if prefix else 1
        base = 1 << i
        for v in range(max(lo, base - budget), base + budget + 1):
            rec(prefix + [v], n, budget - abs(v - base))

    def rec_all(prefix, n, remaining):                    # every sorted list with sum < 2^n - 1
        if len(prefix) == n:
            check_instance(prefix, stats)
            return
        k = n - len(prefix)
        for v in range(prefix[-1] if prefix else 1, remaining // k + 1):
            rec_all(prefix + [v], n, remaining - v)

    for n in range(2, 6):
        rec_all([], n, (1 << n) - 2)
    for n in range(6, max_n + 1):
        rec([], n, (1 << n) // 16)
    for _ in range(random_trials):
        n = random.randint(8, 14)
        scale = random.choice([1, 2, 4, 8, 16])
        a = sorted(max(1, (1 << i) + random.randint(-scale, scale) * (1 if i < n - 1 else 0) - (scale if i == n - 1 else 0)) for i in range(n))
        if sum(a) < (1 << n) - 1:
            check_instance(a, stats)
    assert stats['many collisions'] > 1000 and stats['lifted pairs'] > 1000
    return stats


# ---------------------------------------------------------------- 3. the sampler with windows
def windows(trials=120):
    checked = 0
    for _ in range(trials):
        l = random.randint(6, 10); M = 1 << l
        q = random.randint(M // 2, M - 1)
        if random.random() < 0.5:                         # weights whose windows have distinct residues, usually
            w = [((1 << i) + random.randint(0, 2)) % q for i in range(l)]
        else:
            w = [random.randrange(q) for _ in range(l)]
        f = np.bincount(subset_sums(w) % q, minlength=q)
        E = f - 1
        F = M - int(np.count_nonzero(f))
        t = np.arange(q)
        omega = np.exp(2j * np.pi * np.outer(t, np.arange(q)) / q)
        X = omega @ E
        factors = np.array([1 + np.exp(2j * np.pi * t * wi / q) for wi in w])        # l x q
        assert abs(X[0] - (M - q)) < 1e-6 and np.allclose(X[1:], factors.prod(axis=0)[1:], atol=1e-6)
        assert np.all(np.abs(X) <= 2 * F + 1e-6)
        energy = float((E * E).sum())
        assert energy >= F and float((E[f >= 2] ** 2).sum()) * 2 >= energy
        for h in range(l):                                 # every window length, h = 0 is the plain sampler
            K = 1 << h; nu = h / l
            inside = [np.array([(j + k) % l for k in range(h)], dtype=int) for j in range(l)]
            Wj = np.array([factors[idx].prod(axis=0) for idx in inside])            # l x q
            comp = np.array([factors[[i for i in range(l) if i not in idx]].prod(axis=0) for idx in inside])
            comp[:, 0] = (M - q) / K
            assert np.allclose(Wj * comp, X[None, :], atol=1e-6)
            smallest = np.abs(comp).min(axis=0)
            assert np.all(smallest <= np.abs(X) ** (1 - nu) + 1e-6)
            injective = all(len(set(int(s) for s in subset_sums([w[int(i)] for i in idx]) % q)) == K for idx in inside)
            norm = float((np.abs(Wj) ** 2).sum()) / (l * q * K)
            assert norm >= 1 - 1e-9 and (not injective or abs(norm - 1) < 1e-9)
            gamma = 1
            while gamma < F:
                gamma *= 2
            if F >= 1:
                lam = 4 * (2 * gamma) ** (1 - nu)
                assert np.all(smallest <= lam / 4 + 1e-6)                             # nothing is clipped
                flag = float((np.abs(X) ** 2).sum()) / (lam * lam * l * q * K)
                assert abs(flag - energy / (l * K * lam * lam)) < 1e-9
                assert flag >= (2 * gamma) ** (2 * nu - 1) / (64 * l * K) - 1e-12
                assert flag >= 1 / (256 * l * M) - 1e-12
            back = (omega.conj().T @ X) / q
            assert np.allclose(back, E, atol=1e-6)
            checked += 1
    return checked


# ---------------------------------------------------------------- 4. the table with representations
def primes_between(lo, hi):
    return [p for p in range(max(lo, 2), hi + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def table(trials=300, labels=8):
    found = total = returned = 0
    ratio = []
    for l, h, d in ((14, 10, 1), (16, 12, 1), (12, 6, 0)):
        K = 1 << h; M = 1 << l; R = math.comb(h, d)
        while True:
            w = [random.getrandbits(l + 6) | 1 for _ in range(l)]
            pivot_sums = subset_sums(w[:h])
            if len(np.unique(pivot_sums)) == K:           # the key is injective on the pivots
                break
        g = lambda vec: sum(wi * vi for wi, vi in zip(w, vec))
        corrections = []                                  # signed on d positions of the block, binary outside
        for pos in itertools.combinations(range(h), d):
            for signs in itertools.product((-1, 1), repeat=d):
                head = [0] * h
                for p_, s_ in zip(pos, signs):
                    head[p_] = s_
                for tail in range(1 << (l - h)):
                    z = head + [(tail >> k) & 1 for k in range(l - h)]
                    corrections.append((g(z), z))
        assert len(corrections) == R * (1 << (l - h + d))
        P_all = primes_between(R, 2 * R) if d else [1]     # d = 0: the plain table
        U_all = primes_between(-(-K // R), 2 * (-(-K // R)))
        assert not set(P_all) & set(U_all)
        for _ in range(trials // 2):
            P, U = random.choice(P_all), random.choice(U_all); Qs = P * U
            assert K <= Qs <= 8 * K
            js = [random.randrange(P) for _ in range(labels)]
            stored = [{int(s): r for r, s in enumerate(pivot_sums) if s % P == j} for j in js]
            x = [random.getrandbits(1) for _ in range(l)]
            s = g(x); hit = False
            for j, pivots in zip(js, stored):
                for gz, z in corrections:
                    if (s - gz) % P != j % P:
                        continue                          # not in the class of this label
                    rank = pivots.get(s - gz)
                    if rank is None:
                        continue
                    y = [((rank >> k) & 1) + z[k] if k < h else z[k] for k in range(l)]
                    if all(v in (0, 1) for v in y):
                        assert g(y) == s                  # property 1
                        returned += 1
                        hit |= (y == x)
            found += hit; total += 1
            # property 3: addresses for a random residue modulo Q*
            r = random.randrange(Qs); V = 0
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
    print('exponents: %d rows, all at most 0.2186 < 7/32' % exponents())
    s = structure()
    print('structure: elementary lemma on %d instances; lemma with many collisions on %d instances (%d more have a PESS prefix), '
          '%d collisions lifted; smallest F N / Q^2 = %.4f (claimed: more than 1/(48 n))'
          % (s['elementary'], s['many collisions'], s['pess prefix'], s['lifted pairs'], s['min F N / Q^2']))
    print('windows: identities verified for %d pairs of a modular key and a window length' % windows())
    c, r, k = table()
    print('table: %d returned inputs, all with the target key value; a fixed input is found in %.1f%% of the trials with 8 labels; '
          'addresses for a random residue / expected bound = %.3f' % (k, 100 * c, r))
    print('PASS')
