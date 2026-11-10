"""
Numerical check of the classical part of the paper (section "The structure of pigeonhole
instances") and of the facts behind the excess sampler.  Statements are referred to by the
names they have in the paper.

Part 1 (all sorted lists in a small range, no promise):
  * identity (D)            D = 2^n + W + 1 - 2 |Sigma_n|, for every prefix
  * lemma "One step"        D_i - D_{i-1} = 2^{i-1} + a_i - 2 d_i,  d_i <= 2^{i-1},
                            and d_i <= a_i whenever W_{i-1} < 2 a_i
  * lemma "No dominant number forces discrepancy"
                            3 a_n <= W  implies  Phi(theta_0) > 0  and  D > 2J/(3 pi)
  * theorem "Stability"     A <= (3 pi + 1) D
  * proposition "Exact form"  A - D = 2 (A_- - F) = 2 (A_+ - h)

Part 2 (PESS instances: exhaustive small ranges plus random families, fixed seeds):
  * theorem "Stability"     1 <= A < 21 F
  * lemma "Rank strip"      -A_- <= sigma(x) - r(x) <= A_+ for every subset x
  * lemma "Carry weights and lift"   |c_j - Q| <= A, c_j >= 7A, and the lift identity
  * lemma "Kernel"          the three cases; M < 16 A, 1 <= q < M; every sampled collision of
                            the kernel lifts to a collision of the instance
  * lemma "Cores"           block identity F = sum F_nu + sum I_nu; every core has 2Q < 32 A
                            subsets; some core has excess > F Q / N and > A^2 / (C^2 N)
  * corollary "Small total" the least k with W_k < 2^k - 1 satisfies k >= 2, 2^k <= 2 (W + 1)
  * sampler facts on the kernel (when it is small enough): the product formula for X_k,
    h <= F, ||E||_1 = F + h, energy >= F, repeated residues carry at least half of the energy,
    max |X_k| <= 2F, and the flag probability bound for F <= Gamma < 2F

usage: python3 structure_check.py [number of random PESS instances, default 60000]
"""
import itertools, math, random, sys
import numpy as np

C = 21


def subset_sums(a):
    s = np.zeros(1, dtype=np.int64)
    for x in a:
        s = np.concatenate([s, s + x])
    return s                      # index = binary rank; bit (i-1) of the index <-> item i


def bits(r, m):
    return [(r >> k) & 1 for k in range(m)]


def sigma(a, x):
    return sum(ai for ai, xi in zip(a, x) if xi)


# ---------------------------------------------------------------- part 1
def check_general(a):
    """a sorted, no promise.  Returns (A, D)."""
    n = len(a)
    Sig_prev = {0}
    D_prev = 0
    W = 0
    A = 0
    for i in range(1, n + 1):
        ai = a[i - 1]
        Sig = Sig_prev | {u + ai for u in Sig_prev}
        Wp, W = W, W + ai
        c = len(Sig) - len(Sig_prev)
        # direct discrepancy of the prefix
        f = np.bincount(subset_sums(a[:i]), minlength=W + 1)
        D = int(np.abs(f - 1).sum())
        assert D == (1 << i) + W + 1 - 2 * len(Sig)                      # identity (D)
        assert D - D_prev == (1 << (i - 1)) + ai - 2 * c                 # one step
        assert c <= (1 << (i - 1))
        if Wp < 2 * ai:
            assert c <= ai
            assert D - D_prev >= abs(ai - (1 << (i - 1)))
        A += abs(ai - (1 << (i - 1)))
        J = W + 1
        if 3 * ai <= W:                                                  # no dominant number
            th = 3 * math.pi / J
            Phi = math.prod(2 * math.cos(x * th / 2) for x in a[:i])
            Psi = math.sin(J * th / 2) / math.sin(th / 2)
            assert Phi > 0 and abs(Phi - Psi) <= D + 1e-9
            assert D * 3 * math.pi > 2 * J
        assert A <= (3 * math.pi + 1) * D + 1e-9                          # stability
        Aneg = sum(max(0, (1 << k) - a[k]) for k in range(i))
        Apos = A - Aneg
        F = (1 << i) - len(Sig)
        h = J - len(Sig)
        assert A - D == 2 * (Aneg - F) == 2 * (Apos - h)                 # exact form
        Sig_prev, D_prev = Sig, D
    return A, D


# ---------------------------------------------------------------- part 2
def check_pess(a, rng, cov):
    a = sorted(a)
    n = len(a)
    N = 1 << n
    W = sum(a)
    if not (W < N - 1):
        return False
    s = subset_sums(a)
    F = N - len(np.unique(s))
    eta = [a[h] - (1 << h) for h in range(n)]
    A = sum(abs(e) for e in eta)
    Apos = sum(e for e in eta if e > 0)
    Aneg = A - Apos
    assert 1 <= A < C * F, (a, A, F)                                     # stability under the promise
    dev = s - np.arange(N)
    assert -Aneg <= int(dev.min()) and int(dev.max()) <= Apos            # rank strip

    # small total
    k = next(k for k in range(1, n + 1) if sum(a[:k]) < (1 << k) - 1)
    assert k >= 2 and (1 << k) <= 2 * (W + 1)

    # kernel
    if N < 8 * A:
        items, q, kind = a, W + 1, 0
        lift = lambda x, y: (list(x), list(y))
    else:
        i = 0
        while (1 << i) < 8 * A:
            i += 1
        Q = 1 << i
        assert Q < 16 * A and i <= n
        Wi = sum(a[:i])
        e = list(itertools.accumulate(eta))

        def phi(x, z, j):
            v = list(x) + [0] * (n - i)
            for h in range(i + 1, j):
                v[h - 1] = 1 - z
            v[j - 1] = z
            return v

        # carry weights and lift, all j > i
        for j in range(i + 1, n + 1):
            mj = sum(a[i:j - 1])
            cj = a[j - 1] - mj
            assert abs(cj - Q) <= A and cj >= 7 * A
            x = bits(int(rng.integers(0, Q)), i)
            for z in (0, 1):
                assert sigma(a, phi(x, z, j)) == mj + sigma(a[:i], x) + z * cj

        if Wi < Q - 1:
            items, q, kind = a[:i], Wi + 1, 1
            lift = lambda x, y: (list(x) + [0] * (n - i), list(y) + [0] * (n - i))
        else:
            ei = e[i - 1]
            assert ei >= 0 and i < n
            j = next(jj for jj in range(i + 1, n + 1) if e[jj - 1] < ei)
            cj = a[j - 1] - sum(a[i:j - 1])
            assert Q - A <= cj < Q and Wi < 2 * cj
            items, q, kind = a[:i], cj, 2

            def lift(x, y, j=j, cj=cj):
                d = sigma(items, x) - sigma(items, y)
                assert d in (0, cj, -cj)
                if d == 0:
                    return phi(x, 0, j), phi(y, 0, j)
                return (phi(x, 1, j), phi(y, 0, j)) if d == -cj else (phi(x, 0, j), phi(y, 1, j))

        # cores
        if i < n:
            K = N // Q
            if K <= 128:
                blocks = [np.unique(s[nu * Q:(nu + 1) * Q]) for nu in range(K)]
                Fnu = [Q - len(b) for b in blocks]
                Inu = [len(np.intersect1d(blocks[nu], blocks[nu + 1], assume_unique=True)) for nu in range(K - 1)]
                assert F == sum(Fnu) + sum(Inu)                          # block identity
                for nu in range(K - 2):
                    assert len(np.intersect1d(blocks[nu], blocks[nu + 2], assume_unique=True)) == 0
                cov['blocks'] = cov.get('blocks', 0) + 1
            best = 0
            for j2 in range(i + 1, n + 1):
                c2 = a[j2 - 1] - sum(a[i:j2 - 1])
                sc = subset_sums(a[:i] + [c2])
                best = max(best, 2 * Q - len(np.unique(sc)))
                assert 2 * Q < 32 * A
            assert best * N > F * Q and best * C * C * N > A * A

    m = len(items)
    M = 1 << m
    assert M < 16 * A and 1 <= q < M
    r = subset_sums(items) % q
    order = np.argsort(r, kind='stable')
    rs = r[order]
    idx = np.nonzero(rs[1:] == rs[:-1])[0]
    assert len(idx) > 0                                                  # pigeonhole
    if len(idx) > 60:
        idx = rng.choice(idx, 60, replace=False)
    for t in idx:
        X, Y = lift(bits(int(order[t]), m), bits(int(order[t + 1]), m))
        assert X != Y and sigma(a, X) == sigma(a, Y)

    # sampler facts on the kernel instance
    if q <= 4096:
        f = np.bincount(r, minlength=q)
        E = (f - 1).astype(float)
        Fk = M - int((f > 0).sum())
        hk = q - int((f > 0).sum())
        kk = np.arange(q)
        X = np.ones(q, dtype=complex)
        for b in items:
            X *= 1 + np.exp(2j * np.pi * ((kk * (b % q)) % q) / q)
        X[0] = M - q
        assert np.allclose(X, np.conj(np.fft.fft(E)), atol=1e-6 * M)     # product formula
        En = float((E ** 2).sum())
        rep = float((E[E > 0] ** 2).sum())
        assert Fk >= 1 and hk == Fk - (M - q) <= Fk and int(np.abs(E).sum()) == Fk + hk
        assert En >= Fk and rep >= En / 2 - 1e-9 and np.abs(X).max() <= 2 * Fk + 1e-6
        Qp = 1 << (q - 1).bit_length()
        for G in {Fk, 2 * Fk - 1}:
            p = float((np.abs(X) ** 2).sum()) / (16.0 * G * G * Qp)
            assert abs(p - q * En / (16.0 * Qp * G * G)) < 1e-9 * max(1.0, p)
            assert p >= max(En / (128.0 * Fk * Fk), 1 / (64.0 * G)) - 1e-12
        cov['sampler'] = cov.get('sampler', 0) + 1
    cov[kind] = cov.get(kind, 0) + 1
    return True


if __name__ == '__main__':
    # part 1
    cnt1 = 0
    worst = 0.0
    for n, wmax in [(1, 40), (2, 40), (3, 30), (4, 20), (5, 13), (6, 9)]:
        for a in itertools.combinations_with_replacement(range(1, wmax + 1), n):
            A, D = check_general(list(a))
            cnt1 += 1
            if D > 0:
                worst = max(worst, A / D)
    print(f"part 1: {cnt1} sorted lists, all checks pass; largest A/D = {worst:.4f}")

    # part 2
    rng = np.random.default_rng(3)
    random.seed(3)
    cov = {}
    cnt = 0
    for n, wmax in [(3, 20), (4, 22), (5, 22)]:
        for a in itertools.combinations_with_replacement(range(1, wmax + 1), n):
            cnt += check_pess(list(a), rng, cov)
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 60000
    got = 0
    while got < target:
        n = random.randint(6, 14)
        typ = random.random()
        if typ < 0.4:
            a = [max(1, (1 << i) + random.randint(-random.choice([1, 2, 5, 20, 100]), random.choice([1, 2, 5, 20, 100]))) for i in range(n)]
        elif typ < 0.8:
            k = random.randint(2, max(2, n - 3))
            a = [random.randint(1, 1 << k) for _ in range(k)] + [max(1, (1 << i) + random.randint(-(1 << (k - 1)), 1 << (k - 1))) for i in range(k, n)]
        else:
            a = [random.randint(1, max(1, (1 << n) // n)) for _ in range(n)]
        a = sorted(a)
        tries = 0
        while sum(a) >= (1 << n) - 1 and tries < 50:
            a[-1] = max(1, a[-1] - (sum(a) - ((1 << n) - 2)) - random.randint(0, 3))
            a = sorted(a)
            tries += 1
        if check_pess(a, rng, cov):
            got += 1
    print(f"part 2: {cnt + got} PESS instances, all checks pass")
    print(f"        kernel cases: whole list {cov.get(0, 0)}, prefix without wrap-around {cov.get(1, 0)}, "
          f"prefix modulo c_j {cov.get(2, 0)}")
    print(f"        block identity checked on {cov.get('blocks', 0)} instances; sampler facts checked on {cov.get('sampler', 0)} kernels")
