"""Finite checks for the paper "Sampling the Excess: Faster Quantum Algorithms for Pigeonhole
Equal Subset Sum". Statements are named and numbered as in the paper (ICALP version of
6 December 2026, Appendices A to F); F is the surplus, p* the root of H_2(p) = 1/2 below 1/2,
beta = 1/(3 - 2p*) and alpha = 1/(4(1 - p*)).

  1. Exponents with QRACM. Theorem 5.2(a): the three costs 11/40, the bounds 3^20 < 2^33 and
     9/20 < H_2(1/10) < 11/20 of Appendix E, the size of binom(h, floor(h/10)) for
     1 <= h <= 2000, the costs with h = ceil(l/2) and d = floor(h/10) for every l in a range,
     and the bound 2K lambda^(-l) <= 2^(-l) for the tables of its circuit. Theorem 5.2(b):
     every cost line is 11/50. Check the rounding and the polynomial slack for the two bounds
     on T, including the last dyadic block size and the smallest allowed list size. The remark of Appendix E: the radius ratio 0.0948... and the
     exponents 0.2738 and 0.2190. Theorem 5.1: the error bounds and the cap of its proof for
     7 <= l <= 3000, and the lower bound 2/q for a non-zero factor.
  2. Exponents without QRACM, in exact rational arithmetic on an interval that contains p*
     (bisection; H_2 is evaluated in floating point with an explicit margin). Theorem 3.3:
     beta < 0.36 and the identities of its proof. Theorem 3.6: alpha < 0.281 and the
     identities of its proof, among them (1/2 + alpha) beta = alpha. Both with the floors of
     the proofs for every l and n in a range. Corollary 3.7: 1/2 + alpha < 0.781, also with
     the floor of the proof, and the sentence after it: a sum of at most 2^n - 5n 2^(0.781n)
     puts an instance above the threshold, for every n. Lemma 3.1: for the search for short
     relations, that some cyclic window of floor(h/2) of the h coordinates holds exactly
     floor(t/2) of any t <= h of them (exhaustively for h <= 16, and the bound on the average
     number for h <= 2000), and the cost exponents H_2(2p)/2 + p <= 1 - H_2(p), at most
     0.4902 at p*; for the radius d = floor(ph), R <= K^(H_2(p)) and
     K/R <= (2/p)(h+1) K^(1 - H_2(p)), for p = p*, 1/10 and 1/250 and 2/p <= h <= 2000; and
     the inequalities between the constants of its proof. Proposition 3.2: the birthday
     bound of its proof, s(s-1) >= 4m' and s <= 4 sqrt(m') for s = ceil(2 sqrt(m')) + 1 and
     m' up to 200000, and the constant (1 - e^-2)/2 - 1/10 > 1/4. Theorem 4.1: for a grid of p in
     (0, p*] the identities and inequalities for tau and gamma, and the values at p = 1/250.
     Lemma A.1 on a grid of angles theta <= pi/2 and caps.
  3. Appendix F. The parameters L, b, B, D: for 144 <= l <= 5000 and for l = 2^e, 8 <= e <= 400,
     L <= 2^b, D >= 7b and B(B+1)L <= 4 l^3 (in the code m, t, d stand for l, B, D). The
     addresses and the decoder of Lemma F.1, exhaustively on small keys with small blocks: every
     input has an address, at most B + 1 chunks of the high block are candidates, the decoder
     returns the input among inputs with the target sum, never the excluded input, and the
     number of addresses is within the bound of the lemma.
  4. Structure. Display (3) of Section 3, A < 2nF, on every sorted instance with at most 5
     numbers; Lemma 3.4 (the identity of display (4), the first negative eta_j with j > l,
     q < 2^l, 2^l - A <= q, s_l < 2q, the lifting of every modular collision) and Lemma 3.5
     (the F links of its proof lie in unions of adjacent segments, each union holds at most as
     many links as its surplus, the union of two adjacent segments has the sums of
     (a_1..a_l, c_j), and one union has surplus above M'^2/(zeta N) with zeta = (64n)^2) on
     every sorted instance with at most 7 numbers close to 1, 2, 4, ... and on random instances
     with up to 14.
  5. Samplers on random modular keys with q < M <= 2q, odd and even l: display (1) and
     Lemma 2.1 of Section 2, the constants of Theorem 2.2, the real amplitudes and the bound
     on the flag probability in the proof of Theorem 4.1, the appended numbers 2^i q and the
     completion of Lemma C.1(b), and the two halves of the proof of Theorem 5.1: the prepared
     state, the factors c_t, the key inequality c_t min_j |W_j(t)| <= sqrt(|X_t|), the loaded
     factor of the smaller half for every admissible j(t), vanishing factors and t = 0
     included, and the constants. Section 2 in
     general, on random additive functions into products of up to three cyclic groups: the product formula,
     X_0 = M - |G|, Parseval's identity, display (1), the constants of Theorem 2.2, and the
     initial segment of the lists in the proof of Corollary 2.3.
  6. Lemma 3.1 at small scale. The search for short relations over the cyclic windows on
     small blocks, with a planted short relation and without one (checked exhaustively). The table, without caps, for the compressed table (d = 1,
     and d = 2 with R^2 > K/h), the ordinary table (d = 0) and a block that is not injective
     but has no short relation: a collision is returned or every address returns nothing or an
     input with the target value; how often a fixed input is found; the expected number of
     addresses for a random residue modulo Q.

  7. The worked examples of the text. Figure 1 and Section 2: the numbers 1, 2, 3 modulo 7
     (counts, excess, surplus 1, the Fourier coefficients 8 and 1, the product omega^(3t)) and
     the numbers 1, 1, 1 (counts, excess, surplus 4, display (1)). Section 3: the four ways to
     store the part 1011 with radius 1, and the instance (1, 2, 4, 7) with q = 7.

Nothing here simulates a quantum computer or tests an asymptotic statement. Needs numpy.
Run:  python3 finite_checks.py        (about two minutes; prints PASS)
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
MARGIN = Fr(1, 10**12)                                     # bound on the floating-point error of H_2


def h2(x):
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def h2_bounds(p):
    """Rational lower and upper bounds for H_2(p), p rational in (0, 1)."""
    value = Fr(h2(float(p)))
    return value - MARGIN, value + MARGIN


def p_star():
    """Rationals lo < p* < hi: H_2(lo) < 1/2 < H_2(hi), and H_2 increases on (0, 1/2)."""
    lo, hi = Fr(1, 10), Fr(1, 8)
    while True:
        mid = (lo + hi) / 2
        lower, upper = h2_bounds(mid)
        if upper < Fr(1, 2):
            lo = mid
        elif lower > Fr(1, 2):
            hi = mid
        else:
            break
    assert h2_bounds(lo)[1] < Fr(1, 2) < h2_bounds(hi)[0] and 0 < hi - lo < Fr(1, 10**11)
    return lo, hi


def same_floor(lo, hi):
    """floor(x) for a real x of which only lo < x < hi is known."""
    assert math.floor(lo) == math.floor(hi)
    return math.floor(lo)


# ---------------------------------------------------------------- 1. exponents with QRACM
def exponents_qracm():
    value = h2(0.1)
    assert H2_LO < value < H2_HI and math.log2(3) / 3 < L3_HI
    # Appendix E: 3^(h/3) <= 2^(11h/20) as 3^20 < 2^33; with d = floor(h/10), R <= 2^(H_2(1/10) h) and
    # K/R <= 32(h+1) 2^((1 - H_2(1/10)) h), so R + K/R = O*(2^(11h/20)) as 9/20 < H_2(1/10) < 11/20
    assert 3 ** 20 < 2 ** 33 and L3_HI <= Fr(11, 20) and Fr(9, 20) < H2_LO and H2_HI < Fr(11, 20)
    for h in range(1, 2001):
        log_r = math.log2(math.comb(h, h // 10))
        assert float(H2_HI) * h - math.log2(32 * (h + 1)) <= log_r <= float(H2_LO) * h + 1e-9
    # Theorem 5.2(a): h = l/2, d = h/10
    half = Fr(1, 2)
    modular = {'sampling': Fr(1, 4) + Fr(1, 40), 'two inputs': (1 - Fr(9, 10) * half) / 2, 'tables': Fr(11, 20) * half}
    assert all(v == Fr(11, 40) for v in modular.values()), modular
    for l in range(4, 3001):                                 # the two halves: h = ceil(l/2), d = floor(h/10)
        h = (l + 1) // 2; d = h // 10
        assert l - h <= h and 1 << (2 * h) >= 1 << l         # l - h <= h, and M <= K^2
        assert Fr(11 * h, 20) <= Fr(11 * l, 40) + Fr(11, 40)  # 2^(11h/20) = O(2^(11l/40))
        assert Fr(h + d, 2) <= Fr(11 * h, 20) and Fr(l - h + d, 2) <= Fr(11 * h, 20)   # sampler, two inputs
        assert 2 * (1 << h) * Fr(1, 8) ** l <= Fr(1, 1 << l)  # the circuit: 2K lambda^(-l) <= 2^(-l), as lambda >= 8
    # remark of Appendix E: the radius delta*h with H_2(delta) + delta/2 = 1/2, delta = 0.0948...,
    # balances table and sampler; the exponents become (1 + delta)/4 < 0.2738 and (1 + delta)/5 < 0.2190
    d_lo, d_hi = Fr(9488, 10**5), Fr(9489, 10**5)
    assert h2(float(d_lo)) + float(d_lo) / 2 < 0.5 - 1e-9 < 0.5 + 1e-9 < h2(float(d_hi)) + float(d_hi) / 2
    assert (1 + d_hi) / 4 < Fr(2738, 10**4) and (1 + d_hi) / 5 < Fr(2190, 10**4)
    assert (1 - h2(float(d_lo))) / 2 < 0.2738 and (1 - h2(float(d_lo))) * 2 / 5 < 0.2190   # the tables
    assert math.log2(3) / 6 < float(1 + d_lo) / 4                                      # the test for equal sums in a half
    # Theorem 5.2(b): threshold A = N^(4/5), h = 2n/5, d = h/10, T = N^(1/5) up to polynomial factors
    t, a, h = Fr(11, 50), Fr(4, 5), Fr(2, 5)
    assert Fr(11, 40) * a == t                               # small A
    assert Fr(11, 20) * h == t                               # test and table
    assert h / 20 + Fr(1, 5) == t                            # samples: 2^(d/2) T
    assert h / 20 + (1 - h - Fr(1, 5)) / 2 == t              # partner: 2^(d/2) sqrt(N / (K T))
    assert 1 - a == Fr(1, 5) and a - h == Fr(2, 5)           # M'/Delta <= zeta N/M' <= zeta N^(1/5); M'/K >= N^(2/5)
    assert Fr(11, 40) * a == (1 - Fr(39, 40) * a)            # the balance of Section 5
    zeta_bits = lambda n: 2 * math.log2(64 * n)
    checked = 0
    for n in range(100, 3001):
        hh = (2 * n) // 5; d = hh // 10
        assert hh <= n and d <= n / 25 and 11 * hh / 20 <= 11 * n / 50 + 1e-9   # the list has h numbers; test and table
        # Exact slack for any prefactor P*C_n with 2*P*C_n <= N^(1/5).
        # T = P*C_n*rounded_root; the two bounds below also cover n not divisible by 5.
        N = 1 << n
        rounded_root = 1 << ((n + 4) // 5)
        K = 1 << hh
        minimum_list = 1 << ((4 * n + 4) // 5)
        assert N <= rounded_root**5 <= 32 * N
        assert N <= minimum_list * rounded_root                     # P*M'/Delta <= T
        assert rounded_root**5 * N * K**5 <= 32 * minimum_list**5   # T <= M'/K
        for logM in (4 + 0.8 * n + 1e-9, float(n)):         # M' >= 16A > 16 N^(4/5), or M' = N
            logDelta = 2 * logM - zeta_bits(n) - n           # Delta >= M'^2/(zeta N)
            assert logM - logDelta <= zeta_bits(n) + n / 5 + 1e-9, n           # M'/Delta <= zeta 2^(n/5)
            assert logM - hh >= 2 * n / 5 - 1e-9                               # M'/K >= 2^(2n/5)
            # partner: 2^(d/2) M'/sqrt(K T Delta) <= 2^(d/2) sqrt(zeta N/(K T)), with T >= 2^(n/5)
            assert d / 2 + (zeta_bits(n) + n - hh - n / 5) / 2 <= 11 * n / 50 + zeta_bits(n) / 2 + 1
        assert d / 2 + n / 5 <= 11 * n / 50 + 1e-9          # samples, up to polynomial factors
        checked += 1
    # Theorem 5.1, for l >= 7: the halves K_0 <= K = K_1; the circuit errs by 2^(-3l) on each of K_0 + K pairs of
    # amplitude (K_0 + K)^(-1/2), in all by at most 2^(-2l); this is at most 2^(-l) times half the norm
    # (128 K)^(-1/2) of the flagged part; and the cap ceil(12 sqrt(K)) suffices for the perturbed flagged part
    for l in range(7, 3001):
        K0, K = 1 << (l // 2), 1 << ((l + 1) // 2)
        assert K0 + K <= 2 * K <= 1 << l and 1 << l <= K * K <= 2 << l
        assert K0 + K <= 1 << (2 * l)                        # sqrt(K_0 + K) 2^(-3l) <= 2^(-2l)
        assert 512 * K <= 1 << (2 * l)                       # 2^(-2l) <= 2^(-l) (1/2) (128 K)^(-1/2)
        assert Fr(144, 128) * (1 - Fr(1, 2 << l)) ** 2 >= 1  # (12 sqrt(K))^2 times the squared norm is at least 1
    for q in range(2, 400):                                  # a factor 1 + omega^m is zero or at least 2/q in absolute value
        size = np.abs(1 + np.exp(2j * np.pi * np.arange(q) / q))
        assert np.all((size < 1e-9) | (size >= 2 / q - 1e-12))
    return checked


# ---------------------------------------------------------------- 2. exponents without QRACM
def exponents_ordinary_memory():
    lo, hi = p_star()
    assert Fr(1100275, 10**7) < lo and hi < Fr(1100285, 10**7)            # p* = 0.110028...
    beta = lambda p: 1 / (3 - 2 * p)
    alpha = lambda p: 1 / (4 * (1 - p))
    # beta and alpha increase with p
    assert Fr(359715, 10**6) < beta(lo) < beta(hi) < Fr(359725, 10**6) < Fr(36, 100)     # 0.35972 < 0.36
    assert Fr(280905, 10**6) < alpha(lo) < alpha(hi) < Fr(280915, 10**6) < Fr(281, 1000)  # 0.28091 < 0.281
    # the identities of the proofs of Theorems 3.3 and 3.6 are identities of rational
    # functions of p; they are checked exactly at more points than their degrees
    for p in (lo, hi, Fr(1, 9), Fr(1, 10), Fr(1, 250), Fr(1, 3), Fr(2, 5)):
        b, a = beta(p), alpha(p)
        assert 1 - 2 * b * (1 - p) == b                      # scan: l - (1 - p) h_0 with h_0 = 2 beta l
        assert 2 * p * b + 1 - 2 * b == b                    # draws: K^p M / K with K = M^(2 beta)
        assert a * (2 - 2 * p) == Fr(1, 2)                   # draws: 2 p alpha + 1/2 - alpha = alpha
        assert (Fr(1, 2) + a) * b == a and a / b == Fr(1, 2) + a   # the threshold N^(1/2 + alpha) = sqrt(N K)
        assert 2 * p * a + Fr(1, 2) - a == a
    assert 2 * beta(hi) < 1 and Fr(1, 2) + alpha(hi) < 1     # h_0 <= l; N >= 8A for small A
    # Lemma 3.1, the search for short relations: the cost exponent H_2(2p)/2 + p increases with p <= 1/4
    assert h2_bounds(2 * hi)[1] / 2 + hi <= Fr(4902, 10**4)
    # the windows W_s, s < h, of w = floor(h/2) cyclically consecutive coordinates: for every set of t <= h
    # coordinates some window holds exactly floor(t/2) of them, exhaustively for h <= 16
    for h in range(1, 17):
        w = h // 2
        sets = np.arange(1 << h, dtype=np.int64)
        sizes = np.zeros(1 << h, dtype=np.int64)
        for i in range(h):
            sizes += (sets >> i) & 1
        hit = np.zeros(1 << h, dtype=bool)
        for s in range(h):
            window = sum(1 << ((s + i) % h) for i in range(w))
            inside = np.zeros(1 << h, dtype=np.int64)
            for i in range(h):
                if window >> i & 1:
                    inside += (sets >> i) & 1
            hit |= inside == sizes // 2
        assert hit.all(), h
    # the argument of the proof: every coordinate lies in w windows, so the average number inside is tw/h,
    # within 1/2 of floor(t/2), and the numbers change by at most 1 from one window to the next
    for h in range(1, 2001):
        t = np.arange(h + 1, dtype=np.int64); w = h // 2
        assert np.all(h * (2 * (t // 2) - 1) <= 2 * t * w) and np.all(2 * t * w <= h * (2 * (t // 2) + 1))
    # Appendix A: the radius d = floor(ph); R <= K^(H_2(p)) and K/R <= (2/p)(h+1) K^(1 - H_2(p)) for h >= 2/p
    radii = {}
    for name, p_lo, p_hi in (('p*', lo, hi), ('1/10', Fr(1, 10), Fr(1, 10)), ('1/250', Fr(1, 250), Fr(1, 250))):
        entropy_lo, entropy_hi = h2_bounds(p_lo)[0], h2_bounds(p_hi)[1]
        for h in range(3, 2201):
            d = same_floor(p_lo * h, p_hi * h) if p_lo != p_hi else math.floor(p_lo * h)
            if name == 'p*':
                radii[h] = d
            if h > 2000:
                continue
            log_r = math.log2(math.comb(h, d))
            assert log_r <= float(entropy_hi) * h + 1e-9                       # R <= K^(H_2(p)) <= K^(1 - H_2(p))
            if h >= 2 / p_lo:
                assert h - log_r <= (1 - float(entropy_lo)) * h + math.log2((h + 1) * 2 / float(p_lo)) + 1e-9
            if name == 'p*':
                assert 4 * d <= h
                assert math.log2(math.comb((h + 1) // 2, d)) + d <= 0.4902 * h + math.log2(h + 1)   # one window of the search for short relations
    # Proposition 3.2, the birthday bound: s = ceil(2 sqrt(m')) + 1 hits give s(s-1) >= 4m', so a repeated value with
    # probability at least 1 - e^(-2), and s <= 4 sqrt(m'); with Markov's inequality (1 - e^(-2))/2 - 1/10 > 1/4
    assert (1 - math.exp(-2)) / 2 - Fr(1, 10) > Fr(1, 4) + Fr(1, 20)
    for m in range(1, 200001):
        s = math.isqrt(4 * m - 1) + 2                        # ceil(sqrt(4m)) + 1
        assert (s - 2) ** 2 < 4 * m <= (s - 1) ** 2         # s - 1 = ceil(2 sqrt(m))
        assert s * (s - 1) >= 4 * m and s * s <= 16 * m
    # Theorem 3.3 with the floors of its proof: h_0 = floor(2 beta l), d = floor(p* h_0), K = 2^(h_0)
    for l in range(10, 3001):
        h0 = same_floor(2 * beta(lo) * l, 2 * beta(hi) * l); d0 = radii[h0]
        assert 3 <= h0 <= l and 4 * d0 <= h0
        assert Fr(h0, 2) <= beta(hi) * l                                       # sampler, test and table: sqrt(K)
        assert l - h0 + d0 <= beta(lo) * l + 1                                 # scan of the addresses
        assert hi * h0 + l - h0 <= beta(lo) * l + 1                            # draws: K^p M / K
    # Theorem 3.6 with the floors of its proof: K = 2^(h_0), h_0 = floor(2 alpha n), threshold 4n sqrt(N K)
    first_n = None
    for n in range(3000, 9, -1):
        h0 = same_floor(2 * alpha(lo) * n, 2 * alpha(hi) * n)
        log_threshold = math.log2(4 * n) + (n + h0) / 2                        # log2 of 4n sqrt(N K)
        ok = (3 + log_threshold <= n                                           # N >= 8A for small A
              and 2 * math.log2(64 * n) + h0 <= n)                             # N >= 64n sqrt(N K), so Delta >= K
        if not ok:
            break
        first_n = n
        assert Fr(h0, 2) <= alpha(hi) * n                                      # tables: sqrt(K) <= N^alpha
        assert hi * h0 + Fr(n - h0, 2) <= alpha(lo) * n + 1                    # draws: K^p sqrt(N / K)
        # small A: q < 16A <= 64n sqrt(N K), and (64n sqrt(N K))^beta <= (64n)^beta N^alpha
        assert float(beta(hi)) * (n + h0) / 2 <= float(alpha(hi)) * n + 1e-9
    assert first_n is not None and first_n <= 100
    # Corollary 3.7: the threshold 4n sqrt(N K) of Theorem 3.6 is at most 4n 2^((1/2 + alpha) n) < 4n 2^(0.781 n);
    # and as A >= 2^n - 1 - (the sum of the numbers), a sum of at most 2^n - 5n 2^(0.781 n) gives
    # A >= 5n 2^(0.781 n) - 1 > 4n 2^(0.781 n), as n 2^(0.781 n) > 1 for every n >= 1
    assert Fr(1, 2) + alpha(hi) < Fr(781, 1000)
    for n in range(10, 3001):
        h0 = same_floor(2 * alpha(lo) * n, 2 * alpha(hi) * n)
        assert Fr(n + h0, 2) <= (Fr(1, 2) + alpha(hi)) * n < Fr(781, 1000) * n
    for n in range(1, 3001):
        assert math.log2(n) + 0.781 * n > 0                                    # n 2^(0.781 n) > 1
    # Theorem 4.1: tau = (1 - H)/(3 - 2H - 2p), gamma = H/(3 - 2H - 2p), block size K = N^(tau + gamma)
    grid = sorted({Fr(k, 2000) for k in range(1, 221)} | {Fr(1, 10**j) for j in range(3, 10)} | {Fr(1, 250), lo})
    assert grid[-1] == lo
    previous = 0
    for p in grid:
        lower, upper = h2_bounds(p)
        assert 2 * p < lower and upper <= Fr(1, 2)                             # 2p < H_2(p) <= 1/2
        assert h2_bounds(2 * p)[1] / 2 + p <= 1 - upper                        # the search for short relations against the table
        for H in (lower, upper):                                               # tau and gamma are monotone in H
            tau = (1 - H) / (3 - 2 * H - 2 * p); lam = H / (3 - 2 * H - 2 * p); z = tau + lam
            assert z == 1 / (3 - 2 * H - 2 * p) and 0 < z < 1 and tau < Fr(1, 3) and lam <= tau
            assert z * (1 - H) == tau and z * H == lam                         # tables K^(1-H); runs of J = K^H rounds
            assert z * p + (1 - z) / 2 == tau == Fr(1, 2) - z * (Fr(1, 2) - p) # scans and draws K^p sqrt(N/K)
            assert z - lam == tau                                              # all gates: J + K/J, with lam <= tau
            assert Fr(1, 3) - tau == (H - 2 * p) / (3 * (3 - 2 * H - 2 * p))
        lam_upper = upper / (3 - 2 * upper - 2 * p)
        assert previous < lam_upper                                            # gamma decreases as p decreases
        previous = lam_upper
    for p in (lo, hi):                                                         # p = p*: tau + gamma = 2 alpha, tau = gamma = alpha
        z = 1 / (3 - 1 - 2 * p)
        assert z / 2 == alpha(p)
    lower, upper = h2_bounds(Fr(1, 250))
    tau_250 = (1 - lower) / (3 - 2 * lower - 2 * Fr(1, 250))                   # tau decreases with H
    lam_250 = upper / (3 - 2 * upper - 2 * Fr(1, 250))                         # gamma increases with H
    assert tau_250 <= Fr(33, 100) and lam_250 <= Fr(1, 75)
    # Lemma A.1: a = sin^2(theta) in (0, 1]. With the extra qubit the flag has probability a/2, so the
    # angle theta' is at most pi/4; the number of rounds is uniform below 2J; the average of
    # sin^2((2j+1) theta') is 1/2 - sin(8J theta')/(8J sin(2 theta')) and at least min{1/4, J^2 a/2}
    cases = 0
    for a in list(np.logspace(-12, 0, 80)) + [1 / 2, 1.0]:
        a = min(float(a), 1.0)
        theta = math.asin(math.sqrt(a / 2))
        assert theta <= math.pi / 4 + 1e-12
        for J in sorted({int(round(x)) for x in np.logspace(0, 4.3, 70)}):
            average = float(np.mean(np.sin((2 * np.arange(2 * J) + 1) * theta) ** 2))
            assert abs(average - (0.5 - math.sin(8 * J * theta) / (8 * J * math.sin(2 * theta)))) < 1e-8
            assert average >= min(0.25, J * J * a / 2) * (1 - 1e-9), (a, J)
            if J * J * a >= 1:                                                 # sin(theta) >= 1/J
                assert average >= 0.25 * (1 - 1e-9), (a, J)
            cases += 1
    # Lemma 3.1, the constants of its proof: lambda >= 8, c_0 >= 1, xi = 1 + 4 c_0 lambda^2
    for lam_ in (8, 9, 16, 100, 10**4):
        assert math.exp(-lam_) <= 1 / (4 * lam_) and Fr(4, lam_) <= Fr(1, 2)
        assert 2 * math.exp(-lam_) + 2 / (4 * lam_) <= 1 / lam_                # the four exceptions of part (2)
        for c0 in (1, 2, 50):
            xi = 1 + 4 * c0 * lam_ ** 2
            assert Fr(c0 * lam_, 4 * c0 * lam_ ** 2) == Fr(1, 4 * lam_)        # Markov: more than 4 c_0 lambda^2 R pairs
            assert Fr(1, 2 * xi) - 2 * Fr(1, 8 * xi) == Fr(1, 4 * xi)          # a label that is good for x
            assert 4 * xi * lam_ * math.log1p(-1 / (4 * xi)) <= -lam_          # no good label among 4 xi lambda
            assert Fr(8 * xi * c0 * lam_, 32 * xi * c0 * lam_ ** 2) == Fr(1, 4 * lam_)   # Markov: congruent pivots
            assert 32 * xi * c0 * lam_ ** 2 + 1 <= 8 * xi ** 2                 # at most 8 xi^2 stored pivots to try
    assert Fr(16, 9 * 4) < Fr(1, 2)                                            # Proposition E.1: Y >= E Y/4 if E Y >= 4
    return {'p': (lo, hi), 'beta': beta(hi), 'alpha': alpha(hi), 'first_n': first_n, 'grid': len(grid),
            'tau_250': tau_250, 'lam_250': lam_250, 'short': cases}


# ---------------------------------------------------------------- 3. Appendix F
def space_parameters(m, log2_m_bounds):
    """L, b, B, D of Appendix F for l = m coordinates; log2_m_bounds = (lo, hi) with lo <= log2 m <= hi."""
    L = 1 << (m - 1).bit_length()                            # the power of two with m <= L < 2m
    assert m <= L < 2 * m
    lo, hi = log2_m_bounds
    b_lo, b_hi = math.isqrt(int(m * lo) // 16), math.isqrt(int(m * hi) // 16)   # floor(sqrt(m log2 m)/4)
    assert b_lo == b_hi, m
    b = b_lo
    t = m // b
    return L, b, t, (t - 1) * (L.bit_length() - 1)


def polynomial_space():
    """L <= 2^b, D >= 7b and B(B+1)L <= 4 l^3 for 144 <= l <= 5000 and for l = 2^e, 8 <= e <= 400."""
    assert 2 * math.log2(3) < 16 / 5 < 7 / 2                 # 4^(b log2 3) <= 2^(16b/5) <= 2^(D/2) for D >= 7b
    checked = 0
    cases = [(m, (math.log2(m) - 1e-9, math.log2(m) + 1e-9)) for m in range(144, 5001)]
    cases += [(1 << e, (e, e)) for e in range(8, 401)]
    for m, bounds in cases:
        try:
            L, b, t, d = space_parameters(m, bounds)
        except AssertionError:                               # sqrt(m log2 m)/4 too close to an integer for floats
            continue
        assert b >= 1 and t >= 2
        assert L.bit_length() - 1 <= b and d >= 7 * b, m     # L <= 2^b, D >= 7b
        assert t * (t + 1) * L <= 4 * m ** 3
        assert m * bounds[0] >= 16 * b * b                   # (l/b) log2 l >= 16 b
        checked += 1
    assert checked >= len(cases) - 5
    return checked


def chunk_decoder(trials=160):
    """The addresses and the decoder of Lemma F.1 on small keys: b, B, L are free small parameters
    here (the lemma fixes them as functions of l; its argument does not use these values)."""
    stats = {'keys': 0, 'inputs': 0, 'most candidates minus (B+1)': -10**9}
    while stats['keys'] < trials:
        b = random.choice([3, 4]); B = random.choice([2, 3]); L = random.choice([2, 4])
        free = random.choice([0, 1, 2]); l = b * B + free
        kind = random.choice(['uniform', 'near powers of two', 'clustered', 'small'])
        if kind == 'uniform':
            w = [random.randrange(1, 1 << l) for _ in range(l)]
        elif kind == 'near powers of two':
            w = [max(1, (1 << i) + random.randint(-2, 2)) for i in range(l)]; random.shuffle(w)
        elif kind == 'clustered':
            w = [random.choice([1, 2, 3, 1000, 1001, 1005, 10**6, 10**6 + 3]) * random.randint(1, 40) for _ in range(l)]
        else:
            w = [random.randint(1, 30) for _ in range(l)]
        blocks = [w[i * b:(i + 1) * b] for i in range(B)]; tail = w[B * b:]
        # the masks of every block sorted by their sums; chunk number c holds the ranks cL .. cL + L - 1
        tables = []
        for weights in blocks:
            sums = subset_sums(weights)
            order = [int(i) for i in np.argsort(sums, kind='stable')]
            tables.append([(int(sums[i]), i) for i in order])
        if any(len({sm for sm, _ in tb}) < len(tb) for tb in tables):
            continue                                         # two masks of a block with the same sum: a collision
        stats['keys'] += 1
        chunks = lambda i, c: tables[i][c * L:(c + 1) * L]
        width = lambda ch: ch[-1][0] - ch[0][0]
        n_chunks = (1 << b) // L
        assert all(width(chunks(i, c)) >= L - 1 for i in range(B) for c in range(n_chunks))
        tail_sums = subset_sums(tail)

        def candidates(high, low_chunks, target, free_mask):
            """What the decoder computes from an address and a target, before its search."""
            wmax = max(width(ch) for ch in low_chunks)
            rho = target - int(tail_sums[free_mask]) - sum(ch[0][0] for ch in low_chunks)
            cand = [c for c in range(n_chunks) if width(chunks(high, c)) >= wmax
                    and any(rho - (B - 1) * wmax <= sm <= rho for sm, _ in chunks(high, c))]
            return cand, rho, wmax

        def decode(address, target, excluded=None):
            high, numbers, c, o, free_mask = address
            low = [i for i in range(B) if i != high]
            low_chunks = [chunks(i, cn) for i, cn in zip(low, numbers)]
            cand, _, _ = candidates(high, low_chunks, target, free_mask)
            if c >= len(cand):
                return set()
            high_sum, high_mask = chunks(high, cand[c])[o]
            found = set()
            for choice in itertools.product(range(L), repeat=B - 1):          # the search over L^(B-1) choices
                total = high_sum + int(tail_sums[free_mask]) + sum(ch[k][0] for ch, k in zip(low_chunks, choice))
                if total != target:
                    continue
                x = (free_mask << (B * b)) | (high_mask << (high * b))
                for i, ch, k in zip(low, low_chunks, choice):
                    x |= ch[k][1] << (i * b)
                if x != excluded:
                    found.add(x)
            return found

        all_sums = subset_sums(w)
        addresses = set()
        for x in range(1 << l):
            masks = [(x >> (i * b)) & ((1 << b) - 1) for i in range(B)]; free_mask = x >> (B * b)
            ranks = [next(r for r, (_, mk) in enumerate(tables[i]) if mk == masks[i]) for i in range(B)]
            widths = [width(chunks(i, ranks[i] // L)) for i in range(B)]
            high = max(range(B), key=lambda i: (widths[i], -i))                 # the first block with the widest chunk
            low = [i for i in range(B) if i != high]
            numbers = tuple(ranks[i] // L for i in low)
            target = int(all_sums[x])
            cand, rho, wmax = candidates(high, [chunks(i, cn) for i, cn in zip(low, numbers)], target, free_mask)
            high_sum = tables[high][ranks[high]][0]
            assert rho - (B - 1) * wmax <= high_sum <= rho and widths[high] >= wmax
            assert ranks[high] // L in cand and len(cand) <= B + 1
            stats['most candidates minus (B+1)'] = max(stats['most candidates minus (B+1)'], len(cand) - (B + 1))
            address = (high, numbers, cand.index(ranks[high] // L), ranks[high] % L, free_mask)
            got = decode(address, target)
            assert x in got and all(int(all_sums[y]) == target for y in got)
            assert x not in decode(address, target, excluded=x)
            other = target + random.choice([-3, -1, 1, 2, 7])                   # a wrong target: only verified outputs
            assert all(int(all_sums[y]) == other for y in decode(address, other))
            addresses.add(address); stats['inputs'] += 1
        assert len(addresses) <= B * (B + 1) * L * n_chunks ** (B - 1) * (1 << (l - B * b))
    assert stats['most candidates minus (B+1)'] <= 0
    return stats


# ---------------------------------------------------------------- 4. structure
def subset_sums(values):
    sums = np.zeros(1, dtype=np.int64)
    for v in values:
        sums = np.concatenate([sums, sums + v])          # position = index of the subset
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
    zeta = (64 * n) ** 2
    e_n = sum(eta)
    # display (3) and its proof: F + e_n integers of 0..s_n are not subset sums, eta_i <= F + e_n, A < 2nF
    assert s_n + 1 - len(np.unique(sums)) == F + e_n >= 0 and max(eta) <= F + e_n
    assert 1 <= A <= 2 * n * (F + e_n) - e_n < 2 * n * F and e_n < 0
    stats['display (3)'] += 1
    if N < 8 * A:
        assert N < 16 * A and F * zeta > N                                    # Lemma 3.5: the instance itself, M' = N
        return
    l = next(k for k in range(1, n + 1) if 8 * A <= (1 << k) < 16 * A)
    Q = 1 << l
    e = list(itertools.accumulate(eta))
    pre = subset_sums(a[:l])
    if e[l - 1] < 0:                                                          # Lemma 3.4, first case
        q = sum(a[:l]) + 1
        assert q < Q and int(pre.max()) < q
        stats['Lemma 3.4, prefix'] += 1
    else:                                                                     # Lemma 3.4, second case
        assert l < n and sum(eta[l:]) < 0                                     # as e_n < 0 <= e_l
        carry = {j: a[j] - sum(a[l:j]) for j in range(l, n)}                  # 0-based j is position j+1 of the paper
        assert all(c - Q == eta[i] - sum(eta[l:i]) for i, c in carry.items())  # display (4)
        assert all(abs(c - Q) <= A for c in carry.values())
        j = next(i for i in range(l, n) if eta[i] < 0); q = carry[j]         # the first negative eta_j with j > l
        assert all(eta[i] >= 0 for i in range(l, j)) and q < Q                # the claim of the proof
        assert Q - A <= q < Q and sum(a[:l]) <= Q - 1 + A < 2 * q
        stats['Lemma 3.4, carry'] += 1
        order = np.argsort(pre % q, kind='stable')
        res = pre % q
        for r1, r2 in zip(order, order[1:]):
            if res[r1] != res[r2]:
                continue
            lo, hi = (r1, r2) if pre[r1] <= pre[r2] else (r2, r1)
            diff = int(pre[hi] - pre[lo])
            assert diff in (0, q)
            if diff == q:                                                     # lift: phi^1 of lo against phi^0 of hi
                assert int(pre[lo]) + a[j] == int(pre[hi]) + sum(a[l:j])
                stats['lifted'] += 1
    # Lemma 3.5
    if l == n:
        assert N < 16 * A and F * zeta > N                                    # the instance itself, M' = N
        return
    Mp = 2 * Q
    assert min(N, 16 * A) <= Mp < 32 * A
    seg = sums.reshape(N // Q, Q)
    unions = np.sort(np.concatenate([seg[:-1], seg[1:]], axis=1), axis=1)
    fvals = 2 * Q - 1 - (np.diff(unions, axis=1) != 0).sum(axis=1)       # surplus of each union of adjacent segments
    # the links of the proof: the subsets with the same sum, ordered by index, each linked to the next
    order = np.argsort(sums, kind='stable')
    same = sums[order[1:]] == sums[order[:-1]]
    first, second = order[:-1][same], order[1:][same]
    assert len(first) == F and np.all(second - first <= A) and A < Q      # F links, each within A indices
    s1, s2 = first // Q, second // Q                                     # their segments
    assert np.all(s2 - s1 <= 1)                                          # each link lies in a union of adjacent segments
    inner = np.bincount(s1[s1 == s2], minlength=N // Q)
    cross = np.bincount(s1[s1 != s2], minlength=N // Q)[:-1]
    assert np.all(inner[:-1] + cross + inner[1:] <= fvals)              # a union holds at most as many links as its surplus
    best = int(fvals.max())
    assert best * N > F * Q                                              # one union has surplus above F Q / N
    assert 4 * n * F * Q > A * Mp and A * zeta > 4 * n * Mp              # F Q/N > A M'/(4nN) > M'^2/(zeta N)
    assert best * zeta * N > Mp * Mp
    for nu in random.sample(range(N // Q - 1), min(6, N // Q - 1)):
        union = sums[nu * Q:(nu + 2) * Q]
        hi = nu + 1                                                           # the high part of segment nu + 1
        j = l + (hi & -hi).bit_length() - 1                                   # 0-based position of the bit that switches on
        lifted = subset_sums(list(a[:l]) + [a[j] - sum(a[l:j])])
        shift = int(union.min()) - int(lifted.min())
        assert sorted((union - shift).tolist()) == sorted(lifted.tolist())   # the sums of (a_1..a_l, c_j), shifted
    stats['Lemma 3.5'] += 1


def structure(max_n=7, random_trials=4000):
    stats = {'display (3)': 0, 'Lemma 3.4, prefix': 0, 'Lemma 3.4, carry': 0, 'lifted': 0, 'Lemma 3.5': 0}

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
    assert stats['Lemma 3.4, carry'] > 1000 and stats['lifted'] > 1000 and stats['Lemma 3.5'] > 1000
    return stats


# ---------------------------------------------------------------- 5. samplers
def samplers(trials=200):
    checked = halves = 0
    for trial in range(trials):
        l = 6 + trial % 8                                 # l = 6..13, odd and even
        M = 1 << l
        q = random.randint(M // 2 + 1, M - 1)             # q < M <= 2q, as at the end of Section 2 and in the proof of Theorem 3.3
        if trial % 3 == 0:
            w = [((1 << i) + random.randint(0, 2)) % q for i in range(l)]
        else:
            w = [random.randrange(q) for _ in range(l)]
        integer_sums = subset_sums(w)
        f = np.bincount(integer_sums % q, minlength=q)
        E = (f - 1).astype(float)
        F = M - int(np.count_nonzero(f))
        assert F >= M - q >= 1
        t = np.arange(q)
        phase = np.exp(2j * np.pi * np.outer(t, np.arange(q)) / q)
        X = phase @ E
        factors = np.array([1 + np.exp(2j * np.pi * t * wi / q) for wi in w])      # l x q
        mass = float((E * E).sum())
        # display (1) and Lemma 2.1 of Section 2, with Parseval's identity
        assert abs(X[0] - (M - q)) < 1e-6 and np.allclose(X[1:], factors.prod(axis=0)[1:], atol=1e-6)
        assert abs(float((np.abs(X) ** 2).sum()) - q * mass) < 1e-6 * q * mass
        assert float(np.abs(E).sum()) <= 2 * F and mass >= F and 2 * float((E[f >= 2] ** 2).sum()) >= mass
        assert np.all(np.abs(X) <= 2 * F + 1e-6)
        assert np.allclose(phase.conj().T @ X / q, E, atol=1e-6)                   # inverse Fourier transform
        gamma = 1
        while gamma < F:
            gamma *= 2
        if gamma >= 2 * F:
            gamma //= 2
        assert F <= gamma < 2 * F
        # Theorem 2.2: Lambda = 8 Gamma, cap ceil(12 sqrt(Gamma))
        lam = 8 * gamma
        assert np.all(np.abs(X) <= lam / 4 + 1e-6)                                 # nothing is clipped
        flag = mass / lam ** 2
        assert flag > 1 / (128 * gamma) and 1 / math.ceil(12 * math.sqrt(gamma)) <= math.sqrt(flag)
        # proof of Theorem 4.1: the amplitudes X_t/(8 Gamma) on the t below 2^ceil(log2 q) = M set the flag with
        # probability at least 1/(256 Gamma), and X_t is the real number prod 2 cos(pi t beta_i/q) times a phase
        a = q * mass / (lam ** 2 * M)
        assert 1 / (256 * gamma) <= a <= 1
        rho = np.array([2 * np.cos(np.pi * t * wi / q) for wi in w]).prod(axis=0)
        assert np.allclose(X[1:], (rho * np.exp(1j * np.pi * t * sum(w) / q))[1:], atol=1e-6)
        # proof of Theorem 5.1: the two halves I_0 (the first floor(l/2) coordinates) and I_1
        H = [list(range(l // 2)), list(range(l // 2, l))]
        Kj = [1 << len(H[0]), 1 << len(H[1])]; K = Kj[1]
        W = [factors[idx].prod(axis=0) for idx in H]            # W_j(t) = sum over y in I_j of omega^(t g(y))
        injective = True
        for j in (0, 1):
            values = np.bincount(subset_sums([w[i] for i in H[j]]) % q, minlength=q)
            assert np.allclose(W[j], phase @ values, atol=1e-6)
            injective &= int(values.max()) <= 1
        if injective:                                           # the sums of each half are distinct modulo q: the prepared state has norm 1
            assert abs(sum(float((np.abs(Wj) ** 2).sum()) for Wj in W) - q * (Kj[0] + Kj[1])) < 1e-6 * q * M
            halves += 1
        c = np.ones(q); c[0] = (M - q) / M                      # X_t = c_t W_0(t) W_1(t), t = 0 included
        assert np.allclose(c * W[0] * W[1], X, atol=1e-6) and 0 < c[0] < 1
        absW = np.abs(np.array(W))                              # |W_0(t)| and |W_1(t)|
        smaller = absW.min(axis=0)
        # the key inequality c_t min_j |W_j(t)| <= sqrt(c_t |X_t|) <= sqrt(|X_t|), t = 0 included
        assert np.all(c * smaller <= np.sqrt(c * np.abs(X)) + 1e-6) and np.all(c <= 1)
        # a factor 1 + omega^m vanishes exactly when 2m = q modulo 2q; then X_t = 0, and the index j(t) = 1 - i
        # for a vanishing factor of half i makes the loaded factor c_t W_i(t) zero
        vanishing = 2 * (np.outer(np.array(w, dtype=np.int64), t) % q) == q      # l x q, decided exactly
        assert np.all(np.abs(factors)[~vanishing] >= 2 / q - 1e-9)               # the other factors are at least 2/q
        for i in (0, 1):
            zero = vanishing[H[i]].any(axis=0)
            assert np.all(np.abs(X[zero]) < 1e-6) and np.all(absW[i][zero] < 1e-6)
        # every admissible index, |W_(1-j)(t)| <= 2 min_j |W_j(t)|, gives a loaded factor c_t |W_(1-j)(t)| <= 2 sqrt(|X_t|)
        for j in (0, 1):
            admissible = absW[1 - j] <= 2 * smaller + 1e-9
            loaded = c * absW[1 - j]
            assert np.all(loaded[admissible] <= 2 * np.sqrt(np.abs(X[admissible])) + 1e-6)
        lam2 = 4 * math.sqrt(2 * gamma)                         # Lambda = 4 sqrt(2 Gamma)
        assert np.all(2 * np.sqrt(np.abs(X)) <= lam2 / 2 + 1e-6)    # |X_t| <= 2 Gamma: nothing is clipped
        flag2 = mass / (lam2 ** 2 * (Kj[0] + Kj[1]))
        assert flag2 >= 1 / (128 * K) - 1e-12 and 1 / math.ceil(12 * math.sqrt(K)) <= math.sqrt(flag2) + 1e-12
        # Lemma C.1(b): the integer key with the s = floor(log2 l) + 1 appended numbers 2^i q, 2^i <= l
        s = l.bit_length()                                                         # floor(log2 l) + 1
        assert 1 << (s - 1) <= l < 1 << s and int(integer_sums.max()) < l * q
        hat = subset_sums(w + [q << i for i in range(s)])                         # position x + M y
        assert len(hat) == (1 << s) * M <= 2 * l * M
        mu = integer_sums // q                                                     # the quotients, 0 <= mu < l
        assert np.all((0 <= mu) & (mu < l))
        completion = np.arange(M) + M * (l - mu)                                   # y = l - mu in [1, l]
        assert np.array_equal(hat[completion], integer_sums % q + l * q)           # one sum v + l q per residue v
        assert len(hat) - len(np.unique(hat)) >= F                                 # the surplus does not decrease
        x_part = np.arange(len(hat)) % M
        assert np.array_equal(hat % q, integer_sums[x_part] % q)                   # equal values project to equal residues
        assert len(np.unique(hat * M + x_part)) == len(hat)                        # of different inputs
        checked += 1
    assert halves >= trials // 20
    return checked, halves


def general_sampler(trials=400):
    """Section 2 in general: an additive function into G = Z_{q_1} x ... x Z_{q_k} given by lists L_1..L_m of
    elements of G; an input picks one element from every list, and its value is their sum."""
    checked = sampled = segments = 0
    for trial in range(trials):
        qs = [random.randint(2, 6) for _ in range(random.randint(1, 3))]
        size = math.prod(qs)
        lists, M = [], 1
        while M < size or len(lists) < 2 or (M <= 2 * size and random.random() < 0.5):
            lists.append([tuple(random.randrange(q) for q in qs) for _ in range(random.randint(1, 4))])
            M *= len(lists[-1])
        zero = (0,) * len(qs)

        def counts(some):
            f = np.zeros(qs, dtype=np.int64)
            for choice in itertools.product(*some):
                f[tuple(sum(c[j] for c in choice) % q for j, q in enumerate(qs))] += 1
            return f

        f = counts(lists)
        E = (f - 1).astype(float)
        F = M - int(np.count_nonzero(f))
        mass = float((E * E).sum())
        X = np.conj(np.fft.fftn(E))                         # X_t = sum over v of E_v chi_t(v)
        grid = np.meshgrid(*[np.arange(q) for q in qs], indexing='ij')
        product = np.ones(qs, dtype=complex)
        for L in lists:                                     # one factor for every list: the sum of chi_t(a) over a in L
            product *= sum(np.exp(2j * np.pi * sum(grid[j] * a[j] / q for j, q in enumerate(qs))) for a in L)
        assert abs(product[zero] - M) < 1e-6 * M            # at t = 0 the product is the number of inputs
        product[zero] = M - size
        assert np.allclose(X, product, atol=1e-6)           # the product formula for t != 0, and X_0 = M - |G|
        assert abs(float((np.abs(X) ** 2).sum()) - size * mass) <= 1e-6 * max(1.0, size * mass)     # Parseval
        assert M >= size                                    # at least |G| inputs: display (1) and |X_t| <= 2F
        assert float(np.abs(E).sum()) <= 2 * F and mass >= F and 2 * float((E[f >= 2] ** 2).sum()) >= mass
        assert np.all(np.abs(X) <= 2 * F + 1e-6)
        if F >= 1:                                          # Theorem 2.2: Lambda = 8 Gamma, cap ceil(12 sqrt(Gamma))
            gamma = 1 << (F.bit_length() - 1)
            gamma = gamma if gamma >= F else 2 * gamma
            assert F <= gamma < 2 * F
            flag = mass / (8 * gamma) ** 2
            assert np.all(np.abs(X) <= 2 * gamma + 1e-6) and flag > 1 / (128 * gamma)
            assert 1 / math.ceil(12 * math.sqrt(gamma)) <= math.sqrt(flag)
            sampled += 1
        if M > size:                                        # Corollary 2.3: the shortest initial segment with more than |G| inputs
            part, count = 0, 1
            while count <= size:
                count *= len(lists[part]); part += 1
            assert size < count <= size * max(len(L) for L in lists)
            assert 1 <= count - int(np.count_nonzero(counts(lists[:part]))) <= count
            segments += 1
        checked += 1
    assert sampled >= trials // 2 and segments >= trials // 2
    return checked, sampled, segments


# ---------------------------------------------------------------- 6. the table
def primes_between(lo, hi):
    return [p for p in range(max(lo, 2), hi + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def short_relations(planted_runs=30, compared_runs=8):
    """The first step of Lemma 3.1 on small blocks: the deterministic sweep over the h cyclic windows W_s of
    floor(h/2) coordinates. Every vector it reports is a short relation, it reports one whenever a planted short
    relation exists, and on random small weights it reports one exactly when an exhaustive search finds one."""
    def vectors(coords, d):
        for size in range(d + 1):
            for pos in itertools.combinations(coords, size):
                for signs in itertools.product((-1, 1), repeat=size):
                    yield dict(zip(pos, signs))

    def value(weights, vec):
        return sum(s * weights[i] for i, s in vec.items())

    def sweep(weights, h, d):
        for s in range(h):
            inside = [(s + i) % h for i in range(h // 2)]                  # the window W_s
            outside = [i for i in range(h) if i not in inside]
            listed = {}
            for vec in vectors(inside, d):
                v = value(weights, vec)
                if vec and v == 0:
                    return vec                                              # a listed non-zero vector of value 0
                if v not in listed or (not listed[v] and vec):
                    listed[v] = vec                                         # one vector per value, a non-zero one if possible
            for vec in vectors(outside, d):
                if vec and -value(weights, vec) in listed:                  # a non-zero vector outside the window
                    return {**listed[-value(weights, vec)], **vec}
        return None

    def exists(weights, h, d):                                              # exhaustive search for a short relation
        return any(vec and value(weights, vec) == 0 for vec in vectors(range(h), 2 * d))

    planted = compared = found = 0
    for h, d, support in ((10, 2, 4), (10, 2, 3), (12, 2, 2), (9, 1, 2), (12, 3, 6), (12, 3, 5), (11, 2, 4),
                          (8, 2, 4), (7, 1, 1)):
        for _ in range(planted_runs):
            while True:                                                     # 30-bit weights with a relation of this support
                w = [random.getrandbits(30) | 1 for _ in range(h)]
                pos = random.sample(range(h), support)
                if support == 1:
                    w[pos[0]] = 0                                           # a zero weight is a short relation
                    break
                signs = [1] * ((support + 1) // 2) + [-1] * (support // 2)
                rest = sum(s * w[i] for s, i in zip(signs[:-1], pos[:-1]))
                if rest > 0:
                    w[pos[-1]] = rest                                       # the last sign is -1
                    break
            relation = sweep(w, h, d)
            assert relation is not None and 1 <= len(relation) <= 2 * d and value(w, relation) == 0, (h, d, support)
            planted += 1
        for _ in range(compared_runs):                                      # small weights: relations by chance or none
            w = [random.randint(1, 1 << random.choice((4, 6, 8, 10, 12, 16))) for _ in range(h)]
            relation = sweep(w, h, d)
            assert (relation is not None) == exists(w, h, d), (h, d, w)
            if relation is not None:
                assert 1 <= len(relation) <= 2 * d and value(w, relation) == 0
                found += 1
            compared += 1
    assert 0 < found < compared
    return planted, compared, found


def table(trials=240, labels=8):
    found = total = returned = collisions = 0
    ratio = []
    # (l, h, d, relation): (12,12,1) is a block of all coordinates; (12,8,2) has R^2 > K/h; d = 0 is the
    # ordinary table; with relation the block has two subsets with the same sum, which differ in all
    # h > 2d elements
    for l, h, d, relation in ((14, 10, 1, False), (16, 12, 1, False), (12, 12, 1, False), (12, 8, 2, False),
                              (12, 6, 0, False), (14, 10, 1, True)):
        K = 1 << h; M = 1 << l; R = math.comb(h, d)
        while True:
            w = [random.getrandbits(l + 6) | 1 for _ in range(l)]
            if relation:
                w[h - 1] = sum(w[:h // 2]) - sum(w[h // 2:h - 1])
            pivot_sums = subset_sums(w[:h])
            distinct = len(np.unique(pivot_sums))
            if relation and w[h - 1] > 0 and len(set(w[:h])) == h and distinct < K:
                break                                           # positive, pairwise different: no relation of support <= 2
            if not relation and distinct == K:                  # the block is injective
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
        y = max(2, -(-K // R))                                  # P' is a prime in [R', 2R'], R' = max{2, ceil(K/R)}
        U_all = primes_between(y, 2 * y)
        for _ in range(trials // 3):
            P, U = random.choice(P_all), random.choice(U_all); Qs = P * U
            assert K <= Qs <= 8 * K
            js = [random.randrange(P) for _ in range(labels)]
            stored = []; clash = None
            for j in js:
                ranks = np.nonzero(pivot_sums % P == j)[0]
                values = pivot_sums[ranks]
                order = np.argsort(values, kind='stable')
                same = np.nonzero(np.diff(values[order]) == 0)[0]
                if len(same):
                    clash = (int(ranks[order[same[0]]]), int(ranks[order[same[0] + 1]]))
                stored.append(dict(zip(values.tolist(), ranks.tolist())))
            if clash:                                           # two stored pivots with the same sum: a collision is returned
                assert relation and clash[0] != clash[1] and pivot_sums[clash[0]] == pivot_sums[clash[1]]
                collisions += 1
                continue
            x = [random.getrandbits(1) for _ in range(l)]
            s = g(x); hit = False
            for j, pivots in zip(js, stored):                   # parts (1) and (2), integer target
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
            r = random.randrange(Qs); V = 0                     # part (3), residue target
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
    assert coverage >= 0.95 and 0.8 <= mean_ratio <= 1.2 and collisions >= 5, (coverage, mean_ratio, collisions)
    return coverage, mean_ratio, returned, collisions


# ---------------------------------------------------------------- 7. examples
def examples():
    """The worked examples of Sections 1 to 3."""
    def modular(numbers, q):
        f = np.bincount(subset_sums(numbers) % q, minlength=q)
        return f, f - 1, 2 ** len(numbers) - int(np.count_nonzero(f))

    f, E, F = modular([1, 2, 3], 7)                         # Figure 1
    assert sorted(subset_sums([1, 2, 3]).tolist()) == [0, 1, 2, 3, 3, 4, 5, 6]
    assert f.tolist() == [1, 1, 1, 2, 1, 1, 1] and E.tolist() == [0, 0, 0, 1, 0, 0, 0] and F == 1
    omega = np.exp(2j * np.pi / 7)
    counts_hat = np.array([sum(f[v] * omega ** (t * v) for v in range(7)) for t in range(7)])
    excess_hat = np.array([sum(E[v] * omega ** (t * v) for v in range(7)) for t in range(7)])
    assert abs(counts_hat[0] - 8) < 1e-9 and abs(excess_hat[0] - 1) < 1e-9
    assert np.allclose(np.abs(counts_hat[1:]), 1) and np.allclose(np.abs(excess_hat), 1)
    for t in range(1, 7):                                   # (1 + w^t)(1 + w^2t)(1 + w^3t) = w^3t
        product = (1 + omega ** t) * (1 + omega ** (2 * t)) * (1 + omega ** (3 * t))
        assert abs(product - omega ** (3 * t)) < 1e-9 and abs(excess_hat[t] - product) < 1e-9
    f, E, F = modular([1, 1, 1], 7)                         # the second example of Section 2
    assert f.tolist() == [1, 3, 3, 1, 0, 0, 0] and E.tolist() == [0, 2, 2, 0, -1, -1, -1] and F == 4
    assert int(np.abs(E).sum()) <= 2 * F                    # display (1)
    assert int((E[f >= 2] ** 2).sum()) >= int(E[f >= 2].sum()) == F >= int((E[f == 0] ** 2).sum())
    part = (1, 0, 1, 1)                                     # Section 3: radius 1 on a block of four numbers
    ways = {''.join(str(b ^ (i == k)) for i, b in enumerate(part)) for k in range(4)}
    assert ways == {'0011', '1111', '1001', '1010'} and len(ways) == math.comb(4, 1)
    a = [1, 2, 4, 7]                                        # Section 3: the first three numbers and q = 7
    assert sum(a) < 2 ** 4 - 1 and sum(abs(x - 2 ** i) for i, x in enumerate(a)) == 1
    assert 8 * 1 <= 2 ** 3 < 16 * 1                         # l = 3 in Lemma 3.4
    assert (1 + 2 + 4) % 7 == 0 % 7 and (1 + 2 + 4) - 0 == a[3]
    assert f_value(subset_sums(a)) == 1                     # {1, 2, 4} and {7} are the only collision
    return 4


if __name__ == '__main__':
    print('exponents with QRACM: Theorem 5.2(a) costs 11/40, with the two halves for l = 4..3000; Theorem 5.2(b) costs '
          '11/50 and the conditions on T for n = 100..3000 (%d values); the error bounds and the cap of Theorem 5.1 for '
          'l = 7..3000' % exponents_qracm())
    e = exponents_ordinary_memory()
    print('exponents without QRACM: p* in (%.12f, %.12f), beta < %.6f < 0.36, alpha < %.6f < 0.281; identities of '
          'Theorems 3.3 and 3.6, also with floors (Theorem 3.6 for every n from %d to 3000); the cyclic windows of the '
          'search for short relations '
          'and the radius floor(ph) of Lemma 3.1, and the constants of its proof; the birthday bound of Proposition 3.2'
          % (float(e['p'][0]), float(e['p'][1]), float(e['beta']), float(e['alpha']), e['first_n']))
    print('classical case: Corollary 3.7, 1/2 + alpha < 0.781, also with the floor of the proof for n = 10..3000; a sum '
          'of at most 2^n - 5n 2^(0.781n) puts an instance above the threshold for n = 1..3000')
    print('short runs: Theorem 4.1 on %d values of p in (0, p*]; p = 1/250 gives tau <= %.6f <= 0.33 and '
          'gamma <= %.6f <= 1/75; Lemma A.1 in %d cases' % (e['grid'], float(e['tau_250']), float(e['lam_250']), e['short']))
    print('polynomial space: the parameters of Appendix F for %d values of l (144..5000 and 2^8..2^400): L <= 2^b, '
          'D >= 7b, B(B+1)L <= 4 l^3' % polynomial_space())
    g = chunk_decoder()
    print('polynomial space: addresses and decoder of Lemma F.1 on %d small keys, %d inputs: every input decoded '
          'from its address, at most B + 1 candidate chunks, addresses within the bound' % (g['keys'], g['inputs']))
    s = structure()
    print('structure: display (3) on %d instances; Lemma 3.4 on %d instances with a PESS prefix and %d with a carry modulus, '
          '%d modular collisions lifted; Lemma 3.5 on %d instances'
          % (s['display (3)'], s['Lemma 3.4, prefix'], s['Lemma 3.4, carry'], s['lifted'], s['Lemma 3.5']))
    print('samplers: display (1), Lemma 2.1, Theorem 2.2, the amplitudes of Theorem 4.1, the completion of '
          'Lemma C.1(b) and the two halves of Theorem 5.1 on %d modular keys (the sums of both halves distinct '
          'modulo q on %d of them)' % samplers())
    print('samplers in general: the product formula, Parseval and display (1) on %d additive functions into products of '
          'cyclic groups; the constants of Theorem 2.2 on %d of them, the initial segment of Corollary 2.3 on %d'
          % general_sampler())
    print('short relations (Lemma 3.1, first step): the sweep over the cyclic windows finds a short relation on all %d '
          'blocks with a planted one, and on %d blocks with small weights it agrees with an exhaustive search (%d of them '
          'with a short relation); every reported vector is a short relation' % short_relations())
    c, r, k, col = table()
    print('table (Lemma 3.1): %d returned inputs, all with the target value; a fixed input is found in %.1f%% of the trials '
          'with 8 labels; addresses for a random residue / expected number = %.3f; a collision returned in %d trials'
          % (k, 100 * c, r, col))
    print('examples: Figure 1 and the numbers 1, 1, 1 of Section 2, the four ways to store 1011 and the instance '
          '(1, 2, 4, 7) of Section 3 (%d examples)' % examples())
    print('PASS')
