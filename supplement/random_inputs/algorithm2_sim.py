"""Classical simulation of Algorithm 2 of notes/random-inputs on random inputs.

Exhaustive search replaces the quantum search over the ranks of L+, and the bucket and
size limits (n^4, n^8 t, n^8 t^2) are never reached at these sizes. The success frequency
is an illustration, not a measurement of the asymptotic bound Omega(n^-2).
Default: n = 20 with 2000 trials and n = 30 with 300 trials, U = 2^n, fixed seed.
"""
import argparse
import random


def next_prime(m):
    while any(m % d == 0 for d in range(2, int(m ** 0.5) + 1)):
        m += 1
    return m


def subset_sums(values):
    sums = [0]
    for v in values:
        sums += [s + v for s in sums]
    return sums  # index = bitmask of the block


def run(a, k):
    """Return a verified pair (x, y) of bitmasks over the blocks, or None."""
    t = 2 ** k
    p1, p2 = next_prime(t), next_prime(2 * t)
    L, R, T = a[:2 * k], a[2 * k:4 * k], a[4 * k:5 * k]
    sL, sR, sT = subset_sums(L), subset_sums(R), subset_sums(T)
    z = (1 << (k // 2)) - 1                      # exactly k/2 ones on T
    buckets = {}
    for v, s in enumerate(sR):
        if s % p1 == 1:
            buckets.setdefault(s % p2, []).append(v)
    stored = {}
    for u, s in enumerate(sL):
        if (s + sT[z]) % p1 == 1:
            for v in buckets.get((-s - sT[z]) % p2, []):
                key = s + sT[z] + sR[v]
                if key in stored:
                    return stored[key], (u, v, z)
                stored[key] = (u, v, z)
    for c, sc in enumerate(sT):
        if c == z:
            continue
        for u, su in enumerate(sL):
            s = su + sc
            if s % p1 != 1:
                continue
            for v in buckets.get((-s) % p2, []):
                if s + sR[v] in stored:
                    return stored[s + sR[v]], (u, v, c)
    return None


def verify(a, k, pair):
    total = lambda w: (sum(a[i] for i in range(2 * k) if w[0] >> i & 1)
                       + sum(a[2 * k + i] for i in range(2 * k) if w[1] >> i & 1)
                       + sum(a[4 * k + i] for i in range(k) if w[2] >> i & 1))
    x, y = pair
    assert x != y and total(x) == total(y), pair


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=7)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    for k, trials in ((4, 2000), (6, 300)):
        n = 5 * k
        found = 0
        for _ in range(trials):
            a = [rng.randint(1, 2 ** n) for _ in range(n)]
            pair = run(a, k)
            if pair:
                verify(a, k, pair)
                found += 1
        print(f'n={n}: found a verified pair in {found}/{trials} trials ({found / trials:.1%})')
        assert 0.03 < found / trials < 0.15, found
    print('PASS')


if __name__ == '__main__':
    main()
