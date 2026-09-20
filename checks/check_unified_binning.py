"""Exact finite sanity checks for unified binning and its rounded schedule.

Uses the standard library and writes only a JSON report to stdout. These are
finite examples and arithmetic regression checks, not a proof of the lemma,
Lean verification, or a simulation of the quantum search machinery.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from math import comb, isqrt


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def floor_root_ratio(numerator, denominator, degree):
    """Largest integer x with denominator*x**degree <= numerator."""
    require(numerator >= 0 and denominator > 0 and degree > 0, "root domain")
    lo, hi = 0, 1
    while denominator * hi**degree <= numerator:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if denominator * mid**degree <= numerator:
            lo = mid
        else:
            hi = mid
    return lo


def compositions(total, slots):
    """Every weak ordered composition, including zero-load buckets."""
    if slots == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in compositions(total - first, slots - 1):
                yield (first,) + tail


def inspect_partition(selected, loads, P, h, gamma, counts):
    """Check deterministic discard/CS implications on one bucket partition."""
    p, L, N = len(selected), sum(selected), sum(loads)
    require(2 <= P <= p <= 2 * P and P * h <= N, "partition domain")
    require(all(h * y <= b for y, b in zip(selected, loads)), "group load")
    K = max(1, L // (8 * P))
    cap = Q(16 * (gamma + 2) * N, P)
    C = sum(y * b for y, b in zip(selected, loads))
    M = sum(y * y for y in selected)
    counts["partitions"] += 1
    underpopulated = sum(y for y in selected if y < K)
    require(underpopulated <= p * (K - 1) <= Q(p * L, 8 * P) <= Q(L, 4),
            "integer underpopulation mass, including K=1")
    if C > Q(4 * (gamma + 2) * L * N, P) or M > 4 * (L + Q(gamma * L * L, P)):
        counts["outside_joint_event"] += 1
        return False
    counts["inside_joint_event"] += 1
    oversized = sum(y for y, b in zip(selected, loads) if b > cap)
    good = [(y, b) for y, b in zip(selected, loads) if b <= cap and y >= K]
    mass = sum(y for y, _ in good)
    J = len(good)
    require(4 * oversized <= L and 4 * underpopulated <= L, "discard mass")
    require(2 * mass >= L and mass * mass <= J * M, "retained mass / CS")
    require(Q(J) >= Q(L * L, 16) / (L + Q(gamma * L * L, P)), "CS count")
    require(Q(J) >= Q(min(L, P), 16 * (gamma + 1)), "useful-bin count")
    require(all(K * h <= b for _, b in good), "supplied groups feasible")
    rho = min(Q(1), Q(L, P)) / (64 * (gamma + 1))
    require(Q(J, 2 * p) >= rho, "conditional fixed-prime trial success")
    counts["oversized_discard_examples"] += oversized > 0
    counts["underpopulated_discard_examples"] += underpopulated > 0
    counts["both_discard_examples"] += oversized > 0 and underpopulated > 0
    return True


def check_partitions():
    counts = Counter()
    for p in range(2, 7):
        for L in range(1, 9):
            for selected in compositions(L, p):
                for P in range(max(2, (p + 1) // 2), p + 1):
                    for gamma in (0, 1, 40):
                        for background in (tuple(1 for _ in range(p)),
                                           (4 * p,) + (0,) * (p - 1)):
                            loads = tuple(2 * y + b for y, b in zip(selected, background))
                            if sum(loads) < 2 * P:
                                continue
                            inspect_partition(selected, loads, P, 2, gamma, counts)
    # Larger adversarial partitions exercise both actual discard operations.
    # Gamma 0 and 1 test the deterministic inequality independently of primes;
    # Gamma 40 is within the manuscript's Gamma=20(b+1) convention.
    for P, gamma in ((64, 0), (64, 1), (1024, 40)):
        p = 2 * P - 1
        selected = (1,) * P + (0,) * (p - P)
        loads = tuple(2 * y + (10000 * P if i == 0 else 0)
                      for i, y in enumerate(selected))
        require(inspect_partition(selected, loads, P, 2, gamma, counts), "heavy-bin fixture")
    for P, gamma in ((64, 1), (1024, 40)):
        p = 2 * P
        selected = (15, 1) + (8,) * (p - 2)
        loads = tuple(2 * y + (10000 * P if i == 2 else 0)
                      for i, y in enumerate(selected))
        require(inspect_partition(selected, loads, P, 2, gamma, counts), "two-discard fixture")
    require(counts["outside_joint_event"] > 0 and counts["both_discard_examples"] > 0,
            "partition coverage")
    return dict(counts)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_prime_examples():
    counts = Counter()
    weights_cases = [(1, 2, 3, 4), (1, 1, 2, 3, 5), (-3, -1, 1, 2, 4),
                     (0, 0, 1, 2), (2, 4, 6, 8, 10, 12), (1, 2, 4, 8, 16, 32)]
    for weights in weights_cases:
        indexed_families = [[sum(weights[i] for i in range(len(weights)) if mask >> i & 1)
                             for mask in range(1 << len(weights))]]
        indexed_families += [[sum(weights[i] for i in positions)
                              for positions in combinations(range(len(weights)), q)]
                             for q in range(1, len(weights))]
        for values in indexed_families:
            counts["indexed_families"] += 1
            N, frequencies = len(values), Counter(values)
            b = max(1, (max(values) - min(values)).bit_length())
            gamma = 20 * (b + 1)
            h = 2
            while h <= N:
                eligible = sorted(v for v, f in frequencies.items() if h <= f < 2 * h)
                for L in sorted({1, len(eligible) // 2, len(eligible)} - {0}):
                    if L > len(eligible):
                        continue
                    selected_values = eligible[:L]
                    for P in range(2, N // h + 1):
                        primes = [p for p in range(P, 2 * P + 1) if is_prime(p)]
                        require(primes, "nonempty finite prime interval")
                        Cs, Ms, good = [], [], 0
                        for p in primes:
                            ys = [sum(v % p == a for v in selected_values) for a in range(p)]
                            bs = [sum(v % p == a for v in values) for a in range(p)]
                            C, M = sum(y * b for y, b in zip(ys, bs)), sum(y * y for y in ys)
                            Cs.append(C)
                            Ms.append(M)
                            if C <= Q(4 * (gamma + 2) * L * N, P) and M <= 4 * (L + Q(gamma * L * L, P)):
                                good += 1
                                inspect_partition(ys, bs, P, h, gamma, Counter())
                            counts["prime_bucketings"] += 1
                        require(Q(sum(Cs), len(primes)) <= Q((gamma + 2) * L * N, P), "finite E C")
                        require(Q(sum(Ms), len(primes)) <= L + Q(gamma * L * L, P), "finite E M")
                        require(2 * good >= len(primes), "finite good-prime fraction")
                        counts["selected_class_intervals"] += 1
                h *= 2
    return dict(counts)


def check_roots():
    cases = 0
    for degree in (4, 7):
        for denominator in range(1, 10):
            for numerator in range(257):
                # Independent linear scan for these small rational examples.
                expected = 0
                while denominator * (expected + 1)**degree <= numerator:
                    expected += 1
                require(floor_root_ratio(numerator, denominator, degree) == expected, "exact root")
                cases += 1
        for x in (1, 2, 17, 2**53 + 1, 10**40 + 7):
            for denominator in (1, 3, 10**20 + 9):
                for offset in (-1, 0, 1):
                    numerator = denominator * x**degree + offset
                    expected = x - 1 if offset < 0 else x
                    require(floor_root_ratio(numerator, denominator, degree) == expected, "root boundary")
                    cases += 1
    return cases


def check_schedule(N, L, h, counts):
    A, B, H = Q(N * N, L * h * h), Q(N**4, L**3 * h**4), Q(N, h)
    R28 = max(A**7, B**4)  # Exact representation of R**28, without floating roots.
    P = max(floor_root_ratio(N * N, L * h * h, 4),
            floor_root_ratio(N**4, L**3 * h**4, 7))
    require(1 <= L <= H and 1 <= R28 <= H**28, "R endpoint range")
    require(P**28 <= R28 < (P + 1)**28 and R28 <= (2 * P)**28, "floor R bracketing")
    require(P * h <= N, "admissible modulus without divisibility")
    counts["parameter_triples"] += 1
    counts["non_power_of_two_N"] += bool(N & (N - 1))
    counts["nondividing_h"] += N % h != 0
    if P == 1:
        require(L * h <= N, "whole-list parameters (N,L,h)")
        require(A**28 <= 2**28 * R28**3, "whole-list rate <= 2^(1/3) R")
        counts["whole_list_cases"] += 1
        counts["whole_list_multiple_groups"] += L > 1
        return
    counts["residue_cases"] += 1
    counts["L_at_least_P"] += L >= P
    counts["L_below_P"] += L < P
    require((A / P)**28 <= 2**28 * R28**3, "fourth-root search balance")
    require((B / P)**28 <= 2**28 * R28**6, "seventh-root search balance")
    K = max(1, L // (8 * P))
    require(max(Q(1), Q(L, 16 * P)) <= K <= max(Q(1), Q(L, P)), "K rounding bound")
    counts["multiple_supplied_groups"] += K > 1
    for gamma in (0, 40, 200):
        cap_factor = 16 * (gamma + 2)
        Bmax = min(N, cap_factor * N // P)
        rho = min(Q(1), Q(L, P)) / (64 * (gamma + 1))
        require(K * h <= Bmax <= N and 0 < rho <= 1, "padded domain feasibility")
        # Compare the actual padded trial/amplification proxy to the displayed
        # unified search expression by raising both positive costs to power 6.
        amplified6 = Q(Bmax**4, K**2 * h**4) / rho**3
        unified6 = max((A / P)**2, B / P)
        constant6 = cap_factor**4 * 16**2 * (64 * (gamma + 1))**3
        require(amplified6 <= constant6 * unified6, "uniform search proxy bound")
        counts["padding_and_rate_cases"] += 1


def check_schedules():
    counts = Counter()
    for N in range(2, 129):
        for h in sorted(set(range(2, min(N, 12) + 1)) | {N}):
            for L in range(1, N // h + 1):
                check_schedule(N, L, h, counts)
    # Binomial family sizes and values above floating-point integer precision.
    for N in (127, 128, 129, 1023, 1024, 1025, comb(20, 10), comb(80, 40)):
        hs = {2, 3, 5, 17, N - 1, N}
        hs |= {1 << j for j in range(1, N.bit_length())}
        for h in sorted(x for x in hs if x <= N):
            H = N // h
            for L in sorted({1, 2, 3, H // 16, H // 2, H} - {0}):
                if L <= H:
                    check_schedule(N, L, h, counts)
    for m in range(2, 17):
        N = 2**m
        for Delta in sorted({1, 2*m - 1, 2*m, 2*m + 1, N//2, N - 1}):
            if not 1 <= Delta < N:
                continue
            d = max(Q(1), Q(Delta, 2*m))
            for j in range(1, m + 1):
                h = 2**j
                L = (d.numerator + d.denominator*h - 1) // (d.denominator*h)
                if L*h > N:
                    continue
                require(L*h >= d, "frequency-scale rounding")
                R28 = max(Q(N*N, L*h*h)**7, Q(N**4, L**3*h**4)**4)
                envelope28 = max((N*N / d)**7, (N**4 / d**3)**4)
                require(R28 <= envelope28, "all-guesses excess envelope")
                counts["excess_guess_scales"] += 1
    for key in ("non_power_of_two_N", "nondividing_h", "whole_list_multiple_groups",
                "L_at_least_P", "L_below_P", "multiple_supplied_groups"):
        require(counts[key] > 0, "missing schedule coverage: " + key)
    return dict(counts)


def main():
    result = {
        "scope": "Finite exact arithmetic and bucket examples; not a proof, Lean verification, or quantum simulation.",
        "integer_root_cases": check_roots(),
        "bucket_partition_checks": check_partitions(),
        "actual_signed_and_fixed_cardinality_examples": check_prime_examples(),
        "schedule_checks": check_schedules(),
    }
    attempt_success = Q(3, 4) * Q(1, 2) * Q(3, 16)
    require(attempt_success == Q(9, 128) and attempt_success >= Q(1, 16), "attempt success")
    # Exact checks of the prescribed repetition failure against 2^-q.
    for q in range(1, 33):
        require((1 - attempt_success)**(128*q) <= Q(1, 2**q), "repetition allocation")
    result["repetition_cases"] = 32
    result["status"] = "PASS"
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
