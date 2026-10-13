"""Exact finite sanity checks for unified binning and its fixed global budget.

Uses the standard library and writes only a JSON report to stdout. These are
finite examples and arithmetic regression checks, not a proof of the lemma,
Lean verification, or a simulation of the quantum search machinery.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt


def require(condition, message):
    if not condition:
        raise AssertionError(message)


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


def check_scale(N, P, d, L, h, counts):
    """Check every scale's clock and feasibility, without assuming its promise."""
    require(2 <= h <= N and N % h == 0 and L * h <= N, "scale domain")
    require(d <= L * h < d + h, "rounded supplied group count")
    counts["all_scale_checks"] += 1
    if P * h > N:
        # This is the cube of Lemma 4's whole-list cost with K=L.
        cost3 = Q(N * N, L * h * h)
        require(cost3 <= Q(N, h)**2 <= P**2 <= P**3,
                "whole-list scale fits global budget")
        counts["whole_list_scale_checks"] += 1
        counts["whole_list_multiple_groups"] += L > 1
        return "whole_list"

    # These are the cubes/sixth powers of the two displayed modular terms.
    first3 = Q(N * N, P * L * h * h)
    second6 = Q(N**4, P * L**3 * h**4)
    require(first3 <= Q(N * N, P * d) <= P**3, "first global budget inequality")
    require(second6 <= Q(N**4, P * d**3) <= P**6, "second global budget inequality")
    counts["modular_scale_checks"] += 1
    counts["L_at_least_P"] += L >= P
    counts["L_below_P"] += L < P
    K = max(1, L // (8 * P))
    require(max(Q(1), Q(L, 16 * P)) <= K <= max(Q(1), Q(L, P)), "K rounding bound")
    require(K * h <= max(h, Q(L * h, 8 * P)) <= N // P,
            "modular supplied groups feasible")
    counts["multiple_supplied_groups"] += K > 1
    for gamma in (0, 40, 200):
        cap_factor = 16 * (gamma + 2)
        Bstar = (cap_factor * N + P - 1) // P
        rho = min(Q(1), Q(L, P)) / (64 * (gamma + 1))
        # No min(N, ...) cap is part of the new schedule: dummy padding may
        # exceed N while remaining a polynomial factor times N/P.
        require(K * h <= N // P <= Bstar and 0 < rho <= 1,
                "padded domain feasibility")
        require(Bstar == Q(cap_factor * N, P), "dyadic divisibility removes rounding loss")
        amplified6 = Q(Bstar**4, K**2 * h**4) / rho**3
        unified6 = max(first3**2, second6)
        constant6 = cap_factor**4 * 16**2 * (64 * (gamma + 1))**3
        require(amplified6 <= constant6 * unified6 <= constant6 * P**6,
                "fixed-table amplified cost fits global budget")
        counts["padding_and_rate_cases"] += 1
        counts["padding_larger_than_N"] += Bstar > N
    return "modular"


def check_schedule(N, m, Delta, counts):
    """Return all dyadic guesses, each assigned its prescribed search branch."""
    require(m >= 1 and N == 2**m and 1 <= Delta < N, "schedule domain")
    d = (Delta + 2 * m - 1) // (2 * m)
    require(Q(Delta, 2 * m) <= d <= Delta and d - 1 < Q(Delta, 2 * m),
            "ceiling of excess budget")
    P = 2
    while N * N > d * P**4 or N**4 > d**3 * P**7:
        P *= 2
    require(P == 2 or not (N * N <= d * (P // 2)**4 and
                          N**4 <= d**3 * (P // 2)**7), "least admissible dyadic budget")
    # The 28th power represents max{(N^2/d)^(1/4),(N^4/d^3)^(1/7)} exactly.
    envelope28 = max(Q(N * N, d)**7, Q(N**4, d**3)**4)
    require(envelope28 <= P**28 < 2**28 * envelope28,
            "minimal dyadic budget within factor two")
    require(2 <= P <= N and N % P == 0, "exact dyadic divisibility")
    counts["budget_cases"] += 1
    counts["ceiling_changes_d"] += Delta % (2 * m) != 0
    counts["m_one_cases"] += m == 1
    guesses = []
    for j in range(1, m + 1):
        h = 1 << j
        L = (d + h - 1) // h
        branch = check_scale(N, P, d, L, h, counts)
        guesses.append((h, L, branch))
    require(len(guesses) == m, "all scales attempted, no feasibility skips")
    if m == 1:
        require(P == N and guesses == [(2, 1, "whole_list")],
                "m=1 uses its whole-list scale")
    return guesses


def check_schedules():
    counts = Counter()
    # Exhaust small promises and ceiling boundaries, then use large integers
    # to exercise dense/sparse branches beyond floating-point precision.
    for m in tuple(range(1, 19)) + (40, 80, 160):
        N = 2**m
        deltas = range(1, N) if m <= 7 else {1, 2*m - 1, 2*m, 2*m + 1, N//2, N - 1}
        for Delta in sorted(deltas):
            if 1 <= Delta < N:
                check_schedule(N, m, Delta, counts)
    for key in ("ceiling_changes_d", "m_one_cases", "L_at_least_P", "L_below_P",
                "multiple_supplied_groups", "whole_list_scale_checks",
                "modular_scale_checks", "padding_larger_than_N"):
        require(counts[key] > 0, "missing schedule coverage: " + key)
    return dict(counts)


def frequency_profiles(total, largest=None):
    """All multisets of positive frequencies summing to total."""
    if total == 0:
        yield ()
        return
    for first in range(min(total, largest or total), 0, -1):
        for tail in frequency_profiles(total - first, first):
            yield (first,) + tail


def inspect_family(frequencies, m, counts, arithmetic_counts):
    N, F = sum(frequencies), sum(f - 1 for f in frequencies)
    require(N == 2**m, "full subset family cardinality")
    classes = {h: sum(h <= f < 2*h for f in frequencies)
               for h in (1 << j for j in range(1, m + 1))}
    require(F <= 2 * sum(h * L for h, L in classes.items()),
            "dyadic excess inequality on actual frequencies")
    counts["frequency_families"] += 1
    for Delta in range(1, N):
        guesses = check_schedule(N, m, Delta, arithmetic_counts)
        correct = [(h, L, branch) for h, L, branch in guesses if classes[h] >= L]
        counts["false_scale_guesses"] += sum(classes[h] < L for h, L, _ in guesses)
        counts["checked_delta_guesses"] += 1
        if Delta > F:
            counts["false_excess_promises"] += 1
            continue
        counts["true_excess_promises"] += 1
        require(correct, "a true excess promise has a correct scheduled scale")
        d = (Delta + 2 * m - 1) // (2 * m)
        require(any(h * classes[h] >= d for h in classes),
                "integer dyadic witness survives ceiling of Delta/(2m)")
        counts["true_promise_with_whole_list_scale"] += any(b == "whole_list" for _, _, b in correct)
        counts["true_promise_with_modular_scale"] += any(b == "modular" for _, _, b in correct)
        counts["true_promise_requiring_modular_scale"] += all(b == "modular" for _, _, b in correct)


def check_family_schedules():
    """Check scale coverage, including every frequency profile up to N=16."""
    counts, arithmetic_counts = Counter(), Counter()
    for m in range(1, 5):
        for frequencies in frequency_profiles(2**m):
            inspect_family(frequencies, m, counts, arithmetic_counts)
            counts["exhaustive_frequency_profiles"] += 1
    weights_cases = [(0,), (1,), (0, 0), (1, 2, 3), (1, 1, 2, 3, 5),
                     (-3, -1, 1, 2, 4), (0, 0, 1, 2), (0, 0, 0, 0),
                     (2, 4, 6, 8, 10, 12), (1, 2, 4, 8, 16, 32),
                     (1, 2, 4, 8, 16, 32, 33)]
    for weights in weights_cases:
        m = len(weights)
        values = [sum(weights[i] for i in range(m) if mask >> i & 1)
                  for mask in range(1 << m)]
        inspect_family(tuple(Counter(values).values()), m, counts, arithmetic_counts)
        counts["explicit_signed_subset_families"] += 1
    for key in ("false_scale_guesses", "false_excess_promises", "true_excess_promises",
                "true_promise_requiring_modular_scale", "true_promise_with_modular_scale",
                "true_promise_with_whole_list_scale"):
        require(counts[key] > 0, "missing family schedule coverage: " + key)
    counts["arithmetic_budget_cases"] = arithmetic_counts["budget_cases"]
    counts["arithmetic_all_scale_checks"] = arithmetic_counts["all_scale_checks"]
    counts["arithmetic_padding_and_rate_cases"] = arithmetic_counts["padding_and_rate_cases"]
    return dict(counts)


def main():
    result = {
        "scope": "Finite exact arithmetic and bucket examples; not a proof, Lean verification, or quantum simulation.",
        "bucket_partition_checks": check_partitions(),
        "actual_signed_and_fixed_cardinality_examples": check_prime_examples(),
        "schedule_version": "Ceiling excess budget and whole-list/modular branch at every dyadic scale (13 October 2026).",
        "fixed_budget_schedule_checks": check_schedules(),
        "explicit_family_schedule_checks": check_family_schedules(),
    }
    attempt_success = Q(3, 4) * Q(1, 2) * Q(3, 16)
    require(attempt_success == Q(9, 128) and attempt_success >= Q(1, 16), "attempt success")
    # Arithmetic check only: the amplification success bound is an interface
    # assumption here, not independently verified quantum execution.
    # Exact checks of repetition failure against 2^-q.
    for q in range(1, 33):
        require((1 - attempt_success)**(128*q) <= Q(1, 2**q), "repetition allocation")
    result["repetition_cases"] = 32
    result["status"] = "PASS"
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
