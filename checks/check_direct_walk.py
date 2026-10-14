"""Finite independent checks for the selected direct-walk/7-SUM revision.

Exact rational calculations compare the walk's second-moment lower bound with
the actual marked fraction for disjoint equal-value groups. Independent subset
enumeration checks the seven-list witness interface, including the all-zero
trap. These bounded checks are not proofs of quantum running time, coherent
implementation, the cited 7-SUM theorem, or the complete PESS result.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, log2
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def falling(value, count):
    result = 1
    for offset in range(count):
        result *= value - offset
    return result


def ceil_cube_ratio(numerator, denominator):
    low, high = 0, numerator
    while low + 1 < high:
        middle = (low + high) // 2
        if middle**3 * denominator >= numerator:
            high = middle
        else:
            low = middle
    return high


def check_walk():
    cases = 0
    minimum_scaled_marked = None
    minimum_scaled_moment_bound = None
    for B in range(17, 201):
        for h in range(2, B + 1):
            for K in range(1, B // h + 1):
                cases += 1
                r = max(2, ceil_cube_ratio(B * B, K * h * h))
                assert B * B <= r**3 * K * h * h <= 8 * B * B
                assert 2 <= r and 2 * r <= B
                q2, q3, q4 = (Fraction(falling(r, j), falling(B, j)) for j in (2, 3, 4))
                C = K * comb(h, 2)
                # Count ordered pairs of distinct edges by their intersection.
                shared = K * h * (h - 1) * (h - 2)
                disjoint = C * (C - 1) - shared
                assert disjoint >= 0
                mu = C * q2
                second = C * q2 + shared * q3 + disjoint * q4
                claimed_second = mu * (1 + Fraction(2 * h * r, B)) + mu * mu
                assert q3 <= q2 * Fraction(r, B) and q4 <= q2 * q2
                assert Fraction(1, 8 * r) <= mu <= Fraction(8, r)
                assert h * r <= 2 * B
                assert 0 < second <= claimed_second
                bound = mu * mu / second
                claimed_bound = mu * mu / claimed_second
                assert bound >= claimed_bound >= Fraction(1, 100 * r)

                # Unmarked r-subsets choose at most one position per clique.
                # This coefficient count is independent of the moment bound.
                singletons = B - K * h
                unmarked = sum(comb(K, j) * h**j * comb(singletons, r - j)
                               for j in range(min(K, r) + 1)
                               if 0 <= r - j <= singletons)
                actual = 1 - Fraction(unmarked, comb(B, r))
                assert 0 < bound <= actual <= 1
                scaled = actual * r
                minimum_scaled_marked = scaled if minimum_scaled_marked is None else min(minimum_scaled_marked, scaled)
                scaled = claimed_bound * r
                minimum_scaled_moment_bound = scaled if minimum_scaled_moment_bound is None else min(minimum_scaled_moment_bound, scaled)
    return {'B_range_inclusive': [17, 200], 'all_feasible_h_and_K': True,
            'parameter_cases': cases,
            'minimum_r_times_exact_marked_fraction': str(minimum_scaled_marked),
            'minimum_r_times_claimed_moment_lower_bound': str(minimum_scaled_moment_bound),
            'required_r_times_marked_fraction': '1/100'}


def canonical(vector):
    first = next(value for value in vector if value)
    return tuple(first * value for value in vector)


def subset_collisions(weights):
    """Obtain expected witnesses from subset sums, not ternary enumeration."""
    by_sum = defaultdict(list)
    m = len(weights)
    for mask in range(1 << m):
        by_sum[sum(value for j, value in enumerate(weights) if mask >> j & 1)].append(mask)
    witnesses = set()
    for masks in by_sum.values():
        for left, right in combinations(masks, 2):
            vector = tuple(((left >> j) & 1) - ((right >> j) & 1) for j in range(m))
            witnesses.add(canonical(vector))
    return witnesses


def seven_list_witnesses(weights):
    m = len(weights)
    blocks, offset = [], 0
    for j in range(7):
        size = m // 7 + (j < m % 7)
        blocks.append(tuple(range(offset, offset + size)))
        offset += size
    assert offset == m
    witnesses = set()
    tuple_count = 0
    for fixed in range(m):
        lists = []
        for block in blocks:
            records = []
            choices = [(1,) if j == fixed else (-1, 0, 1) for j in block]
            for coefficients in product(*choices):
                records.append((sum(weights[j] * value for j, value in zip(block, coefficients)), coefficients))
            assert 1 <= len(records) <= 3 ** ((m + 6) // 7)
            lists.append(records)
        for records in product(*lists):
            tuple_count += 1
            if sum(record[0] for record in records) != 0:
                continue
            vector = tuple(value for record in records for value in record[1])
            assert vector[fixed] == 1 and any(vector)
            positive = {j for j, value in enumerate(vector) if value == 1}
            negative = {j for j, value in enumerate(vector) if value == -1}
            assert positive != negative and positive.isdisjoint(negative)
            assert sum(weights[j] for j in positive) == sum(weights[j] for j in negative)
            witnesses.add(canonical(vector))
    return witnesses, tuple_count


def check_seven_lists():
    # The exhaustive small alphabet includes zero/negative/repeated weights.
    fixtures = [weights for m in range(5) for weights in product(range(-2, 3), repeat=m)]
    # Eight coordinates exercise blocks with multiple entries, plus empty and
    # collision-free cases that would expose accepting the all-zero vector.
    fixtures.extend([(0,) * 8, tuple(3**j for j in range(8)),
                     (1, -1, 2, -2, 3, -3, 0, 0),
                     (4, 1, -7, 2, 5, -3, 8, -6),
                     tuple(10**25 + j for j in range(8))])
    tuples_checked = witnesses_checked = no_collision = 0
    for weights in fixtures:
        expected = subset_collisions(weights)
        actual, count = seven_list_witnesses(weights)
        assert actual == expected, (weights, actual ^ expected)
        tuples_checked += count
        witnesses_checked += len(actual)
        no_collision += not actual
    return {'signed_list_fixtures': len(fixtures),
            'exhaustive_lengths_inclusive': [0, 4], 'exhaustive_weight_alphabet': [-2, -1, 0, 1, 2],
            'additional_eight_coordinate_fixtures': 5,
            'fixed_coordinate_seven_tuples_checked': tuples_checked,
            'distinct_witnesses_up_to_sign_checked': witnesses_checked,
            'collision_free_fixtures': no_collision,
            'comparison': 'All decoded seven-list witnesses equal independent subset-pair witnesses, up to sign.'}


def check_exponents():
    assert 3**22 < 2**35
    rational_threshold = Fraction(11, 19)
    rational_exponent = Fraction(5, 19)
    assert (3 - 2 * rational_threshold) / 7 == rational_exponent
    assert Fraction(1, 4) < rational_exponent
    # Certified rational enclosure of log_2(3), using only integer powers.
    lower, upper = Fraction(1584, 1000), Fraction(1585, 1000)
    assert 2**1584 < 3**1000 < 2**1585
    alpha_lower = 3 * lower / (7 * (lower + 1))
    alpha_upper = 3 * upper / (7 * (upper + 1))
    assert Fraction(1, 4) < alpha_lower < alpha_upper < rational_exponent
    threshold_lower = 3 / (2 * (upper + 1))
    threshold_upper = 3 / (2 * (lower + 1))
    assert rational_threshold < threshold_lower < threshold_upper < 1
    comparisons = 0
    for logarithm in (lower, (lower + upper) / 2, upper):
        beta = 2 * logarithm / 7
        threshold = 3 / (2 * (logarithm + 1))
        alpha = 3 * logarithm / (7 * (logarithm + 1))
        assert beta * threshold == (3 - 2 * threshold) / 7 == alpha
        assert alpha == 3 * beta / (7 * beta + 2)
        for offset in range(-100, 101):
            candidate = threshold + Fraction(offset, 10000)
            assert max(beta * candidate, (3 - 2 * candidate) / 7, Fraction(1, 4)) >= alpha
            comparisons += 1
    return {'integer_certificate': '3^22 < 2^35',
            'rational_threshold': str(rational_threshold), 'rational_exponent': str(rational_exponent),
            'certified_log2_3_interval': [str(lower), str(upper)],
            'certified_alpha_interval': [str(alpha_lower), str(alpha_upper)],
            'certified_optimized_threshold_interval': [str(threshold_lower), str(threshold_upper)],
            'exact_rational_nearby_threshold_comparisons': comparisons,
            'alpha_numeric_diagnostic_only': 3 * log2(3) / (7 * log2(6))}


def main():
    report = {'status': 'PASS', 'direct_walk': check_walk(),
              'seven_list_interface': check_seven_lists(), 'exponent_interface': check_exponents(),
              'scope': 'Finite exact combinatorial/arithmetic checks and exhaustive small witness comparisons; not a proof of quantum time, coherence, the external 7-SUM theorem, or the end-to-end PESS theorem.'}
    (ROOT / 'checks/direct_walk_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
