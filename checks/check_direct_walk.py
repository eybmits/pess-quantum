"""Finite independent checks for the selected direct-walk/7-SUM revision.

Exact rational calculations compare the walk's second-moment lower bound with
the actual marked fraction for disjoint equal-value groups. Independent subset
enumeration checks the seven-list witness interface, including the all-zero
trap. Exact parameter checks also exercise every excess guess, integer ceilings,
and capped solver schedules in finite ranges, including false-promise inputs. These bounded checks are not proofs of quantum running time, coherent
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



def ceiling(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def reduction_budget(n, k, m):
    """Evaluate the paper's integer parameters without assuming a true guess."""
    assert n >= 1 and 0 <= k < n and m in (k, k + 1)
    if m == 0:
        return None
    q = 200 * n**5
    numerator, denominator = 1 << max(2 * k - n, 0), q << max(n - 2 * k, 0)
    delta = ceiling(numerator, denominator)
    N = 1 << m
    assert (delta - 1) * denominator < numerator <= delta * denominator
    assert 1 <= delta < N
    d = ceiling(delta, 2 * m)
    # Binary search the smallest power-of-two table budget. This uses only
    # the defining integer inequalities, independently of exponent balancing.
    lo, hi = 0, m
    while lo + 1 < hi:
        middle = (lo + hi) // 2
        if N**2 <= d << (4 * middle) and N**4 <= d**3 << (7 * middle):
            hi = middle
        else:
            lo = middle
    P = 1 << hi
    assert 2 <= P <= N
    assert N**2 <= d * P**4 and N**4 <= d**3 * P**7
    if hi > 1:
        smaller = P // 2
        assert N**2 > d * smaller**4 or N**4 > d**3 * smaller**7
    return q, delta, d, hi


def check_standalone_and_transfer():
    budgets = {}
    skipped_empty = zero_scale_nonempty = ceiling_one = actual_rounding = 0
    low_half = high_half = naive_factor_counterexamples = 0
    for n in range(1, 257):
        for k in range(n):
            for m in (k, k + 1):
                values = reduction_budget(n, k, m)
                if values is None:
                    skipped_empty += 1
                    continue
                q, delta, d, table_log = values
                budgets[n, k, m] = values
                N, P = 1 << m, 1 << table_log
                zero_scale_nonempty += k == 0
                ceiling_one += delta == 1
                if 2 * k >= n:
                    actual_rounding += (1 << (2 * k - n)) % q != 0
                # Common explicit polynomial slack; no floating-point roots.
                # First compare the two unrounded theorem terms to
                # 4q * 2^(2n/7), after clearing denominators and roots.
                factor = 4 * q
                assert N**14 <= factor**28 * delta**7 * (1 << (8 * n))
                assert N**4 <= factor**7 * delta**3 * (1 << (2 * n))
                # Next check the actual rounded table chosen with d=ceil(Delta/2m).
                # P <= 8mq * 2^(2n/7), certified by the seventh powers.
                assert P**7 <= (8 * m * q)**7 * (1 << (2 * n))
                naive_factor_counterexamples += P**7 > (1 << (2 * n))
                low_half += 2 * k <= n
                high_half += 2 * k > n
    assert skipped_empty == zero_scale_nonempty == 256
    assert ceiling_one and actual_rounding and naive_factor_counterexamples

    # These concrete collision-free signed lists have F=0, making every
    # positive excess promise false. Parameter selection must remain defined;
    # this checks the arithmetic budget interface, not quantum execution.
    false_promise_fixtures = [tuple(3**j for j in range(m)) for m in range(1, 9)]
    false_promise_fixtures += [tuple(-(3**j) for j in range(m)) for m in range(1, 9)]
    for weights in false_promise_fixtures:
        assert not subset_collisions(weights)
        m = len(weights)
        assert reduction_budget(m, m - 1, m) is not None
    assert subset_collisions((0,)) and not subset_collisions((1,))

    beta_grid = {Fraction(j, 40) for j in range(81)}
    for boundary in (Fraction(1, 4), Fraction(2, 5), Fraction(4, 7)):
        beta_grid.update((boundary - Fraction(1, 1000), boundary, boundary + Fraction(1, 1000)))
    schedule_cases = pointwise_cases = 0
    all_baseline = all_floor = all_balanced = 0
    direct_improves_floor = []
    for beta in sorted(beta_grid):
        advertised = max(Fraction(1, 4), min(Fraction(2, 7), 3 * beta / (7 * beta + 2)))
        if beta >= Fraction(4, 7):
            threshold = None
            all_baseline += 1
        elif beta <= Fraction(2, 5):
            threshold = Fraction(5, 8)
            all_floor += 1
        else:
            threshold = 3 / (7 * beta + 2)
            all_balanced += 1
        for (n, k, m), (q, delta, d, table_log) in budgets.items():
            # ceil(log_2(8mq)) is exact and costs <16mq as a multiplicative
            # factor. It also dominates the constant padding from m=k+1.
            slack_log = (8 * m * q - 1).bit_length()
            if threshold is not None and k <= (threshold * n).__floor__():
                selected_exponent = beta * m
            else:
                selected_exponent = Fraction(table_log)
            assert selected_exponent <= advertised * n + slack_log
            # A direct invocation on the original n-list is an additional
            # valid option, so quarter is not a lower bound for beta<quarter.
            direct_or_composed = min(beta * n, selected_exponent)
            assert direct_or_composed <= min(beta, advertised) * n + slack_log
            schedule_cases += 1

        # Independently enumerate breakpoints of all affine pieces, rather
        # than selecting a crossing from the claimed transfer formula.
        lines = [(beta, Fraction(0)), (Fraction(1, 2), Fraction(0)),
                 (Fraction(4, 7), Fraction(0)), (Fraction(0), Fraction(1, 4)),
                 (Fraction(-2, 7), Fraction(3, 7))]
        points = {Fraction(0), Fraction(1, 2), Fraction(1)}
        for (slope_a, intercept_a), (slope_b, intercept_b) in combinations(lines, 2):
            if slope_a != slope_b:
                point = (intercept_b - intercept_a) / (slope_a - slope_b)
                if 0 <= point <= 1:
                    points.add(point)
        envelope = []
        for point in points:
            excess_exponent = max(0, 2 * point - 1)
            collision_cost = max((2 * point - excess_exponent) / 4,
                                 (4 * point - 3 * excess_exponent) / 7)
            envelope.append(min(beta * point, collision_cost))
            pointwise_cases += 1
        assert max(envelope) == min(beta, advertised)
        if beta < Fraction(1, 4):
            assert min(beta, advertised) == beta < Fraction(1, 4)
            direct_improves_floor.append(str(beta))
    assert all_baseline and all_floor and all_balanced
    return {'n_range_inclusive': [1, 256], 'all_guesses_k_0_through_n_minus_1': True,
            'both_reduced_lengths_k_and_k_plus_1': True,
            'nonempty_parameter_cases': len(budgets), 'empty_lists_skipped': skipped_empty,
            'k_zero_nonempty_cases': zero_scale_nonempty,
            'integer_lower_bounds_equal_to_one': ceiling_one,
            'positive_power_ceiling_rounding_cases': actual_rounding,
            'k_at_most_n_over_two_cases': low_half, 'k_above_n_over_two_cases': high_half,
            'raw_term_factor': '4q(n)', 'rounded_table_factor': '8m q(n)',
            'standalone_exponent': '2/7',
            'counterexamples_if_all_polynomial_and_rounding_factors_are_dropped': naive_factor_counterexamples,
            'false_promise_collision_free_signed_fixtures': len(false_promise_fixtures),
            'false_promise_scope': 'Finite parameter budgets only; no quantum search is executed.',
            'beta_grid': [str(beta) for beta in sorted(beta_grid)],
            'transfer_formula_checked': 'max(1/4,min(2/7,3 beta/(7 beta+2)))',
            'direct_solver_improvement_checked': 'min(beta,transfer_formula)',
            'integer_schedule_cases': schedule_cases,
            'independent_piecewise_linear_breakpoint_cases': pointwise_cases,
            'beta_cases_baseline_floor_balanced': [all_baseline, all_floor, all_balanced],
            'beta_cases_where_direct_solver_improves_quarter': direct_improves_floor}


def check_published_small_excess():
    cases = 0
    # Integer certificate at the beginning of the range, followed by a
    # monotone-ratio certificate for the non-floored sufficient inequality.
    assert 1 << (5 * 64 - 11) >= 3**11 * 64**22
    assert 32 * 64**22 > 65**22
    for n in range(64, 1001):
        cutoff = 6 * n // 11
        D = 1 << (cutoff + 1)
        assert 1 <= D and 3 * n * n * D <= 1 << n
        # sqrt(D) <= sqrt(2) * 2^(3n/11).
        assert D**11 <= (1 << 11) * (1 << (6 * n))
        # F>D implies its dyadic scale cannot be in the excluded small branch.
        for F in (D + 1, (1 << n) - 1):
            k = F.bit_length() - 1
            assert cutoff < k < n
            assert Fraction(3 * n - 2 * k, 7) < Fraction(3 * n, 11)
            cases += 1
    return {'n_range_inclusive': [64, 1000], 'D': '2^(floor(6n/11)+1)',
            'D_range_checked': '1 <= D <= 2^n/(3n^2)',
            'endpoint_excess_and_correct_guess_cases': cases,
            'integer_monotonicity_certificates': ['2^(5*64-11) >= 3^11*64^22', '32*64^22 > 65^22'],
            'scope': 'Budget compatibility and exponent algebra only; the external deterministic solver is not implemented or executed.'}


def check_sparse_regime():
    lower, upper = Fraction(1584, 1000), Fraction(1585, 1000)
    assert 2**1584 < 3**1000 < 2**1585
    rho_lower = 2 - 2 * (upper + 1) / 3
    rho_upper = 2 - 2 * (lower + 1) / 3
    assert 0 < rho_lower < rho_upper < Fraction(2, 5) < Fraction(1, 2)
    thresholds = {'published_three_elevenths': Fraction(6, 11),
                  'rational_five_nineteenths': Fraction(11, 19),
                  'quarter_sufficient_switch': Fraction(5, 8)}
    expected = [Fraction(1, 6), Fraction(3, 11), Fraction(2, 5)]
    for threshold, rho in zip(thresholds.values(), expected):
        assert 2 - 1 / threshold == rho
    sparse_cases = capped_at_one = 0
    # Enclosure endpoints and midpoint cover rounding-sensitive choices;
    # all checks below compare integer Delta^2 with N exactly.
    for logarithm in (lower, (lower + upper) / 2, upper):
        threshold = 3 / (2 * (logarithm + 1))
        for n in range(1, 1025):
            k = (threshold * n).__floor__()
            for m in (k, k + 1):
                values = reduction_budget(n, k, m)
                if values is None:
                    continue
                _, delta, _, _ = values
                assert delta**2 < 1 << m
                capped_at_one += delta == 1
                sparse_cases += 1
    assert 0 < capped_at_one < sparse_cases
    return {'rho_formula': '2 - 2 log_2(6)/3',
            'n_range_inclusive': [1, 1024],
            'certified_rho_interval': [str(rho_lower), str(rho_upper)],
            'rho_numeric_diagnostic_only': 2 - 2 * log2(6) / 3,
            'certified_comparisons': '0 < rho < 2/5 < 1/2',
            'other_threshold_rho_values': {name: str(value) for name, value in zip(thresholds, expected)},
            'finite_integer_Delta_squared_less_than_N_cases': sparse_cases,
            'finite_cases_where_ceiling_makes_Delta_one': capped_at_one,
            'finite_cases_with_Delta_above_one': sparse_cases - capped_at_one,
            'scope': 'Guaranteed lower-bound parameters at balancing switches, not actual reduced excess or a hardness assertion.'}

def main():
    report = {'status': 'PASS', 'direct_walk': check_walk(),
              'seven_list_interface': check_seven_lists(), 'exponent_interface': check_exponents(),
              'standalone_and_modular_transfer': check_standalone_and_transfer(),
              'published_small_excess_budget': check_published_small_excess(),
              'sparse_balancing_regime': check_sparse_regime(),
              'scope': 'Finite exact combinatorial/arithmetic checks and exhaustive small witness comparisons; not a proof of quantum time, coherence, the external 7-SUM theorem, or the end-to-end PESS theorem.'}
    (ROOT / 'checks/direct_walk_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
