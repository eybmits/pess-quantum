"""Exact finite checks for the accepted proof simplifications (standard library).

Print a deterministic JSON record. This checks small mathematical instances,
including a deliberately false degree-free sampling claim; it is not a proof
for all inputs, a quantum simulation, or an extension of the Lean evidence.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import isqrt


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def draw_histograms(q, t):
    """Count all ordered samples, retaining multiplicity after grouping."""
    counts = Counter()
    for draws in product(range(q), repeat=t):
        counts[tuple(draws.count(v) for v in range(q))] += 1
    return counts.items()


def exact_sampling(q, t, edges):
    degrees = Counter(v for edge in edges for v in edge)
    C, D = len(edges), max(degrees.values())
    histograms = list(draw_histograms(q, t))
    first = second = positive = 0
    for left, left_count in histograms:
        for right, right_count in histograms:
            z = sum(left[u] * right[v] for u, v in edges)
            multiplicity = left_count * right_count
            first += multiplicity * z
            second += multiplicity * z * z
            positive += multiplicity * (z > 0)
    denominator = q ** (2 * t)
    mean, moment, success = (Q(x, denominator) for x in (first, second, positive))
    mu = Q(t * t * C, q * q)
    exact_moment = (mu + Q(t * t * (t - 1) * sum(d*d for d in degrees.values()), q**3)
                    + Q(t*t * (t-1)**2 * C*C, q**4))
    upper = mu*mu + mu * (1 + Q(2*t*D, q))
    lower = mu / (mu + 1 + Q(2*t*D, q))
    require(mean == mu and moment == exact_moment, "enumerated first/second moments")
    require(moment <= upper and success >= mu*mu/moment >= lower,
            "degree-aware second moment and Cauchy--Schwarz")
    constant_regime = mu >= 1 and Q(t*D, q) <= 5
    if constant_regime:
        require(success >= lower >= Q(1, 12), "constant-success consequence")
    return second > first, D > 1, constant_regime


def check_sampling():
    fixtures = []
    universe = tuple(product((0, 1), (2, 3)))
    for mask in range(1, 1 << len(universe)):
        edges = tuple(edge for j, edge in enumerate(universe) if mask >> j & 1)
        fixtures.extend((4, t, edges) for t in (1, 2))
    for edges in (tuple((u, u+3) for u in range(3)),
                  tuple(product(range(3), range(3, 6))),
                  tuple((0, v) for v in range(1, 6)),
                  ((0, 3), (0, 4), (1, 4), (1, 5))):
        fixtures.extend((6, t, edges) for t in (1, 2, 3))
    fixtures.extend((8, 2, edges) for edges in (
        tuple((0, v) for v in range(1, 8)), tuple((u, u+4) for u in range(4))))
    repeated = shared = constant = 0
    for q, t, edges in fixtures:
        a, b, c = exact_sampling(q, t, edges)
        repeated += a
        shared += b
        constant += c
    require(repeated and shared, "nontrivial shared-slot and repeated-edge coverage")
    stars = []
    for q in (16, 64, 256, 1024):
        C = q - 1
        t = isqrt(q*q // C)
        while t*t*C < q*q:
            t += 1
        mu = Q(t*t*C, q*q)
        # A claw needs the center in the left sample and a leaf in the right.
        success = (1-Q(q-1, q)**t) * (1-Q(1, q)**t)
        require(2*t <= q and mu >= 1 and success <= Q(t, q), "star exact probability")
        require(success < mu/(mu+1), "negative control: dropping degree term is false")
        require(success*success*C <= 4, "star success decreases at most 2/sqrt(C)")
        stars.append({"q": q, "edges": C, "t": t, "mean": str(mu),
                      "success_decimal": f"{float(success):.12f}",
                      "degree_free_bound_rejected": True})
    return {"exact_graph_sample_cases": len(fixtures),
            "cases_with_nontrivial_second_moment": repeated,
            "cases_with_degree_above_one": shared, "constant_success_cases": constant,
            "star_negative_controls": stars}


def check_coloring():
    pairs = zero_pairs = group_cases = 0
    for ell in range(1, 7):
        q = 1 << ell
        colors = [tuple((r & i).bit_count() % 2 for i in range(q)) for r in range(q)]
        require(all(c[0] == 0 for c in colors), "zero index is always color zero")
        for i, j in combinations(range(q), 2):
            require(sum(c[i] != c[j] for c in colors) == q//2, "edge separates with probability 1/2")
            pairs += 1
            zero_pairs += i == 0
        for h in range(2, min(q, 8)+1):
            for K in range(1, min(q//h, 4)+1):
                edges = tuple(edge for g in range(K)
                              for edge in combinations(range(g*h, (g+1)*h), 2))
                crossing = [sum(c[i] != c[j] for i, j in edges) for c in colors]
                require(Q(sum(crossing), q) == Q(K*h*(h-1), 4), "exact group coloring mean")
                require(max(crossing) <= Q(K*h*h, 4), "group cut maximum")
                require(3*sum(16*e >= K*h*h for e in crossing) >= q,
                        "good coloring probability at least 1/3")
                group_cases += 1
    return {"bit_lengths": [1, 2, 3, 4, 5, 6], "all_distinct_pairs": pairs,
            "pairs_including_zero": zero_pairs, "group_fixtures": group_cases}


def check_digits_and_anchors():
    digit_patterns = threshold_implications = anchor_cases = 0
    for length in range(1, 9):
        for lower in product((-1, 0, 1), repeat=length-1):
            for k in range(4):
                direct = (1 << (k+length-1)) + sum(d*(1 << (k+j)) for j, d in enumerate(lower))
                identity = (1 << k) + sum((d+1)*(1 << (k+j)) for j, d in enumerate(lower))
                require(direct == identity > 0, "signed-digit identity including residual 2^k")
                for threshold in (1, 2, 3, 6, 12, 24, 48, 96):
                    if direct <= threshold:
                        require(all(d == -1 for j, d in enumerate(lower) if (1 << (k+j)) >= threshold),
                                "forced negative digit, including equal threshold")
                        threshold_implications += 1
                digit_patterns += 1
    boundary_cases = 0
    for n in range(14, 21):
        for k in range(3):
            T = 6*n*n*(1 << k)
            for j in range(k+1, n):
                if (1 << (j-1)) >= T:
                    # All lower digits -1 attain 2^k; either other digit violates T.
                    for replacement in (0, 1):
                        require((1 << k) + (replacement+1)*(1 << (j-1)) > T,
                                "actual reduction threshold forces -1")
                        boundary_cases += 1
    for n in range(1, 10001):
        t = (6*n*n-1).bit_length()
        require(1+2*n*3**t < 200*n**5, "candidate count")
        require(2*n+n*(n+1) <= 6*n*n, "structural error constant for every k<n")
    for size in range(1, 6):
        for counts in product(range(4), repeat=size):
            for anchor in range(size):
                if not counts[anchor]:
                    continue
                star = counts[anchor]-1 + sum(counts[anchor]+a-1
                                              for j, a in enumerate(counts) if j != anchor and a)
                require(sum(counts)-1 <= star, "anchor star pays all excess")
                anchor_cases += 1
    return {"shifted_signed_digit_patterns": digit_patterns,
            "threshold_implications": threshold_implications,
            "actual_threshold_boundary_cases": boundary_cases,
            "candidate_constant_n_range": [1, 10000], "anchor_choices_in_count_vectors": anchor_cases}


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for first in range(minimum, total+1):
        for tail in partitions(total-first, first):
            yield (first,) + tail


def check_budgets():
    budgets = scales = sparse = dense = whole = dyadic_promises = 0
    for m in range(1, 11):
        N = 1 << m
        for Delta in range(1, N):
            d = (Delta+2*m-1)//(2*m)
            P = 2
            while N*N > d*P**4 or N**4 > d**3*P**7:
                P *= 2
            require(1 <= d <= Delta < N and 2 <= P <= N and N % P == 0, "budget domain")
            if P > 2:
                require(N*N > d*(P//2)**4 or N**4 > d**3*(P//2)**7, "minimal dyadic budget")
            budgets += 1
            for exponent in range(1, m+1):
                h = 1 << exponent
                L = (d+h-1)//h
                require(d <= L*h <= N, "dyadic rounding never produces infeasible groups")
                if h > N//P:
                    require(N*N <= P**3*L*h*h, "whole-list branch within budget")
                    whole += 1
                else:
                    K = max(1, L//(8*P))
                    require(K*h <= N//P, "modular group feasibility")
                    require(N*N <= P**4*L*h*h and N**4 <= P**7*L**3*h**4,
                            "both amplified-search costs within budget")
                    sparse += L < P
                    dense += L >= P
                scales += 1
    for m in range(1, 6):
        N = 1 << m
        for multiplicities in partitions(N):
            F = N-len(multiplicities)
            buckets = Counter(1 << (r.bit_length()-1) for r in multiplicities if r >= 2)
            for Delta in range(1, F+1):
                d = (Delta+2*m-1)//(2*m)
                require(any(L >= (d+h-1)//h for h, L in buckets.items()),
                        "some dyadic scale supplies the required groups")
                dyadic_promises += 1
    require(sparse and dense and whole, "all budget branches covered")
    return {"m_range": [1, 10], "budgets": budgets, "scales": scales,
            "sparse_scales": sparse, "dense_scales": dense, "whole_list_scales": whole,
            "multiplicity_partition_promises_N_up_to_32": dyadic_promises}


def main():
    result = {"scope": "Exact finite evidence only; not a general proof, quantum simulation, or Lean verification.",
              "sampling": check_sampling(), "linear_coloring": check_coloring(),
              "signed_digits_and_anchors": check_digits_and_anchors(), "dyadic_budgets": check_budgets(),
              "status": "PASS"}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
