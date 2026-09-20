"""Exact examples and exponent arithmetic; not a quantum simulation."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb
import json


def frequency_data(weights):
    sums = [0]
    for weight in weights:
        sums += [value + weight for value in sums]
    frequencies = Counter(sums)
    return {
        "weights": weights, "N": len(sums),
        "distinct_sums": len(frequencies), "excess": len(sums) - len(frequencies),
        "histogram": dict(sorted(Counter(frequencies.values()).items())),
        "collision_pairs": sum(comb(f, 2) for f in frequencies.values()),
        "maximum_disjoint_pairs": sum(f // 2 for f in frequencies.values()),
        "pess_promise": 0 < min(weights) and sum(weights) < 2**len(weights)-1,
    }


def main():
    u = frequency_data([1, 2, 3, 4, 8, 16])
    v = frequency_data([1, 3, 7, 8, 10, 11])
    assert (u["N"], u["distinct_sums"], u["excess"]) == (64, 35, 29)
    assert (v["N"], v["distinct_sums"], v["excess"]) == (64, 35, 29)
    assert u["histogram"] == {1: 6, 2: 29}
    assert v["histogram"] == {1: 18, 2: 11, 4: 6}
    assert (u["collision_pairs"], v["collision_pairs"]) == (29, 47)
    assert (u["maximum_disjoint_pairs"], v["maximum_disjoint_pairs"]) == (29, 23)
    assert u["pess_promise"] and v["pess_promise"]
    for block, moment in [(u["weights"], 122), (v["weights"], 158)]:
        for t in [1, 2, 3]:
            data = frequency_data([w * 41**j for j in range(t) for w in block])
            assert data["N"] == 64**t
            assert data["distinct_sums"] == 35**t
            assert data["collision_pairs"] == (moment**t - 64**t) // 2
            assert data["pess_promise"]
    with localcontext() as ctx:
        ctx.prec = 65
        log2_3 = Decimal(3).ln() / Decimal(2).ln()
        a = 2 * log2_3 / 7
        theta = 3 / (2 + 7 * a)
        c = 3 * a / (2 + 7 * a)
        assert Decimal("0.262777368") < c < Decimal("0.262777369")
        assert abs(a*theta - (3-2*theta)/7) < Decimal("1e-60")
        threshold = (4-7*a)/3
        assert Decimal("0.276691666") < threshold < Decimal("0.276691667")
        # Exact checks at the breakpoints of the piecewise-linear envelopes.
        single_bin_cutoff, single_bin_exponent = Q(4,7), Q(2,7)
        assert single_bin_cutoff/2 == 2*(1-single_bin_cutoff)/3 == single_bin_exponent
        basic_cutoff, basic_exponent = Q(6,11), Q(3,11)
        assert single_bin_exponent-basic_exponent == Q(1,77)
        assert 2-1/basic_cutoff == Q(1,6)
        assert basic_cutoff/2 == (3-2*basic_cutoff)/7 == basic_exponent
        assert Q(1,4) < basic_exponent < Q(2,7)
        assert Q(1,3)-basic_exponent == Q(2,33)
        beta_breaks = [Q(0), Q(2,5), Q(1)]
        for beta in beta_breaks:
            old = max((2-beta)/4, 2*(1-beta)/3)
            new = max((2-beta)/4, (4-3*beta)/7)
            assert new <= old
            if beta <= Q(2,5):
                assert old-new == (2-5*beta)/21
            else:
                assert new == old
        # Basic branch range at n=64, and monotonicity of 2^(5n/11)/n^2.
        assert (6*64**2)**11 <= 2**(5*64)
        assert 65**22 <= 2**5 * 64**22
        # Selected exact transfer examples supplement the symbolic proof.
        for exponent in [Q(2,5), Q(9,20), Q(1,2)]:
            cutoff = 3/(2+7*exponent)
            target = 3*exponent/(2+7*exponent)
            assert exponent*cutoff == (3-2*cutoff)/7 == target
            assert target >= Q(1,4)
        output = {"u": u, "v": v, "radix_products_checked": [1, 2, 3],
                  "a": str(a), "theta": str(theta), "c": str(c),
                  "single_bin_cutoff": str(single_bin_cutoff),
                  "single_bin_exponent": str(single_bin_exponent),
                  "fixed_table_gain_in_pess_exponent": str(Q(1,77)),
                  "basic_cutoff": str(basic_cutoff),
                  "basic_exponent": str(basic_exponent),
                  "generic_ess_crossover_beta": str(threshold),
                  "exact_envelope_breakpoints": [str(x) for x in beta_breaks],
                  "small_excess_range_n_ge_64": True,
                  "scope": "Illustrations and arithmetic; not a quantum simulation."}
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
