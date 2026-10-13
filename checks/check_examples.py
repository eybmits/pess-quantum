"""Exact examples and exponent arithmetic; not a quantum simulation."""
from collections import Counter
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
    # Each excess envelope is affine between the listed breakpoints, so exact
    # endpoint checks verify their ordering on the entire interval 0 <= beta <= 1.
    # The dense-only comparison is historical; VTAA is the current closer hybrid.
    single_bin_cutoff, single_bin_exponent = Q(4,7), Q(2,7)
    assert single_bin_cutoff/2 == 2*(1-single_bin_cutoff)/3 == single_bin_exponent
    vtaa_cutoff, vtaa_exponent = Q(5,9), Q(5,18)
    assert vtaa_cutoff/2 == Q(1,2)-2*vtaa_cutoff/5 == vtaa_exponent
    assert 2-1/vtaa_cutoff == Q(1,5)
    basic_cutoff, basic_exponent = Q(6,11), Q(3,11)
    assert single_bin_exponent-basic_exponent == Q(1,77)
    assert vtaa_exponent-basic_exponent == Q(1,198)
    assert basic_exponent < vtaa_exponent < single_bin_exponent
    assert 2-1/basic_cutoff == Q(1,6)
    assert basic_cutoff/2 == (3-2*basic_cutoff)/7 == basic_exponent
    assert Q(1,4) < basic_exponent < Q(2,7)
    assert Q(1,3)-basic_exponent == Q(2,33)
    beta_breaks = [Q(0), Q(2,5), Q(1)]
    for beta in beta_breaks:
        dense_only = max((2-beta)/4, 2*(1-beta)/3)
        vtaa = max((2-beta)/4, Q(3,5)-beta/2)
        new = max((2-beta)/4, (4-3*beta)/7)
        assert new <= vtaa <= dense_only
        if beta <= Q(2,5):
            assert dense_only-new == (2-5*beta)/21
            assert vtaa-new == (2-5*beta)/70
        else:
            assert new == vtaa == dense_only
    # Basic branch range at n=64, and monotonicity of 2^(5n/11)/n^2.
    assert (6*64**2)**11 <= 2**(5*64)
    assert 65**22 <= 2**5 * 64**22
    output = {"u": u, "v": v, "radix_products_checked": [1, 2, 3],
              "single_bin_cutoff": str(single_bin_cutoff),
              "single_bin_exponent": str(single_bin_exponent),
              "historical_dense_only_gain_in_pess_exponent": str(Q(1,77)),
              "vtaa_cutoff": str(vtaa_cutoff),
              "vtaa_exponent": str(vtaa_exponent),
              "gain_over_vtaa_hybrid_in_pess_exponent": str(Q(1,198)),
              "vtaa_comparison_scope": "Derived hybrid with the current collision lemma, not a published record or optimality barrier.",
              "basic_cutoff": str(basic_cutoff),
              "basic_exponent": str(basic_exponent),
              "exact_envelope_breakpoints": [str(x) for x in beta_breaks],
              "small_excess_range_n_ge_64": True,
              "scope": "Illustrations and arithmetic; not a quantum simulation."}
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
