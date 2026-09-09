"""Exact examples and exponent arithmetic; not a quantum simulation."""
from collections import Counter
from decimal import Decimal, localcontext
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
        theta = 2 / (2 + 3 * a)
        c = 2 * a / (2 + 3 * a)
        assert Decimal("0.269668680") < c < Decimal("0.269668681")
        assert abs(a*theta - 2*(1-theta)/3) < Decimal("1e-60")
        output = {"u": u, "v": v, "radix_products_checked": [1, 2, 3],
                  "a": str(a), "theta": str(theta), "c": str(c),
                  "scope": "Illustrations and arithmetic; not a quantum simulation."}
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
