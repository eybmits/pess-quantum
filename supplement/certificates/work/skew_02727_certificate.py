"""Recheck both existing schedules at the parameters for the rate 0.2727."""
from fractions import Fraction as F
import json
from pathlib import Path

import skew_high_bounds as high
import skew_low_certificate as low


def main():
    directory = Path(__file__).parent
    d, t = F(".705835"), F(".352918")
    low.D = high.D = d
    low.LMAX = 1-d
    low.BUDGET = high.T = t
    low_rows = json.loads((directory / "skew_low_witnesses.json").read_text(),
                          parse_float=str)
    high_rows = json.loads((directory / "skew_high_rows.json").read_text(),
                           parse_float=F, parse_int=F)
    assert F(low_rows[0]["lo"]) == F(".17") and F(low_rows[-1]["hi"]) >= F(".45")
    assert all(F(a["hi"]) == F(b["lo"]) for a, b in zip(low_rows, low_rows[1:]))
    overlap = F(".45")
    high_rows = [dict(row, lo=max(row["lo"], overlap))
                 for row in high_rows if row["hi"] > overlap]
    assert high_rows[0]["lo"] == overlap and high_rows[-1]["hi"] == F(".6")
    assert all(a["hi"] == b["lo"] for a, b in zip(high_rows, high_rows[1:]))
    maxima = (max(low.verify(row)[0] for row in low_rows),
              max(high.verify_asymmetric(row) for row in high_rows),
              high.verify_symmetric(), d/2)
    assert max(maxima) < t and t/(2-d) < F(".2727") < F(3, 11)
    print("Maximum low, high asymmetric, high symmetric and sampler rates:")
    print(*(float(x) for x in maxima))
    print("Global composition:", t/(2-d), "< 2727/10000")


if __name__ == "__main__":
    main()
