"""Rigorous restricted-template entropy barrier for uncorrelated binary pivot channels."""
from fractions import Fraction
import numpy as np
from mixed_channel_bounds import entropy, log_interval


def main():
    grid = 4096
    den = 2*grid
    scale = 10**9
    ln2_lo, ln2_hi = log_interval(Fraction(2))
    g_lo = np.zeros(den+1, dtype=np.int64)
    g_hi = np.zeros(den+1, dtype=np.int64)
    for k in range(1, den+1):
        p = Fraction(k,den)
        lnlo, lnhi = log_interval(p)
        lo, hi = -p*lnhi/ln2_hi, -p*lnlo/ln2_lo
        g_lo[k] = (scale*lo).__floor__()
        g_hi[k] = (scale*hi).__ceil__()
    H_lo = g_lo+g_lo[::-1]
    H_hi = g_hi+g_hi[::-1]
    j = np.arange(grid+1)
    worst = None
    for i in range(grid+1):
        # A is Bernoulli ((i+j)/(2N)); Z mass probabilities:
        # (i/(2N), (N-j)/(2N), (N-i+j)/(2N)).
        expr = 2*6311*H_lo[i+j] + 2*6193*(g_lo[i]+g_lo[grid-j]+g_lo[grid-i+j])
        expr -= 8008*(H_hi[2*i]+H_hi[2*j])
        bound = int(expr.min())
        worst = bound if worst is None else min(worst, bound)
    # No int64 overflow: each entropy term is <= 2 at scale 1e9.
    grid_lower = Fraction(worst, 22000*scale)
    delta = Fraction(1, 2*grid)
    h_delta = entropy(delta)[1]
    # TVs of U,Z <= delta; H(U|X) averages binary entropy changes.
    correction = (6311*h_delta + 6193*(h_delta+delta) + 8008*h_delta)/11000
    lower = grid_lower - correction
    assert lower > Fraction(6,11)
    print(f"grid lower bound {float(grid_lower):.9f}")
    print(f"continuity loss at most {float(correction):.9f}")
    print(f"continuous lower bound {float(lower):.9f} > 6/11")


if __name__ == "__main__":
    main()
