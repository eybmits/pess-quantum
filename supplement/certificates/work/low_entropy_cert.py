"""Rational rate bounds for a planted-direction entropy pruning schedule."""
from fractions import Fraction as F
from functools import lru_cache

import skew_low_certificate as base


SCALE = 10**12

def up(a):
    return F((a*SCALE).__ceil__(),SCALE)


def down(a):
    return F((a*SCALE).__floor__(),SCALE)


NTERM = 7
ALO = tuple(down(1/(base.LN2_HI*(2*j)*(2*j-1))) for j in range(1,NTERM+1))
AHI = tuple(up(1/(base.LN2_LO*(2*j)*(2*j-1))) for j in range(1,NTERM+1))


@lru_cache(maxsize=400000)
def min_bias_squared(tau):
    """Lower bound z², where 1-H((1-z)/2)=tau. Entropy is binary."""
    tau=down(tau); high=min(F(1),up(tau/ALO[0])); low=F(0)
    for _ in range(3):
        coefficient=up(sum(a*high**i for i,a in enumerate(AHI))+(1-sum(ALO))*high**NTERM)
        low=down(tau/coefficient)
        high=min(high,up((tau-sum(a*low**(i+1) for i,a in enumerate(ALO) if i))/ALO[0]))
    return low


def output_deficit(tau,rho2):
    # F(rho z)=rho² tau - sum_{j>=2} a_j (rho²-rho^(2j)) z^(2j).
    tau=up(tau);bias=min_bias_squared(tau)
    return up(rho2*tau-sum(a*(rho2-rho2**(j+1))*bias**(j+1) for j,a in enumerate(ALO) if j))
