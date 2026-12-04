"""Directed rational checks for the two-level ordinary-RAM short relation note."""
from fractions import Fraction

from mixed_channel_bounds import entropy


def check_row(low, high, b, bound):
    """Use monotonicity on [low,high] to certify its endpoint costs."""
    # The root Plotkin condition is hardest at low. For the inner one,
    # w(s)/2−s has negative slope, so low is again the worst endpoint.
    assert 2 * b * (1 - b) * (1 - low) < low
    assert (low / 2 + b * (1 - low)) / 2 < low
    w = high / 2 + b * (1 - high)
    p_lower = (1 - high) * entropy(b)[0]
    assert p_lower > w
    # h'(w) = (1/2) log2((2-w)/w) > 1 in this range.
    assert 0 < w < Fraction(2, 5)
    h_upper = entropy(w / 2)[1]
    time_upper = max(h_upper / 2, h_upper - w, 2 * h_upper - w - p_lower)
    assert time_upper < bound < Fraction(3, 11)
    print(f"{str(low):>9} to {str(high):>9}: T <= {float(time_upper):.9f}")


def main():
    s = Fraction(1, 12)
    assert (entropy(s)[1] + s) / 2 < Fraction(1, 4)
    for end, b, bound in [
        (".115", ".045", ".230"),
        (".145", ".065", ".262"),
        (".155", ".09", ".260"),
        (".165", ".10", ".268"),
        (".17", ".11", ".270"),
        (".1725", ".115", ".271"),
        (".1748", ".118", ".272"),
        (".175", ".12", ".272"),
    ]:
        high = Fraction(end)
        check_row(s, high, Fraction(b), Fraction(bound))
        s = high
    assert s == Fraction(7, 40)


if __name__ == "__main__":
    main()
