"""Directed rational certificate for the birthday alternative on the filler layer."""

from fractions import Fraction as F

from mixed_channel_bounds import entropy


def bound_interval(low, high, b):
    # w(s) increases, p(s) decreases. H(w/2)-w increases up to w=2/5.
    w_low = low / 2 + b * (1 - low)
    w = high / 2 + b * (1 - high)
    p = (1 - high) * entropy(b)[0]
    assert 0 < w_low <= w < F(2, 5)
    assert w_low / 2 < low and w < p
    child_entropy = entropy(w / 2)[1]
    # Bound the two terms in the ambient-layer birthday cost separately.
    assert b * (1 - low) < F(1, 2)
    birthday = entropy(b * (1 - low))[1] - p / 2
    return max(child_entropy / 2, child_entropy - w, 2 * child_entropy - w - p, birthday)


def main():
    low = F(1, 12)
    assert (entropy(low)[1] + low) / 2 < F(1, 4)
    for hi, b, bound in [
        ('.115', '.0716', '.209'),
        ('.145', '.0980', '.240'),
        ('.160', '.1134', '.254'),
        ('.170', '.1247', '.2621'),
        ('.171', '.1259', '.2629'),
        ('.172', '.1271', '.2638'),
        ('.173', '.1283', '.2646'),
        ('.174', '.1295', '.2655'),
        ('.175', '.1308', '.2663'),
        ('.180', '.1357', '.2710'),
    ]:
        high = F(hi)
        cost = bound_interval(low, high, F(b))
        assert cost < F(bound)
        print(f'{str(low):>9} to {str(high):>9}: T <= {float(cost):.10f}')
        low = high


if __name__ == '__main__':
    main()
