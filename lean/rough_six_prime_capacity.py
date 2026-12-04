"""Exact capacity certificate for the complete rough six-prime layer."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path

previous = run_path(Path(__file__).with_name("rough_triple_capacity.py"))
ordered_mass = previous["ordered_mass"]
log_bounds = previous["log_bounds"]
Q = Fraction

# alpha endpoints, upper T, lower+upper Q, lower T+F, upper F,
# lower+upper six, lower odd reserve. Count columns are in hundredths.
ROWS = (
    (525, 530, 1028, 1977, 2050, 3032, 2308, 1828, 1996, 1591),
    (530, 560, 1028, 1907, 2037, 2897, 2289, 1712, 1974, 1425),
    (560, 600, 1006, 1822, 1966, 2739, 2178, 1574, 1850, 1268),
    (600, 640, 977, 1745, 1879, 2598, 2044, 1453, 1704, 1134),
    (640, 680, 950, 1674, 1800, 2471, 1925, 1347, 1575, 1029),
    (680, 720, 925, 1609, 1727, 2355, 1817, 1251, 1460, 942),
    (720, 760, 902, 1549, 1661, 2249, 1719, 1166, 1359, 852),
    (760, 800, 880, 1493, 1599, 2153, 1630, 1090, 1267, 776),
    (800, 830, 859, 1454, 1542, 2085, 1549, 1037, 1185, 725),
    (830, 850, 843, 1429, 1502, 2044, 1493, 1004, 1129, 694),
)


def verify():
    assert ROWS[0][0] == 525 and ROWS[-1][1] == 850
    assert all(left[1] == right[0] for left, right in zip(ROWS, ROWS[1:]))
    reserve_ranges = (
        (525, 530, 916, 800),
        (530, 560, 888, 740),
        (560, 600, 888, 740),
        (600, 640, 888, 740),
        (640, 680, 896, 750),
        (680, 720, 921, 800),
        (720, 760, 946, 860),
        (760, 800, 970, 910),
        (800, 830, 970, 925),
        (830, 850, 970, 925),
    )
    assert len(ROWS) == len(reserve_ranges)
    for row, old in zip(ROWS, reserve_ranges):
        lo, hi, t_upper, q_lower, q_upper, tf_lower, f_upper, v_lower, v_upper, w_lower = row
        assert (lo, hi) == old[:2]
        a, c = Q(lo, 100000), Q(hi, 100000)
        theta, cap = Q(old[2], 1000), Q(old[3], 1000)
        assert theta <= min(
            Q(97, 100), max(Q(111, 125), Q(1, 2) + 62*a, Q(29, 2) - 2563*c)
        )
        assert Q(17, 30) + Q(13, 30)*cap < theta

        def full(h, upper):
            return ordered_mass(a if upper else c, h, Q(h, h + 1), upper, Q(1), Q(1))

        def reserve(h):
            return ordered_mass(c, h, min(cap, Q(h, h + 1)), False, theta, cap)

        log_two_low, log_two_high = log_bounds(Q(2))
        small = previous["OLD_CAP"]
        old_semi_min = 4*log_two_low + log_bounds(small*(1-c)/(16*c*(1-small)))[0]
        all_semi_max = 4*log_two_high + log_bounds((1-a)/(16*a))[1]
        assert full(2, True) - old_semi_min + 1 < Q(t_upper, 100)
        assert full(3, False) > Q(q_lower, 100)
        assert full(3, True) < Q(q_upper, 100)
        assert full(2, False) + full(4, False) - all_semi_max + 1 > Q(tf_lower, 100)
        assert full(4, True) < Q(f_upper, 100)
        assert full(5, False) > Q(v_lower, 100)
        assert full(5, True) < Q(v_upper, 100)
        assert sum(reserve(h) for h in (6, 8, 10, 12, 14)) > Q(w_lower, 100)
        margins = (
            q_lower-t_upper,
            tf_lower-q_upper,
            v_lower-f_upper+q_lower-t_upper,
            w_lower+tf_lower-q_upper-v_upper,
        )
        assert min(margins) >= 63
        print(lo, hi, margins, flush=True)


if __name__ == "__main__":
    verify()
