from fractions import Fraction as Q
from math import ceil, factorial, floor

SCALE = 10**7
N = 120
OLD_CAP = Q(3, 16)


def log_bounds(ratio):
    t = (ratio - 1) / (ratio + 1)
    value = 2 * sum(t**k / k for k in range(1, 24, 2))
    return value, value + 2 * t**25 / (25 * (1 - t*t))


def weights(b, alpha, upper, bins=N):
    result = [0] * (bins + 1)
    for j in range(1, bins + 1):
        endpoint = b * j / bins
        lower = max(alpha, b * (j - 1) / bins)
        if endpoint > lower:
            lo, hi = log_bounds(endpoint / lower)
            result[j] = ceil(SCALE * hi) if upper else floor(SCALE * lo)
    return result


def mass(b, alpha, h, upper, cutoff=0, factor_cap=None):
    limit = N + h if upper else N
    weight = weights(b, alpha, upper)
    if factor_cap is not None:
        assert not upper
        weight = [value if b * j / N <= factor_cap else 0
                  for j, value in enumerate(weight)]
    counts = [1] + [0] * limit
    for _ in range(h):
        counts = [
            sum(weight[j] * counts[s - j] for j in range(1, min(N, s) + 1))
            for s in range(limit + 1)
        ]
    return sum(
        Q(value, factorial(h) * SCALE**h)
        / (1 - b * (s if upper else max(s - h, 0)) / N)
        for s, value in enumerate(counts)
        if b * (s if upper else max(s - h, 0)) / N >= cutoff
    )


ROWS = (
    # alpha endpoints, product exponent, count upper, reserve and debit lower.
    (525, 532, 230, 715, 983, 376),
    (560, 630, 240, 710, 841, 359),
    (630, 650, 415, 985, 1818, 356),
    (650, 850, 450, 1031, 1499, 329),
)


def verify(row):
    lo, hi, b, demand_max, reserve_min, debit_min = row
    lo, hi, b = Q(lo, 100000), Q(hi, 100000), Q(b, 1000)
    assert mass(b, lo, 2, True) < Q(demand_max, 100)
    reserve = sum(mass(b, hi, h, False) for h in (3, 5, 7, 9))
    assert reserve > Q(reserve_min, 100)
    ratio = OLD_CAP * (1 - hi) / (hi * (1 - OLD_CAP))
    debit = 4 * log_bounds(Q(2))[0] + log_bounds(ratio / 16)[0]
    assert debit > Q(debit_min, 100)
    assert Q(636403, 185625) < Q(343, 100)
    margin = reserve_min - demand_max + debit_min - 100 - 343
    assert margin >= 47

    theta = Q(17, 30) + Q(13, 30) * b + Q(1, 12000)
    if hi <= Q(532, 100000):
        assert 2 / (2500 * hi) > Q(37, 250)
        exponent = Q(17, 20) - (2 - theta) / (2500 * hi)
    else:
        assert 2 / (2500 * lo) < Q(37, 250)
        exponent = Q(351, 500) + theta / (2500 * lo)
    assert exponent < Q(74992, 100000)
    return margin, exponent


def verify_even_grid_center():
    lo, hi = Q(532, 100000), Q(560, 100000)
    cap = Q(17, 75)
    demand = mass(cap, lo, 2, True)
    reserve = sum(mass(cap, hi, h, False) for h in (3, 5, 7, 9))
    ratio = OLD_CAP * (1 - hi) / (hi * (1 - OLD_CAP))
    debit = 4 * log_bounds(Q(2))[0] + log_bounds(ratio / 16)[0]
    assert demand < Q(703, 100)
    assert reserve > Q(901, 100)
    assert debit > Q(371, 100)
    assert Q(636403, 185625) < Q(343, 100)
    margin = Q(901-703+371-100-343, 100)
    assert margin == Q(63, 50)
    return margin

def verify_bracketed_triples():
    lo, hi = Q(532, 100000), Q(560, 100000)
    cap = Q(49, 100)
    demand = mass(cap, lo, 2, True, cutoff=Q(9, 40))
    reserve = sum(
        mass(cap, hi, h, False, cutoff=Q(23, 100)) for h in (3, 5)
    )
    assert demand < Q(516, 100)
    assert reserve > Q(1582, 100)
    margin = Q(1582 - 2 * 516, 100)
    assert margin == Q(11, 2)
    return margin



COMPLETE_ROWS = (
    # alpha endpoints, demand upper, old semiprime and reserve lower (hundredths).
    (525, 560, 1346, 371, 3461),
    (560, 630, 1310, 359, 3041),
    (630, 700, 1246, 348, 2705),
    (700, 770, 1190, 339, 2430),
    (770, 850, 1140, 329, 2173),
)


def verify_complete_rows():
    nu = Q(9, 80)
    semi_cap = Q(49, 100)
    ratio = semi_cap * (1 - nu) / (nu * (1 - semi_cap))
    balanced_semis = 3 * log_bounds(Q(2))[0] + log_bounds(ratio / 8)[0]
    from_balanced_square = log_bounds(Q(7, 25) / nu)[0]**2 / 2
    assert Q(84548, 16875) - 1 - balanced_semis < 2
    assert from_balanced_square > Q(2, 5)

    margins = []
    for lo, hi, demand_upper, old_lower, reserve_lower in COMPLETE_ROWS:
        low_alpha, high_alpha = Q(lo, 100000), Q(hi, 100000)
        demand = mass(Q(14, 25), low_alpha, 2, True)
        reserve = sum(
            mass(Q(3, 5), high_alpha, h, False, factor_cap=Q(39, 100))
            for h in (3, 5, 7, 9)
        )
        ratio = OLD_CAP * (1 - high_alpha) / (high_alpha * (1 - OLD_CAP))
        old_semis = 4 * log_bounds(Q(2))[0] + log_bounds(ratio / 16)[0]
        assert demand < Q(demand_upper, 100)
        assert old_semis > Q(old_lower, 100)
        assert reserve > Q(reserve_lower, 100)
        margin = Q(reserve_lower - 2 * (demand_upper - old_lower + 260), 100)
        assert margin >= Q(31, 100)
        margins.append(margin)
    return margins



FOUR_PRIME_ROWS = (
    # alpha endpoints, source upper and spare opposite-sign inventory in hundredths.
    (525, 560, 1951, 2368),
    (560, 600, 1866, 2177),
    (600, 640, 1778, 2011),
    (640, 680, 1698, 1866),
    (680, 720, 1624, 1738),
    (720, 760, 1557, 1624),
    (760, 800, 1494, 1522),
    (800, 830, 1437, 1452),
    (830, 850, 1396, 1408),
)


def verify_four_prime_rows():
    margins = []
    for lo, hi, source_upper, reserve_lower in FOUR_PRIME_ROWS:
        a, c = Q(lo, 100000), Q(hi, 100000)
        source = mass(Q(551, 1000), a, 3, True)
        reserve = mass(
            Q(3, 5), c, 4, False, cutoff=Q(19, 100), factor_cap=Q(39, 100)
        )
        reserve += sum(
            mass(Q(3, 5), c, h, False, factor_cap=Q(39, 100))
            for h in (6, 8, 10)
        )
        assert source < Q(source_upper, 100) < 20
        assert reserve > Q(reserve_lower, 100)
        margin = Q(reserve_lower - source_upper, 100)
        assert margin >= Q(3, 25)
        margins.append(margin)
    return margins


def four_upper(alpha):
    b = Q(3, 4)
    step = b / N
    w = weights(b, alpha, True)
    terms = []
    for s in range(3, N + 4):
        lo = step * (s - 3)
        hi = step * s
        limit = min(N, floor((1 - lo) / step) + 1)
        weighted = 0
        for j in range(1, min(limit, s-2) + 1):
            if not w[j]:
                continue
            for k in range(max(1, s-j-limit), min(limit, s-j-1)+1):
                l = s - j - k
                weighted += w[j] * w[k] * w[l]
        kernel = 1 / (1 - hi) if hi <= Q(3,5) else 2 / (Q(83,100) - hi)
        terms.append(Q(weighted, 6 * SCALE**3) * kernel)
    return sum(terms)


def odd_reserve(alpha):
    return mass(Q(3,5),alpha,4,False,cutoff=Q(19,100),factor_cap=Q(39,100)) + sum(
        mass(Q(3,5),alpha,h,False,factor_cap=Q(39,100)) for h in (6,8,10)
    )


def semis_upper(a):
    ratio=OLD_CAP*(1-a)/(a*(1-OLD_CAP))
    return 4*log_bounds(Q(2))[1] + log_bounds(ratio/16)[1]


def triple_lower(a,c):
    return mass(Q(14,25),c,2,False,factor_cap=Q(39,100)) - semis_upper(a) - Q(23461,7200)+2


FULL_FOUR_ROWS = (
    # alpha endpoints, triple upper, four-prime donors lower, four upper,
    # actual triples lower, odd donors lower. Coefficients are in hundredths.
    (525, 560, 1235, 1669, 2364, 592, 2368),
    (560, 600, 1206, 1593, 2276, 566, 2177),
    (600, 640, 1175, 1524, 2185, 543, 2011),
    (640, 680, 1146, 1461, 2102, 522, 1866),
    (680, 720, 1119, 1403, 2026, 503, 1738),
    (720, 760, 1095, 1349, 1956, 484, 1624),
    (760, 800, 1072, 1300, 1891, 467, 1522),
    (800, 830, 1049, 1265, 1830, 456, 1452),
    (830, 850, 1032, 1243, 1788, 450, 1408),
)


def verify_full_four_rows():
    margins = []
    for lo, hi, triple_max, even_min, four_max, triple_min, odd_min in FULL_FOUR_ROWS:
        a, c = Q(lo, 100000), Q(hi, 100000)
        ratio = OLD_CAP * (1 - c) / (c * (1 - OLD_CAP))
        old_semis_lower = 4 * log_bounds(Q(2))[0] + log_bounds(ratio / 16)[0]
        triple_upper = mass(Q(14, 25), a, 2, True) - old_semis_lower + Q(13, 5)
        even_reserve = mass(Q(3, 5), c, 3, False, factor_cap=Q(39, 100))
        assert triple_upper < Q(triple_max, 100) < 13
        assert even_reserve > Q(even_min, 100)
        assert four_upper(a) < Q(four_max, 100) < 25
        assert triple_lower(a, c) > Q(triple_min, 100)
        assert odd_reserve(c) > Q(odd_min, 100)
        first = Q(even_min - triple_max, 100)
        second = Q(odd_min + triple_min - four_max, 100)
        assert first >= Q(211, 100)
        assert second >= Q(7, 10)
        margins.append((first, second))
    return margins



MARKED_FIVE_ROWS = (
    # alpha range, triple upper, fours lower, even reserve lower,
    # mark pool lower, five-source upper, prescribed marks.
    (525, 560, 1078, 1669, 1795, 1203, 1991, 551),
    (560, 600, 1051, 1593, 1618, 1135, 1867, 502),
    (600, 640, 1021, 1524, 1466, 1073, 1741, 463),
    (640, 680, 994, 1461, 1334, 1017, 1629, 427),
    (680, 720, 969, 1403, 1219, 966, 1528, 394),
    (720, 760, 945, 1349, 1118, 919, 1437, 364),
    (760, 800, 924, 1300, 1028, 875, 1354, 336),
    (800, 830, 902, 1265, 967, 845, 1278, 323),
    (830, 850, 886, 1243, 930, 826, 1226, 317),
)


def ordered_triple_upper(alpha):
    base = Q(2, 3)
    step = base / N
    weight = weights(base, alpha, True)
    upper = Q(0)
    for total in range(2, N + 3):
        lower_edge = step * (total - 2)
        upper_edge = step * total
        limit = min(N, floor((1 - lower_edge) / step) + 1)
        count = sum(
            weight[i] * weight[total - i]
            for i in range(max(1, total - limit), min(limit, total - 1) + 1)
        )
        assert upper_edge < Q(83, 100)
        kernel = (
            1 / (1 - upper_edge)
            if upper_edge <= Q(3, 5)
            else 2 / (Q(83, 100) - upper_edge)
        )
        upper += Q(count, 2 * SCALE**2) * kernel
    return upper


def verify_marked_five_rows():
    margins = []
    for lo, hi, triple_max, four_min, even_min, mark_min, five_max, marks in MARKED_FIVE_ROWS:
        a, c = Q(lo, 100000), Q(hi, 100000)
        ratio = OLD_CAP * (1 - c) / (c * (1 - OLD_CAP))
        small_semis_lower = 4 * log_bounds(Q(2))[0] + log_bounds(ratio / 16)[0]
        triple = ordered_triple_upper(a) - small_semis_lower + 1
        fourth = mass(Q(3, 5), c, 3, False, factor_cap=Q(39, 100))
        even = sum(
            mass(Q(3, 5), c, h, False, factor_cap=Q(39, 100))
            for h in (5, 7, 9, 11)
        )
        mark_pool = mass(
            Q(27, 50), c, 4, False, cutoff=Q(19, 100), factor_cap=Q(39, 100)
        )
        five = mass(Q(551, 1000), a, 4, True)
        assert triple < Q(triple_max, 100) < 13
        assert fourth > Q(four_min, 100)
        assert even > Q(even_min, 100)
        assert mark_pool > Q(mark_min, 100) > Q(marks, 100)
        assert five < Q(five_max, 100) < 20
        assert marks < 600
        assert four_min - triple_max - marks == 40
        margin = Q(even_min + marks - five_max, 100)
        assert margin >= Q(1, 10)
        margins.append(margin)
    return margins



ADAPTIVE_FIVE_ROWS = (
    # alpha range, mesh exponent in 1e-4, reserve and PNT caps, source cap,
    # source upper and even reserve lower in hundredths.
    (525, 530, 9160, 800, 800, 800, 2308, 2648),
    (530, 560, 8300, 600, 600, 601, 2188, 1926),
    (560, 600, 8470, 630, 630, 631, 2137, 1878),
    (600, 640, 8720, 690, 690, 800, 2119, 1908),
    (640, 680, 8968, 750, 750, 800, 1928, 1835),
    (680, 720, 9216, 800, 800, 800, 1817, 1696),
    (720, 760, 9464, 860, 800, 800, 1719, 1558),
    (760, 800, 9700, 910, 800, 800, 1630, 1426),
    (800, 830, 9700, 925, 800, 800, 1549, 1350),
    (830, 850, 9700, 925, 800, 800, 1493, 1301),
)


def ordered_mass(alpha, h, base, upper, theta, prime_cap):
    bins = 240
    step = base / bins
    weight = weights(base, alpha, upper, bins)
    # An integer stores the coefficients of a polynomial in blocks of bits.
    # Each coefficient of its h-th power is at most sum(weight)**h.
    bits = max(1, (sum(weight)**h).bit_length())
    mask = (1 << bits) - 1
    partial = [0]
    for j in range(1, bins + 1):
        partial.append(partial[-1] + (weight[j] << (bits * j)))
    powers = {}
    total_mass = Q(0)
    limit = bins + h if upper else bins
    for index_sum in range(h, limit + 1):
        left_sum = step * (index_sum - h)
        right_sum = step * index_sum
        edge = left_sum if upper else right_sum
        last_bin = floor((1 - edge) / step) + int(upper)
        last_bin = min(bins, last_bin)
        if last_bin <= 0:
            continue
        if last_bin not in powers:
            powers[last_bin] = partial[last_bin]**h
        coefficient = (powers[last_bin] >> (bits * index_sum)) & mask
        if upper:
            assert right_sum < theta
            if min(base, right_sum) <= prime_cap:
                kernel = 1 / (1 - right_sum)
            else:
                kernel = 2 / (theta - right_sum)
        else:
            kernel = 1 / (1 - left_sum)
        total_mass += Q(coefficient, factorial(h) * SCALE**h) * kernel
    return total_mass


def verify_adaptive_five_rows():
    margins = []
    for lo, hi, height, reserve_cap, prime_cap, source_cap, upper, lower in ADAPTIVE_FIVE_ROWS:
        a, c = Q(lo, 100000), Q(hi, 100000)
        theta = Q(height, 10000)
        reserve_cap, prime_cap, source_cap = [
            Q(z, 1000) for z in (reserve_cap, prime_cap, source_cap)
        ]
        actual_lower = min(
            Q(97, 100), max(Q(83, 100), Q(1, 2) + 62 * a, Q(29, 2) - 2563 * c)
        )
        assert theta <= actual_lower
        assert Q(17, 30) + Q(13, 30) * max(reserve_cap, prime_cap) < theta
        demand = ordered_mass(a, 4, source_cap, True, theta, prime_cap)
        reserve = sum(
            ordered_mass(c, h, reserve_cap, False, theta, prime_cap)
            for h in (5, 7, 9, 11)
        )
        marks = next(row[-1] for row in MARKED_FIVE_ROWS if row[0] <= lo and row[1] >= hi)
        assert demand < Q(upper, 100) < 24
        assert reserve > Q(lower, 100)
        margin = Q(lower + marks - upper, 100)
        assert margin >= Q(124, 100)
        margins.append(margin)
    return margins



COMPLETE_FIVE_MIDDLE_ROWS = (
    (530, 560, 2303, 2403, 551),
    (560, 600, 2192, 2175, 502),
    (600, 640, 2058, 1980, 463),
)


def verify_complete_five_middle_rows():
    margins = []
    theta = Q(443, 500)
    cap = Q(73, 100)
    assert Q(17, 30) + Q(13, 30) * cap < theta
    for lo, hi, demand_upper, reserve_lower, marks in COMPLETE_FIVE_MIDDLE_ROWS:
        a, c = Q(lo, 100000), Q(hi, 100000)
        demand = ordered_mass(a, 4, Q(4, 5), True, theta, cap)
        reserve = sum(
            ordered_mass(c, h, cap, False, theta, cap) for h in (5, 7, 9, 11)
        )
        assert demand < Q(demand_upper, 100) < 24
        assert reserve > Q(reserve_lower, 100)
        margin = Q(reserve_lower + marks - demand_upper, 100)
        assert margin >= Q(77, 20)
        margins.append(margin)
    return margins


if __name__ == "__main__":
    for row in ROWS:
        print(row, verify(row))
    print("Even grid center", verify_even_grid_center())
    print("Bracketed triples", verify_bracketed_triples())
    print("Complete rough triples", verify_complete_rows())
    print("Directed four-prime pairs", verify_four_prime_rows())
    print("Complete rough four-prime layer", verify_full_four_rows())
    print("Marked five-prime debits", verify_marked_five_rows())
    print("Adaptive quintic mesh", verify_adaptive_five_rows())
    print("Complete rough quintic middle rows", verify_complete_five_middle_rows())
