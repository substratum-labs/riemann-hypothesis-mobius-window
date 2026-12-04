from fractions import Fraction as Q
from math import ceil, factorial, floor

SCALE = 10**7
N = 120
OLD_CAP = Q(3, 16)


def log_bounds(ratio):
    t = (ratio - 1) / (ratio + 1)
    value = 2 * sum(t**k / k for k in range(1, 24, 2))
    return value, value + 2 * t**25 / (25 * (1 - t*t))


def weights(b, alpha, upper):
    result = [0] * (N + 1)
    for j in range(1, N + 1):
        endpoint = b * j / N
        lower = max(alpha, b * (j - 1) / N)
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


if __name__ == "__main__":
    for row in ROWS:
        print(row, verify(row))
    print("Even grid center", verify_even_grid_center())
    print("Bracketed triples", verify_bracketed_triples())
    print("Complete rough triples", verify_complete_rows())
    print("Directed four-prime pairs", verify_four_prime_rows())
    print("Complete rough four-prime layer", verify_full_four_rows())
