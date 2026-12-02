#!/usr/bin/env python3
"""Recompute the nine-slot numerical certificate using only Python's standard library.

The polynomial coefficients are derived from the words and weights. An exact
enumeration tests the physical forbidden-pair model for one-site groups.
The uniform finite-board bound for growing groups is proved in Lean and is
used as a premise for the optional finite-size conclusion printed here.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import accumulate, permutations
from math import factorial


WORDS = (
    ("000000000", 148),
    ("000000123", 451),
    ("000123000", 424),
    ("000123321", 1416),
    ("120003002", 153),
    ("123000000", 380),
    ("123000123", 1373),
    ("123123000", 1399),
    ("123123132", 1441),
    ("123213213", 1385),
    ("123213312", 1430),
)
WEIGHT_DENOMINATOR = 10_000
SLOTS = 9
GROUPS = frozenset("123")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_weights():
    require(len(WORDS) == 11, "Expected eleven words")
    require(len({word for word, _ in WORDS}) == len(WORDS), "Duplicate word")
    require(
        all(len(word) == SLOTS and set(word) <= GROUPS | {"0"} for word, _ in WORDS),
        "Invalid word",
    )
    require(all(weight > 0 for _, weight in WORDS), "Weight must be positive")
    require(sum(weight for _, weight in WORDS) == WEIGHT_DENOMINATOR, "Incorrect total weight")


def pair_coefficients(first, second):
    """Integrate the exact comparison profile for a fixed ordered word pair.

    For u,v unvisited group counts and s completed double-tour slots, the
    profile within a double tour is (uv/9) z**s exp(-x/3), where z=exp(-1/3).
    For a fresh mixed tour on the first side it is ((u-x)v/9) z**s.
    A slot takes 1/3 of a normalized time unit, with 0 <= x <= 1.
    Return integer coefficients scaled by 54 for area and by 9 for endpoint.
    """
    area = [0] * (SLOTS + 1)
    end = [0] * (SLOTS + 1)
    first_remaining = set(GROUPS)
    second_remaining = set(GROUPS)
    doubles = 0
    for a, b in zip(first, second):
        u, v = len(first_remaining), len(second_remaining)
        if a != "0" and b != "0":
            integral = 6 * u * v
            area[doubles] += integral
            area[doubles + 1] -= integral
            doubles += 1
        elif b == "0" and a in first_remaining:
            area[doubles] += (2 * u - 1) * v
            first_remaining.remove(a)
        elif a == "0" and b in second_remaining:
            area[doubles] += u * (2 * v - 1)
            second_remaining.remove(b)
        else:
            area[doubles] += 2 * u * v
    end[doubles] = len(first_remaining) * len(second_remaining)
    return area, end


def mixture_coefficients():
    area = [0] * (SLOTS + 1)
    end = [0] * (SLOTS + 1)
    for first, w1 in WORDS:
        for second, w2 in WORDS:
            pair_area, pair_end = pair_coefficients(first, second)
            for j in range(SLOTS + 1):
                area[j] += w1 * w2 * pair_area[j]
                end[j] += w1 * w2 * pair_end[j]
    return area, end


def exp_negative_bounds(x):
    """Alternating Taylor sums of orders 25 and 24 enclose exp(-x)."""
    require(0 <= x <= 1, "Exponential enclosure is for 0 <= x <= 1")
    term = total = Fraction(1)
    for j in range(1, 25):
        term *= -x / j
        total += term
    return total - term * x / 25, total


def polynomial_bounds(coefficients, denominator, lower, upper):
    """Enclose a polynomial by choosing the endpoints term by term."""
    lo, hi = Fraction(0), Fraction(0)
    for j, coefficient in enumerate(coefficients):
        left, right = coefficient * lower**j, coefficient * upper**j
        lo += min(left, right)
        hi += max(left, right)
    return lo / denominator, hi / denominator


def exact_prefix_survival_one_site_groups(locations):
    """For each word pair, enumerate one fixed relative permutation per period."""
    weight_misses = [0] * (SLOTS + 1)
    label_differences = tuple(permutations(range(locations)))
    for first, w1 in WORDS:
        for second, w2 in WORDS:
            pairs = tuple((int(a), int(b)) for a, b in zip(first, second))
            first_hit_counts = [0] * (SLOTS + 2)
            for relabel in label_differences:
                first_hit = next(
                    (j for j, (a, b) in enumerate(pairs, 1) if relabel[b] == a),
                    SLOTS + 1,
                )
                first_hit_counts[first_hit] += 1
            hits_by_prefix = accumulate(first_hit_counts[: SLOTS + 1])
            for h, hits in enumerate(hits_by_prefix):
                weight_misses[h] += w1 * w2 * (len(label_differences) - hits)
    denominator = WEIGHT_DENOMINATOR**2 * factorial(locations)
    return [Fraction(numerator, denominator) for numerator in weight_misses]


def check_small_boards():
    base = None
    for n in (4, 5, 6):
        survival = exact_prefix_survival_one_site_groups(n)
        require(survival[0] == 1 and survival[1] == 1 - Fraction(1, n), "Bad prefix indexing")
        require(all(a >= b for a, b in zip(survival, survival[1:])), "Nonmonotone survival")
        require(survival[-1] < 1, "The enumerated period must allow meetings")
        if base is None:
            base = survival
        else:
            penalty = sum(Fraction(1, j) for j in range(5, n + 1))
            require(all(a <= b + penalty for a, b in zip(survival, base)), "Padding bound failed")
        area = sum(survival[:-1]) / n
        cost = area / (1 - survival[-1])
        print(f"L=1, N={n}: exact normalized period-renewal cost = {cost}")


def check_asymptotic_arithmetic(area_coeff, end_coeff):
    z_lo, z_hi = exp_negative_bounds(Fraction(1, 3))
    area_lo, area_hi = polynomial_bounds(area_coeff, 54 * WEIGHT_DENOMINATOR**2, z_lo, z_hi)
    end_lo, end_hi = polynomial_bounds(end_coeff, 9 * WEIGHT_DENOMINATOR**2, z_lo, z_hi)
    area_cap = Fraction("0.8126699")
    end_cap = Fraction("0.0193894")
    strategy_cap = Fraction("0.82874")
    classical_floor = Fraction("0.82888")
    require(0 <= area_lo <= area_hi <= area_cap, "Area enclosure failed")
    require(0 <= end_lo <= end_hi <= end_cap < 1, "Terminal enclosure failed")
    require(area_cap / (1 - end_cap) < strategy_cap < classical_floor, "Separation failed")

    # The optimized Anderson-Weber coefficient is the larger root of
    # x**2 - d*x + d - 3/4 = 0, with d=exp(-1). At the proposed lower
    # bound x<1, the polynomial increases with d. Hence a negative
    # value at d_hi proves the actual polynomial negative, and x
    # is strictly between the two real roots.
    _, d_hi = exp_negative_bounds(Fraction(1))
    x = classical_floor
    require(x < 1 and x*x + (1 - x)*d_hi - Fraction(3, 4) < 0, "Classical comparison failed")

    # The proven finite-board estimate uses M=3L+1. On the three sizes
    # M, M+1, M+2, physical N >= 5,000,002 implies M >= 5,000,000.
    m = 5_000_000
    denominator = 1 - end_cap - Fraction(175, m)
    require(denominator > 0, "Finite renewal denominator must be positive")
    require((area_cap + Fraction(534, m)) / denominator <= classical_floor, "Finite bound failed")

    with localcontext() as context:
        context.prec = 18
        ratio = (area_lo / (1 - end_lo) + area_hi / (1 - end_hi)) / 2
        approximation = Decimal(ratio.numerator) / Decimal(ratio.denominator)
    print(f"Recomputed A*/(1-B*) ≈ {approximation}")
    print("Exact rational check: A*/(1-B*) < 0.82874 < 0.82888 < classical coefficient.")
    print("Finite arithmetic check: the proven finite-board bound gives R_N/N <= 0.82888")
    print("for every physical N >= 5,000,002.")


def main():
    check_weights()
    area_coeff, end_coeff = mixture_coefficients()
    print(f"Area numerators (denominator {54 * WEIGHT_DENOMINATOR**2}): {area_coeff}")
    print(f"Endpoint numerators (denominator {9 * WEIGHT_DENOMINATOR**2}): {end_coeff}")
    check_asymptotic_arithmetic(area_coeff, end_coeff)
    check_small_boards()
    print("Uniform growing-board estimate and all-sizes transfer are supplied by Lean.")


if __name__ == "__main__":
    main()
