#!/usr/bin/env python3
"""Check same-size Anderson–Weber comparisons using pair-specific estimates."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path
import sys

sys.dont_write_bytecode = True

from verify_routes import (WEIGHT_DENOMINATOR, exponential_bounds, load_distribution,
                    mixture_coefficients, polynomial_bounds)

BOARD_MINIMUM = 1000
CLASSICAL_ERROR = Q(6)
CLASSICAL_LIMIT_LOWER = Q("0.8288849")


def error_coefficient(gates, doubles, board_minimum):
    """Bound N times a single error over all grid points in a slot."""
    a0, b0, a1, b1, home_may_survive = gates
    remaining = board_minimum - 1
    gate_difference = max(Q(0), (
        2 * max(a + b - 2 * a * b for a in (a0, a1) for b in (b0, b1))
        + Q(4, remaining) - a1 * b1
    ))
    gate_mass_upper = min(Q(1), a0 * b0 + Q(4, board_minimum))
    degree = max(
        (sum(n for pair, n in doubles.items() if pair[axis] == group)
         for axis in (0, 1) for group in "123"),
        default=0,
    )
    pairs = sum(doubles.values())
    duplicates = sum(n * (n - 1) // 2 for n in doubles.values())
    scale2 = Q(board_minimum, board_minimum - 2)
    scale3 = Q(board_minimum, board_minimum - 3)
    conditional_error = scale2 * (
        1 + 4 * degree + duplicates + Q(pairs, 3) * (scale3 + 1)
    )
    return (gate_difference + int(home_may_survive)
            + (gate_mass_upper * conditional_error if pairs else 0))


def route_errors(first, second):
    left, right = set("123"), set("123")
    doubles = Counter()
    home_may_survive = True
    area = Q()
    for a, b in zip(first, second):
        a0, b0 = Q(len(left), 3), Q(len(right), 3)
        home_at_start = home_may_survive
        if a != "0" and b != "0":
            doubles[a, b] += 1
        elif a == b == "0":
            home_may_survive = False
        elif b == "0":
            left.discard(a)
        else:
            right.discard(b)
        a1, b1 = Q(len(left), 3), Q(len(right), 3)
        area += error_coefficient(
            (a0, b0, a1, b1, home_at_start), doubles, BOARD_MINIMUM
        ) / 3
    end = error_coefficient((a1, b1, a1, b1, home_may_survive), doubles, BOARD_MINIMUM)
    return area, end


def verify(slots):
    distribution = load_distribution(slots)
    ac, bc = mixture_coefficients(distribution, slots)
    zl, zu = exponential_bounds()
    _, au = polynomial_bounds(ac, 54 * WEIGHT_DENOMINATOR**2, zl, zu)
    _, bu = polynomial_bounds(bc, 9 * WEIGHT_DENOMINATOR**2, zl, zu)
    area_error, end_error = Q(), Q()
    for left, lw in distribution:
        for right, rw in distribution:
            ea, eb = route_errors(left, right)
            area_error += lw * rw * ea
            end_error += lw * rw * eb
    area_error = 1 + area_error / WEIGHT_DENOMINATOR**2
    end_error /= WEIGHT_DENOMINATOR**2
    assert area_error > 0 and end_error > 0

    def finite_upper(n):
        denom = 1 - bu - end_error / n
        return (au + area_error / n) / denom if denom > 0 else None

    def certifies(n, gap):
        upper = finite_upper(n)
        return upper is not None and upper + gap < CLASSICAL_LIMIT_LOWER - CLASSICAL_ERROR / n

    for gap in map(Q, ("0", "0.0001", "0.00015", "0.0002")):
        if au / (1 - bu) >= CLASSICAL_LIMIT_LOWER - gap:
            continue
        lo, hi = BOARD_MINIMUM - 1, BOARD_MINIMUM
        while not certifies(hi, gap):
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if certifies(mid, gap):
                hi = mid
            else:
                lo = mid
        assert certifies(hi, gap)
        print(f"{slots:2} slots, normalized gap {gap}, N >= {hi:,}")
    print(f"  error coefficients: A {float(area_error):.9f}, B {float(end_error):.9f}")


if __name__ == "__main__" and len(sys.argv) == 1:
    run_path(str(Path(__file__).resolve().with_name("classical_benchmark.py")),
             run_name="__main__")
elif __name__ == "__main__":
    if sys.argv[1:] != ["--legacy"]:
        raise SystemExit("Usage: python3 -B pair_bounds.py [--legacy]")
    assert Q(1, factorial(8)) <= Q(1, 4)   # (N+1)/(N+2)! <= 1/4 for N >= 7
    # For p <= 3/4, the concave lower bound for the renewal denominator
    # has its minimum at an endpoint, each strictly exceeding 2/5.
    g = 1 - Q(1, BOARD_MINIMUM)
    assert g - Q(3, 8) > Q(2, 5)
    assert g * Q(7, 16) - Q(3, 128) > Q(2, 5)
    assert g**2 * Q(9, 7) > 1
    assert max(Q(2), 3 * Q(3, 4)**2 - 2 * Q(3, 4) + 2) / Q(2, 5) < CLASSICAL_ERROR

    # Verify the lower bound for the classical limiting coefficient by minimizing
    # the quadratic A_0(p) - c * (1-B_0(p)) on all real p.
    d = sum(Q((-1)**j, factorial(j)) for j in range(20))
    c = CLASSICAL_LIMIT_LOWER
    # The residual is decreasing in d since c < 1.
    du = d + Q(1, factorial(20))
    qa = 1 - du + c * (1 + du)
    qb = -1 + 2 * du - 2 * c * du
    qc = (1 - c) * (1 - du)
    assert qa > 0 and 4 * qa * qc > qb**2
    for slots in (12, 15, 18):
        verify(slots)
