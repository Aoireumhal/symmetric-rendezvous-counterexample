#!/usr/bin/env python3
"""Replay the long-period rendezvous certificates with the Python standard library."""

from csv import DictReader
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
import re


WEIGHT_DENOMINATOR = 10**9
GROUPS = frozenset("123")
REFERENCE_LOWER = Fraction("0.82873847")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def load_distribution(slots):
    path = Path(__file__).with_name(f"routes-{slots}.tsv")
    with path.open(newline="") as source:
        words = [(row["route"], int(row["weight_numerator"]))
                 for row in DictReader(source, delimiter="\t")]
    require(len({word for word, _ in words}) == len(words), "Duplicate route")
    require(all(len(word) == slots and set(word) <= GROUPS | {"0"}
                and weight > 0 for word, weight in words), "Invalid route or weight")
    require(sum(weight for _, weight in words) == WEIGHT_DENOMINATOR,
            "Weights do not sum to the common denominator")
    return words


def pair_coefficients(first, second):
    """Return integer coefficients for slot integrals times 54 and endpoint times 9."""
    area = [0] * (len(first) + 1)
    end = [0] * (len(first) + 1)
    left, right = set(GROUPS), set(GROUPS)
    doubles = 0
    for a, b in zip(first, second):
        u, v = len(left), len(right)
        if a != "0" and b != "0":
            area[doubles] += 6 * u * v
            doubles += 1
            area[doubles] -= 6 * u * v
            continue
        area[doubles] += 2 * u * v
        if b == "0" and a in left:
            area[doubles] -= v
            left.remove(a)
        elif a == "0" and b in right:
            area[doubles] -= u
            right.remove(b)
    end[doubles] = len(left) * len(right)
    return area, end


def mixture_coefficients(distribution, slots):
    area = [0] * (slots + 1)
    end = [0] * (slots + 1)
    for first, first_weight in distribution:
        for second, second_weight in distribution:
            pair_area, pair_end = pair_coefficients(first, second)
            weight = first_weight * second_weight
            for degree, coefficient in enumerate(pair_area):
                area[degree] += weight * coefficient
                end[degree] += weight * pair_end[degree]
    return area, end


def exponential_bounds():
    """The order-25 and order-24 alternating sums enclose exp(-1/3)."""
    term = total = Fraction(1)
    for order in range(1, 25):
        term *= Fraction(-1, 3 * order)
        total += term
    return total - term / 75, total


def polynomial_bounds(coefficients, denominator, z_lower, z_upper):
    lower = upper = Fraction(0)
    for degree, coefficient in enumerate(coefficients):
        left = coefficient * z_lower**degree
        right = coefficient * z_upper**degree
        lower += min(left, right)
        upper += max(left, right)
    return lower / denominator, upper / denominator


def check_lean_coefficients(area, end, area_denominator, end_denominator):
    source = (Path(__file__).resolve().parent.parent / "LongEighteenNumeric.lean").read_text()
    for prefix, coefficients, denominator in (
        ("Area", area, area_denominator), ("End", end, end_denominator)
    ):
        name = f"eighteen{prefix}Coeffs"
        table = re.search(rf"def {name} : Fin 19 → ℤ := !\[([^\]]+)\]", source)
        require(table is not None, f"Missing coefficient table {name}")
        lean_coefficients = [int(value.strip()) for value in table.group(1).split(",")]
        require(lean_coefficients == coefficients, f"The route table differs from Lean's {name}")
        poly = re.search(rf"def eighteen{prefix}Poly .*? :=\s*\(∑ j : Fin 19, "
                         rf"\({name} j : ℝ\)\*z\^j.val\)/(\d+)", source)
        require(poly is not None and int(poly.group(1)) == denominator,
                f"The route denominator differs from Lean's eighteen{prefix}Poly")


def verify(slots, certified_lower, certified_upper, finite_size):
    distribution = load_distribution(slots)
    area, end = mixture_coefficients(distribution, slots)
    z_lower, z_upper = exponential_bounds()
    area_denominator = 54 * WEIGHT_DENOMINATOR**2
    end_denominator = 9 * WEIGHT_DENOMINATOR**2
    if slots == 18:
        check_lean_coefficients(area, end, area_denominator, end_denominator)
    area_lower, area_upper = polynomial_bounds(area, area_denominator, z_lower, z_upper)
    end_lower, end_upper = polynomial_bounds(end, end_denominator, z_lower, z_upper)
    require(0 <= area_lower <= area_upper, "Invalid area bounds")
    require(0 <= end_lower <= end_upper < 1, "Invalid endpoint bounds")
    ratio_lower = area_lower / (1 - end_lower)
    ratio_upper = area_upper / (1 - end_upper)
    require(Fraction(certified_lower) < ratio_lower <= ratio_upper <
            Fraction(certified_upper) < REFERENCE_LOWER, "Strict separation failed")

    prefix_error = 2 * slots**2 + 20 * slots + 10
    area_error = slots * (1 + Fraction(prefix_error, 3))
    finite_denominator = 1 - end_upper - Fraction(prefix_error, finite_size)
    require(finite_denominator > 0, "Finite renewal denominator is nonpositive")
    require((area_upper + area_error / finite_size) / finite_denominator
            < REFERENCE_LOWER, "Finite numerical bound failed")
    with localcontext() as context:
        context.prec = 21
        ratio = (ratio_lower + ratio_upper) / 2
        approximation = Decimal(ratio.numerator) / Decimal(ratio.denominator)

    print(f"{slots} slots, {len(distribution)} routes")
    print(f"  A numerator / {area_denominator}: {area}")
    print(f"  B numerator / {end_denominator}: {end}")
    print(f"  A/(1-B) ≈ {approximation}")
    print(f"  Exact enclosure: {certified_lower} < A/(1-B) < {certified_upper}")
    print(f"  Finite-board bound < {float(REFERENCE_LOWER):.8f} for N >= {finite_size:,}")


if __name__ == "__main__":
    verify(12, "0.82871404774", "0.82871404775", 200_000_000)
    verify(15, "0.82868460575", "0.82868460577", 100_000_000)
    verify(18, "0.82867653714", "0.82867653716", 125_000_000)
