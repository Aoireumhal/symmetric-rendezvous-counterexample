"""Exact finite-board checks on two small route menus."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb

import coefficients


def one_slot(L, residue=0):
    """Equal mixture of wait and tour. A tour-tour prefix is a matching."""
    N = 3 * L + 1 + residue
    survival = []
    for k in range(L + 1):
        matching = term = Fraction(1)
        for r in range(k):
            term *= -Fraction(k - r, (r + 1) * (N - r))
            matching += term
        both_wait = 1 - Fraction(bool(k), N)
        mixed = 1 - Fraction(k, N)
        survival.append((both_wait + 2 * mixed + matching) / 4)
    return sum(survival[:-1]) / (N * (1 - survival[-1]))


def three_slots(L, residue=0):
    """Equal mixture of 011 and 101. Only one group pair is toured together."""
    N = 3 * L + 1 + residue
    routes = ((0, 1, 1), (1, 0, 1))

    @cache
    def tour_factor(common, visits):
        term = total = Fraction(1)
        for r in range(min(common, visits)):
            term *= -Fraction((common - r) * (visits - r), (r + 1) * (L - r) ** 2)
            total += term
        return total

    @cache
    def average(same_home, left_partner, right_partner, complete, visits):
        unmatched = N - (1 if same_home else 2)
        left_size, right_size = L - left_partner, L - right_partner
        denominator = comb(unmatched, right_size)
        return sum(
            Fraction(comb(left_size, common) * comb(unmatched - left_size, right_size - common),
                     denominator)
            * tour_factor(common, L) ** complete * tour_factor(common, visits)
            for common in range(max(0, left_size + right_size - unmatched),
                                min(left_size, right_size) + 1)
        )

    def surviving_pair(left, right, steps):
        finished, k = divmod(steps, L)
        past = tuple(zip(left[:finished], right[:finished]))
        current = (left[finished], right[finished]) if finished < 3 else (0, 0)
        complete = past.count((1, 1))
        visits = k if current == (1, 1) else 0
        both_waited = (0, 0) in past or (k and current == (0, 0))
        same = 0 if both_waited else average(True, 0, 0, complete, visits) / N
        other = Fraction(0)
        for u, v in product(range(2), repeat=2):
            left_gate = 0 if u and (1, 0) in past else 1 - Fraction(k, L) * (u and current == (1, 0))
            right_gate = 0 if v and (0, 1) in past else 1 - Fraction(k, L) * (v and current == (0, 1))
            left_count = L if u else 2 * L + residue
            right_count = L if v else 2 * L + residue
            weight = Fraction(left_count * right_count, (N - 1) ** 2)
            other += weight * left_gate * right_gate * average(False, u, v, complete, visits)
        return same + Fraction(N - 1, N) * other

    survival = [
        sum(surviving_pair(a, b, h) for a, b in product(routes, repeat=2)) / 4
        for h in range(3 * L + 1)
    ]
    assert survival[0] == 1
    return sum(survival[:-1]) / (N * (1 - survival[-1]))


def audit(routes, exact_value, sizes, residue=0):
    original = coefficients.weighted_menu
    try:
        coefficients.weighted_menu = lambda _: [(route, 1) for route in routes]
        r0, r1 = coefficients.evaluate(len(routes[0]), residue)
    finally:
        coefficients.weighted_menu = original
    for L in sizes:
        value = exact_value(L, residue)
        # This is an exact test at the listed sizes, not a uniform remainder bound.
        scaled = (value - r0 - r1 / L) * L**2
        if residue == 0:
            assert 0 < scaled.l <= scaled.h < Fraction(1, 4)
        else:
            assert -2 < scaled.l <= scaled.h < 2
        print(f"L={L:3d} finite value={float(value):.12f} "
              f"scaled second-order residual={float(scaled.l):.12f}")


if __name__ == "__main__":
    for residue in range(3):
        audit(((0,), (1,)), one_slot, (4, 8, 16, 32, 64, 128, 256), residue)
        audit(((0, 1, 1), (1, 0, 1)), three_slots, (4, 8, 16, 32, 64), residue)
