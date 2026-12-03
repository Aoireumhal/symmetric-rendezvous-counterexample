#!/usr/bin/env python3
"""Exact checks for the finite optimized Anderson--Weber baseline and gaps."""

from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import factorial, isqrt
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
C_LIMIT_LOWER = Q("0.828884973795410")
ETA_LOWER = Q("0.243311922754386")
BOARD_MINIMUM = 1000


def sqrt_bounds(x, places=32):
    assert x > 0
    scale = 10**places
    lower = isqrt(x.numerator * scale**2 // x.denominator)
    lo, hi = Q(lower, scale), Q(lower+1, scale)
    assert lo**2 <= x < hi**2
    return lo, hi


def derangement(n):
    return sum(Q((-1)**j, factorial(j)) for j in range(n+1))


def baseline(n):
    u, d = Q(1,n), derangement(n)
    e = Q((-1)**n,factorial(n))
    radicand = (1-d)*(3-d)-6*d*u+u*u+4*u*e
    lo, hi = sqrt_bounds(radicand)
    y_lo = (d+u+lo-1)/2
    assert y_lo > 0 and d <= 1-u and (n == 2 or d < 1-u)
    return u+(1-u)*(d+u+lo)/2, u+(1-u)*(d+u+hi)/2


def exact_baseline_checks():
    dl, du = derangement(25), derangement(24)
    assert Q(9,25) < dl < du < Q(37,100)
    assert Q(9,25)<derangement(7)<derangement(6)<Q(37,100)
    d_low,d_high,u_max = Q(9,25),Q(37,100),Q(1,6)
    assert (1-d_high)*(3-d_high)-6*d_high*u_max-4*u_max/factorial(6)>1
    assert (1-d_low)*(3-d_low)<Q(13,10)**2
    assert (1-d_high)*(3-d_high)-9*d_high**2>0
    assert (1-d_low)*(3-d_low)-9*d_low**2<Q(3,5)
    assert 1-(d_high+u_max+Q(13,10))/2>Q(1,16)
    assert Q(3,10)/Q(5,6)**2+3/Q(5,6)**3<6
    sl, _ = sqrt_bounds((1-du)*(3-du))
    _, su = sqrt_bounds((1-dl)*(3-dl))
    cl, cu = (dl+sl)/2, (du+su)/2
    kl, ku = (1-3*du/sl)/2, (1-3*dl/su)/2
    el, eu = 1-cu+kl, 1-cl+ku
    pl, pu = (cl-Q(1,2))/(cl+Q(1,2)), (cu-Q(1,2))/(cu+Q(1,2))
    p1l = (kl+cl-Q(1,2))/(cu+Q(1,2))**2
    p1u = (ku+cu-Q(1,2))/(cl+Q(1,2))**2
    assert C_LIMIT_LOWER < cl and cu<Q("0.828884973795412")
    assert ETA_LOWER < el and eu<Q("0.243311922754388")
    assert Q("0.24748942") < pl < pu < Q("0.24748943")
    assert Q("0.22712150") < p1l < p1u < Q("0.22712151")
    mlo, mhi = (1-du)*(3-du), (1-dl)*(3-dl)
    xil = (mlo-9*du**2)/(4*su**3)-ku
    xiu = (mhi-9*dl**2)/(4*sl**3)-kl
    assert Q("-0.020266517") < xil < xiu < Q("-0.020266515")
    glob = 3*(Q(8,9)-cl)
    assert glob < Q("0.180012")
    assert ETA_LOWER-Q(1,16)>glob
    assert 3*Q(6**2,factorial(7)) < Q(1,2)
    assert Q(1,16*6*7) > Q(3,factorial(7))+Q(3,factorial(8))
    assert Q(1,40*12**3) > Q(4,factorial(11))

    for n in range(2,16):
        lo, hi = baseline(n)
        if n == 3:
            assert lo <= Q(8,9) < hi
        else:
            assert n*(lo-cu) > glob
        if 4 <= n < 6:
            assert lo > baseline(n+1)[1]
        if 4 <= n < 10:
            assert lo-2*baseline(n+1)[1]+baseline(n+2)[0] > 0
    assert baseline(3)[1]<baseline(4)[0]
    assert ETA_LOWER-Q(1,BOARD_MINIMUM)>Q(6,25)
    print(f"c = {float(cl):.15f}, eta = {float(el):.15f}")
    print(f"p_infinity = {float(pl):.15f}, first correction = {float(p1l):.15f}")
    print(f"Second coefficient of C_N = {float(xil):.15f}")
    print("All N >= 2: C_N > c; best global coefficient of 1/N attained at N=3")
    print("N >= 4: C_N is strictly decreasing and strictly discretely convex")


def load_previous_bounds():
    source = HERE/"pair_bounds.py"
    spec = spec_from_file_location("previous_finite_bounds", source)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def compare_routes():
    previous = load_previous_bounds()
    for slots in (12,15,18):
        distribution = previous.load_distribution(slots)
        ac,bc = previous.mixture_coefficients(distribution,slots)
        zl,zu = previous.exponential_bounds()
        denominator = previous.WEIGHT_DENOMINATOR**2
        _,a = previous.polynomial_bounds(ac,54*denominator,zl,zu)
        _,b = previous.polynomial_bounds(bc,9*denominator,zl,zu)
        area_error = end_error = Q(0)
        for left,lw in distribution:
            for right,rw in distribution:
                ea,eb = previous.route_errors(left,right)
                area_error += lw*rw*ea
                end_error += lw*rw*eb
        ea,eb = 1+area_error/denominator, end_error/denominator
        assert 0<1-b and ea>=1 and eb>0
        for gap in map(Q,("0","0.0001","0.00015","0.0002")):
            c = C_LIMIT_LOWER-gap
            b0 = 1-b
            if a >= b0*c:
                continue
            # Physical upper bound minus target is certified by the opposite
            # sign of this cubic in u=1/N, provided the denominator is positive.
            f0 = b0*c-a
            f1 = b0*ETA_LOWER-eb*c-ea
            f2 = -b0-eb*ETA_LOWER
            assert f1<0 and 2*f2+3*eb/BOARD_MINIMUM<0

            def certifies(n):
                u = Q(1,n)
                return b0-eb*u>0 and f0+u*(f1+u*(f2+u*eb))>0

            lo,hi = BOARD_MINIMUM-1,BOARD_MINIMUM
            while not certifies(hi):
                lo,hi=hi,2*hi
            while hi-lo>1:
                mid=(lo+hi)//2
                if certifies(mid):
                    hi=mid
                else:
                    lo=mid
            assert certifies(hi) and (lo<BOARD_MINIMUM or not certifies(lo))
            print(f"{slots:2} slots, normalized gap {gap}, N >= {hi:,}")


if __name__=="__main__":
    exact_baseline_checks()
    compare_routes()
