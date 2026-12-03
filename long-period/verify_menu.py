"""Exact enclosure for the best renewal coefficient on the eleven published routes."""
from fractions import Fraction as Q
from math import factorial

ROUTES = ("000000000", "000000123", "000123000", "000123321", "120003002",
          "123000000", "123000123", "123123000", "123123132", "123213213", "123213312")
PUBLISHED = (148, 451, 424, 1416, 153, 380, 1373, 1399, 1441, 1385, 1430)
NEW = (14833344, 45102509, 42439763, 141622930, 15283319,
       38023948, 137259530, 139937720, 425496937)
LOW, HIGH = Q('0.82873847261276'), Q('0.82873847261277')
SCALE = 10**24


def coeff(first, second):
    # Integer polynomial numerators for area (denominator 54) and end (9).
    area, end = [0]*10, [0]*10
    used_first, used_second = set(), set()
    d = 0
    for a, b in zip(first, second):
        u, v = 3-len(used_first), 3-len(used_second)
        if a != '0' and b != '0':
            area[d] += 6*u*v
            d += 1
            area[d] -= 6*u*v
        elif a != '0' and a not in used_first:
            area[d] += (2*u-1)*v
            used_first.add(a)
        elif b != '0' and b not in used_second:
            area[d] += u*(2*v-1)
            used_second.add(b)
        else:
            area[d] += 2*u*v
    end[d] = (3-len(used_first))*(3-len(used_second))
    return tuple(area), tuple(end)


def det(matrix):
    # Exact fraction-free Bareiss elimination. The checked leading minors are positive.
    v = [list(row) for row in matrix]
    prev = 1
    for k in range(len(v)-1):
        diag = v[k][k]
        if not diag:
            raise ArithmeticError('zero pivot')
        for i in range(k+1, len(v)):
            for j in range(k+1, len(v)):
                v[i][j], rem = divmod(v[i][j]*diag-v[i][k]*v[k][j], prev)
                if rem:
                    raise ArithmeticError('nonexact division')
        prev = diag
    return v[-1][-1]


def positive_definite(a):
    assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(len(a)))
    for m in range(1,len(a)+1):
        assert det([row[:m] for row in a[:m]]) > 0


def taylor(m):
    return sum(Q((-1)**j,3**j*factorial(j)) for j in range(m+1))


def enclose(cs, den, powers):
    lower, upper = powers
    return tuple(sum(v*(lower[k] if (v >= 0) == want_lower else upper[k])
                     for k,v in enumerate(cs))/den for want_lower in [True,False])


def integer_minorant(bounds):
    # Round the lower endpoint of each coefficient down. If K-Q has all entries
    # bounded in absolute value by e, its spectral norm is at most dim*e.
    n = len(bounds)
    result = [[int(SCALE*lo//1) for lo,_ in row] for row in bounds]
    for i in range(n):
        for j in range(n):
            a = result[i][j]
            lo,hi = bounds[i][j]
            assert a <= SCALE*lo <= SCALE*hi <= a+2
        result[i][i] -= 2*n
    return result


def check():
    assert sum(NEW) == 10**9 and sum(PUBLISHED) == 10000
    # Since the Taylor terms of exp(-1/3) decrease, odd and even truncations enclose z.
    powers = ([taylor(39)**j for j in range(10)], [taylor(38)**j for j in range(10)])
    c = [[coeff(x,y) for y in ROUTES] for x in ROUTES]
    assert all(c[i][j] == c[j][i] for i in range(11) for j in range(11))
    assert c[8] == c[9] == c[10]
    n = 9
    aa = [[enclose(c[i][j][0],54,powers) for j in range(n)] for i in range(n)]
    bb = [[enclose(c[i][j][1],9,powers) for j in range(n)] for i in range(n)]
    for lam in [LOW,HIGH]:
        f = [[tuple(aa[i][j][k] + lam*bb[i][j][k] - lam for k in (0,1))
              for j in range(n)] for i in range(n)]
        minorant = integer_minorant(f)
        if lam == LOW:
            positive_definite(minorant)
        # Restrict F to the tangent subspace spanned by e_i-e_8.
        tangent = [[minorant[i][j]-minorant[i][-1]-minorant[-1][j]+minorant[-1][-1]
                    for j in range(n-1)] for i in range(n-1)]
        positive_definite(tangent)
    def ratio(weights):
        p = [Q(x,sum(weights)) for x in weights]
        def avg(M,k):
            return sum(p[i]*p[j]*M[i][j][k] for i in range(n) for j in range(n))
        ends=[avg(bb,k) for k in (0,1)]
        assert ends[1] < 1
        return avg(aa,0)/(1-ends[0]),avg(aa,1)/(1-ends[1])
    old = ratio(PUBLISHED[:8]+(sum(PUBLISHED[8:]),))
    upper = ratio(NEW)[1]
    assert LOW < upper < HIGH
    assert Q('0.82873849158325') < old[0] <= old[1] < Q('0.82873849158327')
    assert 0 < old[0]-HIGH <= old[1]-LOW < Q('0.000000018971')
    return LOW,HIGH


if __name__ == '__main__':
    low,high = check()
    print('PASS: exact route aggregation, both tangent tests, positive global lower certificate, feasible upper witness.')
    print('Optimum lies strictly between',format(float(low),'.14f'),'and',format(float(high),'.14f'))
