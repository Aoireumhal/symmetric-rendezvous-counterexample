"""Second-order exact certificates for a one-slot wait/tour mixture."""
from fractions import Fraction as F
from math import comb, factorial
from coefficients import I

def signed_moment(poly, order):
    # Newton interpolation: polynomial is a sum of falling factorials.
    values=[poly(j) for j in range(order+1)]
    total=F(0)
    for k in range(order+1):
        total += values[0] * F(-1,3)**k / factorial(k)
        values=[b-a for a,b in zip(values,values[1:])]
    return total

def multiply(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(3)]

def plus(*series):
    return [sum(v) for v in zip(*series)]

def scaled(a,factor):
    return [factor*v for v in a]

def certify(padding):
    h=padding+1
    def linear(j):
        return -F(j*(j-1)+j*h,3)
    def quadratic(j):
        s1=F(j*(j-1),2)
        s2=F(j*(j-1)*(2*j-1),6)
        return (-8*s2-2*h*s1+j*h*h)/18+linear(j)**2/2
    series=(lambda j:F(1),linear,quadratic)
    exp_sum=lambda n:sum(F((-1)**j,3**j*factorial(j)) for j in range(n+1))
    ex=I(exp_sum(41),exp_sum(40))
    U=[ex*signed_moment(poly,2*i) for i,poly in enumerate(series)]
    J=[ex*signed_moment(lambda j:j*poly(j),2*i+1) for i,poly in enumerate(series)]
    lu=[F(1,3),-F(h,9),F(h*h,27)]
    u=[0,lu[0],lu[1]]
    one=[1,0,0]
    aminusb=plus(one,scaled(U,-1))
    area=plus(scaled(lu,3),scaled(multiply(lu,lu),-1),multiply(u,u),
              multiply(plus(one,u),aminusb),multiply(u,J))
    denom=plus(one,u,scaled(lu,2),scaled(U,-1))
    result=[]
    for j in range(3):
        result.append((area[j]-sum(result[i]*denom[j-i] for i in range(j)))/denom[0])
    return result

if __name__=='__main__':
    values=[]
    for pad in range(4):
        c=certify(pad)
        values.append(c[-1])
        scaled_lo=(10**12*c[-1].l).__floor__()
        scaled_hi=(10**12*c[-1].h).__ceil__()
        print(f"padding {pad}: second coefficient in ({scaled_lo}/10^12, {scaled_hi}/10^12)")
    third=values[3]-3*values[2]+3*values[1]-values[0]
    assert third.l<=0<=third.h
