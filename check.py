"""Verify all finite claims with standard-library integer and rational arithmetic.

Run using Python 3.9 or later. This checker never imports the search code.
"""
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("The checker requires assertions. Do not pass -O.")


def beta(samples):
    d = len(samples)-1
    return [sum((-1)**(i-j)*comb(d-j,i-j)*samples[j] for j in range(i+1))
            for i in range(d+1)]


def verify(n, row):
    d = 4*n - sum(n >= a for a in (6, 16, 26, 36, 47))
    assert row["n"] == n and row["depth"] == d
    c, y = row["newton"], row["dual"]
    assert len(c) == n+1 and len(y) == d+2
    assert all(type(z) is int for z in c+y)
    assert min(c) > 0 and min(y) >= 0
    samples = [sum(c[k]*comb(j,k) for k in range(n+1)) for j in range(d+1)]
    assert min(beta(samples)) >= 0
    scalar = []
    for k in range(n+1):
        b = beta([comb(j,k) for j in range(d+2)])
        scalar.append(sum(t*z for t,z in zip(y,b)))
    assert scalar[0] < 0 and scalar[1:] == [0]*n
    print(f"C_{n} = {d}. Both certificates passed.")


def analytic_constant():
    b, r = F(53,200), F(71,200)

    def x(w):
        return (b-1)/2+(1+b)*(w+1/w)/4

    def bracket(y, k):
        lo, hi = F(k,10**10), F(k+1,10**10)
        assert 0 < lo < hi < 1 and x(lo) > y > x(hi)
        return lo, hi

    def D(w, z):
        return (w-z)/(1-w*z)

    a, A = bracket(1,2451611615)
    u, U = bracket((r+1/r)/2,1663742650)
    v, V = bracket((2*r+1/(2*r))/2,2337754540)
    assert U < v and V < a
    assert a/D(A,u) > F(2984778,10**6)
    assert D(a,V) > F(12077,10**6)
    assert 2984778**4039 * 12077**1000 > 10**(6*5039)
    print("Analytic constant checked by rational comparisons.")


if __name__ == "__main__":
    analytic_constant()
    rows = json.loads(Path(__file__).with_name("certificates.json").read_text(encoding="utf-8"))
    assert len(rows) == 50
    for n, row in enumerate(rows, 1):
        verify(n, row)
    print("All certificates passed.")
