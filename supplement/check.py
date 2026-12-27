"""Verify sharp bounds in the nonnegative monomial coefficient cone.

Uses exact triangular inversion, independent of the certificate search.
"""
import json
from math import comb
from pathlib import Path


def beta(samples):
    # h(j) = sum_{k=0}^j choose(d-k,j-k)*beta_k^d.
    d = len(samples) - 1
    out = []
    for j, h in enumerate(samples):
        out.append(h - sum(comb(d-k,j-k)*b for k,b in enumerate(out)))
    return out


def check(n, row):
    d = [0, 4, 8, 10, 14, 17, 19][n] if n <= 6 else 3*n+2
    a, y = row["coefficients"], row["dual"]
    assert row["n"] == n and row["depth"] == d
    assert len(a) == n+1 and len(y) == d+1
    assert all(type(v) is int and v >= 0 for v in a+y)
    assert a[0] > 0 and a[-1] > 0
    values = [sum(c*j**r for r,c in enumerate(a)) for j in range(d+1)]
    assert min(beta(values)) >= 0
    u = []
    for r in range(n+1):
        column = beta([j**r for j in range(d+2)])
        u.append(sum(c*z for c,z in zip(y,column[1:])))
    assert u[0] < 0 and max(u[1:]) <= 0
    print(f"n={n}  sharp bound {d}  upper and lower certificates passed")
    if n in (3,4):
        print("Polynomials, weights and moments", a, y, u)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    rows = json.loads(Path(__file__).with_name("positive.json").read_text(encoding="utf-8"))
    assert len(rows) == 20
    for n, row in enumerate(rows, 1):
        check(n,row)
