"""Optional exact elimination used to find the certificate data.

Only the integer identities in check.py are required to verify the results.
There is no dependence on a floating-point linear programming solver.
"""

from math import comb, gcd
from pathlib import Path
import json


def initial_matrix(n, d):
    # Triangular elimination in the basis beta_0,...,beta_n.
    m = n + 1
    w = [1]
    for r in range(1, d+1):
        term = (d-2*m+3*r-2)*w[-1]
        if r > 1:
            term -= 2*(d-m+r-1)*w[-2]
        assert term % r == 0
        w.append(term//r)
    result = [[int(i == j) for j in range(m)] for i in range(m)]
    for i in range(m, d+1):
        result.append([-sum(w[i-r]*result[r][j] for r in range(i))
                       for j in range(m)])
    return result


def primitive(v):
    g = gcd(*v)
    return [x//g for x in v]


def pivot(n, d, seed):
    # Index choices in an exact dictionary with common denominator den.
    rows = initial_matrix(n,d)[n+1:]
    den = 1
    basic = list(range(n+1,d+1))
    free = list(range(1,n+1))
    for it in range(10000):
        if it < n:
            opt = [(i,j) for i, label in enumerate(basic) if label in seed
                    for j, other in enumerate(free) if other not in seed and rows[i][j+1] != 0]
        else:
            opt = []
        broken = [i for i,row in enumerate(rows) if row[0] < 0]
        if not broken:
            v = [den]+[0]*d
            for label,row in zip(basic,rows):
                v[label] = row[0]
            h = [sum(v[i]*comb(d-i,j-i) for i in range(j+1)) for j in range(n+1)]
            newton = [sum(h[i]*comb(j,i)*(-1)**(j-i) for i in range(j+1))
                      for j in range(n+1)]
            return True, primitive(newton)
        i = min(broken, key=lambda i: basic[i])
        possible = [j for j,v in enumerate(rows[i][1:]) if v > 0]
        if not possible:
            v = [0]*(d+1)
            v[basic[i]] = den
            for label,x in zip(free,rows[i][1:]):
                v[label] = -x
            return False, primitive(v)
        j = max(possible, key=lambda j: free[j])
        if opt:
            i,j=opt[0]
        basic[i],free[j] = free[j],basic[i]
        j += 1
        # Fraction-free pivot. Each new numerator is a signed minor.
        pivot_row = rows[i]
        p = pivot_row[j]
        for k, line in enumerate(rows):
            if i == k:
                continue
            a = line[j]
            rows[k] = [(p*x-a*y)//den for x,y in zip(line,pivot_row)]
            rows[k][j] = a
        rows[i] = [-x for x in pivot_row]
        rows[i][j] = den
        den = p
        if p < 0:
            den=-den
            rows=[[-v for v in row] for row in rows]
    raise RuntimeError("Elimination did not finish")


if __name__ == "__main__":
    data = []
    d = 0
    for n in range(1,51):
        # Reuse the support of a previous certificate to choose an initial basis.
        seed = {i for i,x in enumerate(data[-1]['dual']) if x} if n>=34 else set()
        d += 4
        ok, lower = pivot(n,d,seed)
        while not ok:
            d -= 1
            ok, lower = pivot(n,d,seed)
        while True:
            possible, upper = pivot(n,d+1,seed)
            if not possible:
                break
            d, lower = d+1, upper
        assert min(lower)>0
        data.append(dict(n=n, depth=d, newton=lower, dual=upper))
        print(n, d, flush=True)
    path = Path(__file__).with_name("certificates.json")
    text = json.dumps(data,indent=2)+"\n"
    if path.exists():
        assert path.read_text(encoding="utf-8") == text
        print("Certificate file reproduced.")
    else:
        path.write_text(text,encoding="utf-8")
