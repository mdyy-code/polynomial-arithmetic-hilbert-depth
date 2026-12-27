"""Optional fraction-free elimination for the nonnegative coefficient problem.

No solver is required to verify certificates. Run check.py independently.
"""
from math import comb, gcd
from pathlib import Path
import json
import random


def matrix(n, d):
    return [[sum((-1)**(k-j)*comb(d-j, k-j)*j**i for j in range(k+1))
             for i in range(n+1)] for k in range(1, d+1)]


def primitive(v):
    g = gcd(*v)
    return [a//g for a in v]


def pivot(n, d, order, original):
    # a_0 = 1. Labels 1,...,n stand for a_1,...,a_n.
    # Labels n+1,...,n+d stand for beta_1,...,beta_d.
    basic = list(range(n+1, n+d+1))
    free = list(range(1, n+1))
    rows = [row[:] for row in original]
    den = 1
    visited = set()
    for _ in range(350):
        signature = tuple(sorted(free))
        if signature in visited:
            return None
        visited.add(signature)
        broken = [i for i, row in enumerate(rows) if row[0] < 0]
        if not broken:
            v = [den] + [0]*(n+d)
            for label, row in zip(basic, rows):
                v[label] = row[0]
            return True, primitive(v[:n+1])
        i = min(broken, key=lambda i: basic[i])
        possible = [j for j, v in enumerate(rows[i][1:]) if v > 0]
        if not possible:
            v = [0]*(n+d+1)
            v[basic[i]] = den
            for label, value in zip(free, rows[i][1:]):
                v[label] = -value
            return False, primitive(v[n+1:])
        j = max(possible, key=lambda j: order[free[j]])
        basic[i], free[j] = free[j], basic[i]
        j += 1
        row = rows[i]
        p = row[j]
        for k, line in enumerate(rows):
            if k != i:
                a = line[j]
                rows[k] = [(p*x-a*y)//den for x,y in zip(line,row)]
                rows[k][j] = a
        rows[i] = [-x for x in row]
        rows[i][j] = den
        den = p
    return None


def solve(n, d):
    initial = matrix(n, d)
    m = n+d+10
    for trial in range(-1, 201):
        order = range(m) if trial == -1 else random.Random(trial).sample(range(m), m)
        result = pivot(n, d, order, initial)
        if result is not None:
            return result
    raise RuntimeError((n, d))


if __name__ == "__main__":
    rows = []
    for n in range(1, 21):
        d = [0, 4, 8, 10, 14, 17, 19][n] if n <= 6 else 3*n+2
        ok, a = solve(n, d)
        fail, y = solve(n, d+1)
        if not ok or fail or a[-1] <= 0:
            raise RuntimeError((n, d))
        rows.append(dict(n=n, depth=d, coefficients=a, dual=y))
        print(n, d, flush=True)
    path = Path(__file__).with_name("positive.json")
    text = json.dumps(rows, indent=2) + "\n"
    if path.exists() and json.loads(path.read_text(encoding="utf-8")) != rows:
        raise RuntimeError("Different certificates obtained. Run the independent checker.")
    if not path.exists():
        path.write_bytes(text.encode("utf-8"))
    print("All certificates reproduced.")
