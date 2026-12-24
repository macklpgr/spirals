"""Exact tests for spiral sets, straight from the geometry (integer arithmetic only).

  python3 rays.py            all tests

1. Random rays: n directions with distinct radii. s = longest chain, by brute force over subsets.
   Checks n <= s(s+1)/2 and that some s rays meet every longest chain.
2. Lacunary points p_i = R^i u_i with integer u_i and huge R: the largest convex subset, from
   orientations of the actual points, is one more than the longest chain of all but the innermost
   ray, and n <= 1 + C(k-1, 2) if there is no convex k-gon.
3. The block construction reaches the bound for k = 3..7.
4. The weighted inequality for all pair colourings on up to 5 points, and random ones on 6 to 9."""
import random
from fractions import Fraction as F
from itertools import combinations
from math import comb

def det(a, b): return a[0]*b[1] - a[1]*b[0]
def sgn(x): return (x > 0) - (x < 0)

def chains(U):
    """All chains of rays, U in order of increasing radius: each ray has all later ones on one side."""
    n, out = len(U), []
    def grow(c, last):                       # built from the outermost ray inwards
        if c: out.append(tuple(c))
        for i in range(last):
            if len({sgn(det(U[i], U[j])) for j in c}) <= 1: grow([i] + c, i)
    grow([], n)
    return out

def unimodal(U, c):
    """Definition by angle: inside an open half-plane, radii rise and then fall."""
    if len(c) == 1: return True
    first = [i for i in c if all(det(U[i], U[j]) > 0 for j in c if j != i)]
    if len(first) != 1: return False
    f = first[0]
    order = [f] + sorted((i for i in c if i != f), key=lambda i: F(-(U[f][0]*U[i][0] + U[f][1]*U[i][1]), det(U[f], U[i])))
    if any(det(U[a], U[b]) <= 0 for a, b in combinations(order, 2)): return False
    m = order.index(max(order))
    return order[:m+1] == sorted(order[:m+1]) and order[m:] == sorted(order[m:], reverse=True)

def dirs(n, rng, M=60):
    U = []
    while len(U) < n:
        u = (rng.randint(-M, M), rng.randint(-M, M))
        if u != (0, 0) and all(det(u, v) for v in U): U.append(u)
    return U

def orient(p, q, r): return sgn((q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0]))

def convex(P):
    """Convex position by testing that no point lies in a triangle of three others."""
    for q in combinations(P, 4):
        for i in range(4):
            a, b, c = q[:i] + q[i+1:]
            if orient(a, b, q[i]) == orient(b, c, q[i]) == orient(c, a, q[i]): return False
    return True

def largest(P):
    best = min(len(P), 3)
    while best < len(P) and any(convex(c) for c in combinations(P, best+1)): best += 1
    return best

def blocks(s):
    """Radius ranks by angle: decreasing blocks of sizes s, s-1, ..., 1, each above the earlier ones."""
    out, top = [], 0
    for b in range(s, 0, -1): out += list(range(top+b, top, -1)); top += b
    return out

def top(P, n):
    ok = [x for x in range(1, 1 << n) if all(len({P[i, j] for j in range(i+1, n) if x >> j & 1}) <= 1 for i in range(n) if x >> i & 1)]
    return [max(bin(x).count('1') for x in ok if x >> i & 1) for i in range(n)], max(bin(x).count('1') for x in ok)

if __name__ == '__main__':
    rng, sharp = random.Random(24), 0
    for t in range(4000):
        n = rng.randint(1, 11); U = dirs(n, rng); C = chains(U)
        if n <= 7:
            S = set(C)
            for m in range(1, n+1):
                for c in combinations(range(n), m): assert (c in S) == unimodal(U, c), (U, c)
        s = max(map(len, C)); L = [set(c) for c in C if len(c) == s]
        assert n <= s*(s+1)//2, U
        sharp += n == s*(s+1)//2
        assert any(all(l & set(h) for l in L) for h in combinations(range(n), min(s, n))), U
    print('rays: 4000 random sets of 1 to 11 rays, no failure;', sharp, 'meet the bound')
    for t in range(400):
        n = rng.randint(3, 9); U = dirs(n, rng, 30); R = 10**9
        P = [(R**i*u[0], R**i*u[1]) for i, u in enumerate(U)]
        g = largest(P); s = max(map(len, chains(U[1:])))
        assert g == s + 1 and n <= 1 + comb(g, 2), U
    print('points: 400 random spiral sets of 3 to 9 points, no failure')
    for k in range(3, 8):
        s = k - 2; r = blocks(s); n = len(r)
        U = [None]*n
        for a, x in enumerate(r): U[x-1] = (n - 2*a, 1)          # angles increase with a, half-plane y > 0
        U = [(3*n + 1, 2)] + U
        assert n + 1 == 1 + comb(k-1, 2) and all(det(a, b) for a, b in combinations(U, 2))
        assert max(map(len, chains(U[1:]))) == s
        if k <= 5:
            R = 10**6; assert largest([(R**i*u[0], R**i*u[1]) for i, u in enumerate(U)]) == k - 1
    print('sharpness: block construction checked for k = 3 to 7')
    count = 0
    def weigh(P, n):
        c, b = top(P, n); assert sum(F(1, 2**x) for x in c) + F(1, 2**b) <= 1, P
    for n in range(1, 6):
        E = list(combinations(range(n), 2))
        for m in range(1 << len(E)): weigh({e: m >> i & 1 for i, e in enumerate(E)}, n); count += 1
    for t in range(3000):
        n = rng.randint(6, 9); p = rng.random(); weigh({e: rng.random() < p for e in combinations(range(n), 2)}, n)
    print('weights:', count, 'colourings on up to 5 points and 3000 random ones on 6 to 9, no failure')
