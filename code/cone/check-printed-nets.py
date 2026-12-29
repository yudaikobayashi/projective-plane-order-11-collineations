# Direct check of the three nets of order 11 printed in the README (section 6).
# Plain Python 3, no packages. Each net is given by 12 generators g in F_11^k; its points are the
# multiples t*g (t in F_11). The script checks the net axioms, prints the 11-ranks of all subnets,
# the number of common transversals and of the ways to add a further parallel class, and the monomial relations sum_i c_i x_i^j = 0.
from itertools import combinations
p = 11
NETS = {
 # 4-net: no relation, no cyclic 3-subnet, 122 common transversals
 "A": [(0,1,9,10),(1,0,4,7),(1,1,1,1),(1,2,0,3),(1,3,2,4),(1,4,9,5),(1,5,6,8),(1,6,3,10),(1,7,5,0),(1,8,10,2),(1,9,7,6),(1,10,8,9)],
 # 5-net: no relation on 4 or fewer classes, two relations on all 5 classes (t = 5)
 "C": [(0,1,2,8,5),(1,0,10,2,9),(1,1,1,1,1),(1,2,8,7,6),(1,3,7,9,5),(1,4,3,6,8),(1,5,4,10,2),(1,6,0,8,4),(1,7,5,4,0),(1,8,9,0,3),(1,9,2,3,10),(1,10,6,5,7)],
 # 6-net: no relation on 5 or fewer classes, two relations on all 6 classes (t = 6)
 "B": [(0,1,4,8,1,1),(1,0,3,9,3,2),(1,1,1,1,10,6),(1,2,0,3,5,4),(1,3,4,0,6,5),(1,4,7,2,2,7),(1,5,8,10,9,3),(1,6,10,5,7,9),(1,7,5,6,8,1),(1,8,2,7,0,10),(1,9,6,4,1,0),(1,10,9,8,4,8)],
}
def pts(G): return sorted({tuple(t*x % p for x in g) for g in G for t in range(p)})
def isnet(P): return len(P) == p*p and all(len({(q[i], q[j]) for q in P}) == p*p for i, j in combinations(range(len(P[0])), 2))
def rank_mod_p(M):
    M = [r[:] for r in M]; r = 0
    for c in range(len(M[0]) if M else 0):
        s = next((i for i in range(r, len(M)) if M[i][c]), None)
        if s is None: continue
        M[r], M[s] = M[s], M[r]; iv = pow(M[r][c], -1, p); M[r] = [x*iv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(x - f*y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r, M
def rank(P, K): return rank_mod_p([[int(q[k] == a) for k in K for a in range(p)] for q in P])[0]
def kernel(M):  # basis of {c : M c = 0}
    r, R = rank_mod_p(M); w = len(M[0]); piv = []
    for row in R[:r]: piv.append(next(i for i, x in enumerate(row) if x))
    basis = []
    for f in range(w):
        if f in piv: continue
        c = [0]*w; c[f] = 1
        for row, pc in zip(R[:r], piv): c[pc] = (-row[f]) % p
        basis.append(c)
    return basis
def parallel_classes(P, T):  # number of ways to choose 11 pairwise disjoint common transversals (a new class)
    T = [frozenset(X) for X in T]; cnt = [0]
    def rec(left, avail):
        if not left: cnt[0] += 1; return
        q = min(left); 
        for i in avail:
            if q in T[i]: rec(left - T[i], [j for j in avail if j > i and not (T[j] & T[i])])
    rec(frozenset(P), list(range(len(T)))); return cnt[0]
def transversals(P):
    k = len(P[0]); by = [[q for q in P if q[0] == a] for a in range(p)]; out = []
    def rec(a, used, cur):
        if a == p: out.append(cur); return
        for q in by[a]:
            if all(q[i] not in used[i] for i in range(1, k)):
                rec(a+1, [used[i] | {q[i]} for i in range(k)], cur + [q])
    rec(0, [frozenset()]*k, []); return out
for name in ("A", "C", "B"):
    G = NETS[name]; P = pts(G); k = len(G[0]); T = transversals(P)
    print(name, "k =", k, "net:", isnet(P))
    for t in range(3, k+1):
        print("   11-ranks of the %d-subnets:" % t, sorted({rank(P, K) for K in combinations(range(k), t)}), " (no relation: %d)" % (p*t - (t-1)))
    print("   common transversals:", len(T), " through O:", sum((0,)*k in X for X in T), " ways to add a parallel class:", parallel_classes(P, T))
    for j in range(1, p-1):
        for c in kernel([[pow(x, j, p) if x else 0 for x in g] for g in G]):
            ok = all(sum(ci*pow(x, j, p) for ci, x in zip(c, q)) % p == 0 for q in P)
            print("   relation  sum_i c_i x_i^%d = 0  with c =" % j, c, " holds at all points:", ok)
