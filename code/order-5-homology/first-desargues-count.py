# Independent check: normal forms of the Desarguesian plane AG(2,p) with H = <g^d> (order m) as (O,l_inf)-homologies.
# Counts distinct normal-form 2-nets (classes 0,1) arising from it and the number of distinct full normal forms over each.
import sys, itertools
from collections import defaultdict
p, m = int(sys.argv[1]), int(sys.argv[2]); d = (p - 1) // m; R = p + 1; S = R * d
g = next(x for x in range(2, p) if all(pow(x, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, q))))
lg = {pow(g, k, p): k for k in range(p - 1)}
dirs = [(1, s) for s in range(p)] + [(0, 1)]
def f(x, P):  # functional with kernel dirs[x]
    if x < p: return (P[1] - x * P[0]) % p
    return P[0] % p
cols = []
for x in range(R):
    v = []
    for r in range(R):
        for e in range(d):
            if r == x: v.append(-1); continue
            s = (e + lg[f(x, dirs[r])]) % (p - 1); v.append((s % d) * m + (s // d))
    cols.append((x, v))
def B(c): return c // m
def A(c): return c % m
def apply(K, i, j, u, si, sj, gam, tj):
    zi, zj = K[i][0], K[j][0]
    newsub = [0] * S; cr = [0] * S; rr = {}
    for rho in range(S):
        r = rho // d; c = K[i][1][rho] if r != zi else K[j][1][rho]; ep = si[B(c)] if r != zi else sj[B(c)]
        newsub[rho] = ep; rr[(r, ep)] = rho; cr[rho] = (u * A(c) + (gam[ep] if r != zi else tj[ep])) % m
    inv = {0: zi, 1: zj}
    for r in range(R):
        if r in (zi, zj): continue
        rho0 = rr[(r, 0)]; c = K[j][1][rho0]; bp = sj[B(c)]; a = (u * A(c) - cr[rho0] + tj[bp]) % m; inv[2 + bp * m + a] = r
    rayof = {inv[q]: q for q in range(R)}
    out = []
    for x, (z, v) in enumerate(K):
        if x == i: sig, tt = list(si), list(gam)
        elif x == j: sig, tt = list(sj), list(tj)
        else:
            sig = [0] * d; tt = [0] * d
            for e in range(d):
                rho = rr[(zi, e)]; c = v[rho]; sig[B(c)] = e; tt[e] = (cr[rho] - u * A(c)) % m
        w = []
        for q in range(R):
            for e in range(d):
                rho = rr[(inv[q], e)]; c = v[rho]
                w.append(-1 if c < 0 else sig[B(c)] * m + (u * A(c) - cr[rho] + tt[sig[B(c)]]) % m)
        out.append((rayof[z], tuple(w)))
    return tuple(sorted(out))
units = [u for u in range(1, m) if __import__('math').gcd(u, m) == 1]
P = list(itertools.permutations(range(d))); shifts = list(itertools.product(range(m), repeat=d))
over = defaultdict(set)
for i in range(R):
    for j in range(R):
        if i == j: continue
        for u in units:
            for si in P:
                for sj in P:
                    for gam in shifts:
                        for tj in shifts:
                            N = apply(cols, i, j, u, si, sj, gam, tj)
                            over[(N[0], N[1])].add(N)
print(f"p={p} m={m}: normal-form 2-nets from AG(2,{p}): {len(over)}; completions per 2-net:", sorted({len(v) for v in over.values()}))
# write the 2-nets (col 1 values) so the search can be compared
with open(f"first-desargues-normal-forms-{p}-{m}.txt", "w") as fo:
    for k, v in over.items(): fo.write(" ".join(map(str, k[1][1])) + f" | {len(v)}\n")
