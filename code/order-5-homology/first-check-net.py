# Independent check of a saved net (canonical string from first-search.cpp) for order n, H = Z_m:
# builds points and lines explicitly and checks the net axioms; for 12 classes also the affine plane axioms
# and counts 3-subnets that are cyclic (isotopic to Z_n: checked as a Latin square via a group-table test).
import sys, itertools
n, m = int(sys.argv[1]), int(sys.argv[2]); d = (n - 1) // m; R = n + 1; S = R * d
for line in open(sys.argv[3]):
    cs = line.split()[-1]; c = [ord(ch) - ord('A') - 1 for ch in cs]
    rays = [r for r in range(R) if c[r]]; k = len(rays)
    cols = [c[R + x * S: R + (x + 1) * S] for x in range(k)]
    pts = [(-1, -1)] + [(rho, h) for rho in range(S) for h in range(m)]
    def lab(x, P):
        if P == (-1, -1): return 'z'
        v = cols[x][P[0]]; return 'z' if v < 0 else (v // m, (v % m + P[1]) % m)
    lines = {}
    for x in range(k):
        for P in pts: lines.setdefault((x, lab(x, P)), []).append(P)
    ok = all(len(L) == n for L in lines.values()) and len(lines) == k * n
    pair = set(); 
    for L in lines.values():
        for a, b in itertools.combinations(L, 2):
            key = (a, b) if a < b else (b, a)
            if key in pair: ok = False
            pair.add(key)
    plane = ok and k == R and len(pair) == len(pts) * (len(pts) - 1) // 2
    # cyclic 3-subnets: Latin square L[l1][l2] = l3 is isotopic to Z_n iff it is a group table up to isotopy;
    # test: normalise with a fixed row/column and check associativity of the loop (loop is a group <=> assoc), group of prime order n => cyclic.
    def cyclic(x, y, w):
        idx = {}; 
        L1 = sorted({lab(x, P) for P in pts}, key=str); L2 = sorted({lab(y, P) for P in pts}, key=str); L3 = sorted({lab(w, P) for P in pts}, key=str)
        T = {}
        for P in pts: T[(L1.index(lab(x, P)), L2.index(lab(y, P)))] = L3.index(lab(w, P))
        # loop: a*b = T[ f^-1(a), g^-1(b) ] with f(i)=T[i,0], g(j)=T[0,j]
        f = {T[(i, 0)]: i for i in range(n)}; g = {T[(0, j)]: j for j in range(n)}
        mul = lambda a, b: T[(f[a], g[b])]
        return all(mul(mul(a, b), cc) == mul(a, mul(b, cc)) for a in range(n) for b in range(n) for cc in range(n))
    cyc = sum(cyclic(*t) for t in itertools.combinations(range(k), 3)) if (k <= 12) else -1
    print(f"k={k} axioms={'ok' if ok else 'FAIL'} plane={plane} cyclic3={cyc}/{len(list(itertools.combinations(range(k),3)))}")
