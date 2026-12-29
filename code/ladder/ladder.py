# Independent re-derivation of the observation of section 5.4 of the README (written without reading the first program).
# Setting: affine plane of order q, H = index-2 subgroup of (O, l_inf)-homologies, |H| = m = (q-1)/2.
# Points != O: (rho, h), rho = 2r+e half-line (r = line through O, e in {0,1}), h in Z_m.
# Lines of class x not through O: (x, b, c), b in {0,1}, c in Z_m.
# (rho,h) lies on (x, b_x(rho), h + a_x(rho)).
# Necessary linear conditions (sum of a permutation of Z_m = m(m-1)/2):
#  primal: x<y, (b,b'): sum over rho in cell of (a_y - a_x) = m(m-1)/2
#  dual:  rho, rho' on different lines r,r': sum over x notin{r,r'} with b_x(rho)=b_x(rho') of (a_x(rho') - a_x(rho)) = m(m-1)/2
# Target: D_x(r) = a_x(2r+1) - a_x(2r) lies in T + Gauge_D, T_x(r) = b_x(2r)  (=> collineation tau of order 2m, tau^2 generates H).
import sys, itertools
import numpy as np

# ---------- linear algebra mod prime ----------
def rref(M, P):
    M = M.copy() % P
    rows, cols = M.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r + nz[0]
        if k != r: M[[r, k]] = M[[k, r]]
        inv = pow(int(M[r, c]), P - 2, P)
        M[r] = (M[r] * inv) % P
        col = M[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - np.outer(col[nzr], M[r])) % P
        piv.append(c); r += 1
    return M[:r], piv

def rank(M, P):
    if M.size == 0: return 0
    return len(rref(M, P)[1])

def solve_affine(A, c, P):
    """return (particular solution or None, nullspace basis as columns)"""
    V = A.shape[1]
    Aug = np.concatenate([A % P, (c % P).reshape(-1, 1)], axis=1)
    R, piv = rref(Aug, P)
    if V in piv: return None, None
    free = [j for j in range(V) if j not in piv]
    N = np.zeros((V, len(free)), dtype=np.int64)
    for t, f in enumerate(free):
        N[f, t] = 1
        for i, pc in enumerate(piv):
            N[pc, t] = (-R[i, f]) % P
    x0 = np.zeros(V, dtype=np.int64)
    for i, pc in enumerate(piv):
        x0[pc] = R[i, V] % P
    return x0, N

# ---------- finite fields ----------
def field(q):
    if q in (5, 7, 11, 13, 23, 3, 17, 19):
        els = list(range(q))
        add = lambda a, b: (a + b) % q
        mul = lambda a, b: (a * b) % q
        neg = lambda a: (-a) % q
        return els, add, mul, neg
    if q == 9:  # F_3[i], i^2 = -1, element a+bi -> 3b+a
        els = list(range(9))
        def add(u, v): return ((u % 3 + v % 3) % 3) + 3 * ((u // 3 + v // 3) % 3)
        def mul(u, v):
            a, b, c, d = u % 3, u // 3, v % 3, v // 3
            return ((a * c - b * d) % 3) + 3 * ((a * d + b * c) % 3)
        def neg(u): return ((-(u % 3)) % 3) + 3 * ((-(u // 3)) % 3)
        return els, add, mul, neg
    raise ValueError

def desargues(q):
    els, add, mul, neg = field(q)
    one = 1
    # generator
    for g in els[1:]:
        x, seen = one, set()
        for k in range(q - 1):
            seen.add(x); x = mul(x, g)
        if len(seen) == q - 1: break
    lg = {}; x = one
    for k in range(q - 1):
        lg[x] = k; x = mul(x, g)
    nz = [e for e in els if e != 0]
    dirs = [(1, f) for f in els] + [(0, 1)]
    def phi(x, P):
        d = dirs[x]
        if d == (0, 1): return P[0]
        return add(P[1], neg(mul(d[1], P[0])))
    m = (q - 1) // 2
    L = q + 1
    b = {}; a = {}
    for x in range(L):
        for r in range(L):
            if r == x: continue
            l = lg[phi(x, dirs[r])]
            for e in (0, 1):
                bb = (e + l) % 2
                b[(x, 2 * r + e)] = bb
                a[(x, 2 * r + e)] = ((e + l - bb) // 2) % m
    return b, a

def check_comb(q, b, a):
    """full combinatorial conditions (cells are permutations), as a test of the model"""
    m = (q - 1) // 2; L = q + 1
    for x in range(L):
        for r in range(L):
            if r != x and b[(x, 2*r)] == b[(x, 2*r+1)]: return False
    for x in range(L):
        for y in range(x + 1, L):
            cells = {}
            for rho in range(2 * L):
                r = rho // 2
                if r in (x, y): continue
                cells.setdefault((b[(x, rho)], b[(y, rho)]), []).append((a[(y, rho)] - a[(x, rho)]) % m)
            for v in cells.values():
                if sorted(v) != list(range(m)): return False
            if len(cells) != 4: return False
    for rho in range(2 * L):
        for rho2 in range(rho + 1, 2 * L):
            r, r2 = rho // 2, rho2 // 2
            if r == r2: continue
            v = [(a[(x, rho2)] - a[(x, rho)]) % m for x in range(L) if x not in (r, r2) and b[(x, rho)] == b[(x, rho2)]]
            if sorted(v) != list(range(m)): return False
    return True

def b_from_S(S):
    L = len(S); b = {}
    for x in range(L):
        for r in range(L):
            if r == x: continue
            b0 = 0 if S[x][r] == 1 else 1
            b[(x, 2*r)] = b0; b[(x, 2*r+1)] = 1 - b0
    return b

def system(q, b):
    L = q + 1; m = (q - 1) // 2
    var = {}
    for x in range(L):
        for rho in range(2 * L):
            if rho // 2 != x: var[(x, rho)] = len(var)
    V = len(var); rows = []
    for x in range(L):
        for y in range(x + 1, L):
            for bb in itertools.product((0, 1), repeat=2):
                row = np.zeros(V, dtype=np.int64)
                for rho in range(2 * L):
                    if rho // 2 in (x, y): continue
                    if (b[(x, rho)], b[(y, rho)]) == bb:
                        row[var[(y, rho)]] += 1; row[var[(x, rho)]] -= 1
                rows.append(row)
    for rho in range(2 * L):
        for rho2 in range(rho + 1, 2 * L):
            r, r2 = rho // 2, rho2 // 2
            if r == r2: continue
            row = np.zeros(V, dtype=np.int64)
            for x in range(L):
                if x in (r, r2): continue
                if b[(x, rho)] == b[(x, rho2)]:
                    row[var[(x, rho2)]] += 1; row[var[(x, rho)]] -= 1
            rows.append(row)
    A = np.array(rows)
    rhs = m * (m - 1) // 2
    # D projection
    Dp = []
    for x in range(L):
        for r in range(L):
            if r == x: continue
            row = np.zeros(V, dtype=np.int64)
            row[var[(x, 2*r+1)]] += 1; row[var[(x, 2*r)]] -= 1
            Dp.append(row)
    Dp = np.array(Dp)
    # gauge generators: u_rho (a_x(rho) -= 1 for all x), v_{x,bb} (a_x(rho) += 1 where b_x(rho)=bb)
    G = []
    for rho in range(2 * L):
        g = np.zeros(V, dtype=np.int64)
        for x in range(L):
            if (x, rho) in var: g[var[(x, rho)]] = -1
        G.append(g)
    for x in range(L):
        for bb in (0, 1):
            g = np.zeros(V, dtype=np.int64)
            for rho in range(2 * L):
                if (x, rho) in var and b[(x, rho)] == bb: g[var[(x, rho)]] = 1
            G.append(g)
    G = np.array(G).T
    T = np.array([b[(x, 2*r)] for x in range(L) for r in range(L) if r != x])
    return A, rhs, Dp, G, T, var

def analyse(q, b, P, rhs_override=None, verbose=True):
    """work mod prime P (P | m). returns dict"""
    A, rhs, Dp, G, T, var = system(q, b)
    c = np.full(A.shape[0], (rhs if rhs_override is None else rhs_override) % P, dtype=np.int64)
    x0, N = solve_affine(A, c, P)
    out = {'V': A.shape[1], 'E': A.shape[0], 'rankA': rank(A, P)}
    if x0 is None:
        out['consistent'] = False; return out
    out['consistent'] = True
    out['nullity'] = N.shape[1]
    DN = (Dp @ N) % P; DG = (Dp @ G) % P
    rN = rank(DN.T, P); rG = rank(DG.T, P)
    rNG = rank(np.concatenate([DN, DG], axis=1).T, P)
    d0 = (Dp @ x0 - T) % P  # particular solution's D minus target
    rG0 = rank(np.concatenate([DG, d0.reshape(-1, 1)], axis=1).T, P)
    out.update(dimD_Sol=rN, dimD_Gauge=rG, dimD_both=rNG, particular_in_T_plus_gauge=(rG0 == rG))
    out['forced'] = (rN == rG == rNG) and (rG0 == rG)
    return out

def D_in_target(q, b, a, P):
    A, rhs, Dp, G, T, var = system(q, b)
    vec = np.zeros(A.shape[1], dtype=np.int64)
    for k, i in var.items(): vec[i] = a[k]
    m = (q - 1) // 2
    ok_eq = np.all((A @ vec - m*(m-1)//2) % m == 0)
    DG = (Dp @ G) % P
    d = (Dp @ vec - T) % P
    return bool(ok_eq), rank(np.concatenate([DG, d.reshape(-1, 1)], axis=1).T, P) == rank(DG.T, P)

if __name__ == '__main__':
    q = int(sys.argv[1])
    b, a = desargues(q)
    m = (q - 1) // 2
    print('q', q, 'm', m, 'Desargues model satisfies full conditions:', check_comb(q, b, a))
    L = q + 1
    S = [[0 if x == r else (1 if b[(x, 2*r)] == 0 else -1) for r in range(L)] for x in range(L)]
    S_ = np.array(S); print('S S^T = qI:', np.array_equal(S_ @ S_.T, q * np.eye(L, dtype=int)))
    # prime factors of m
    fac = [P for P in range(2, m + 1) if m % P == 0 and all(P % d for d in range(2, P))]
    for P in fac:
        rhs_mod = (m * (m - 1) // 2) if True else 0
        # reduction mod P of "values form a permutation of Z_m": sum of residues mod P
        s = sum(k % P for k in range(m)) % P
        res = analyse(q, b, P, rhs_override=s)
        print(' mod', P, 'rhs', s, res, 'Desargues D in T+Gauge:', D_in_target(q, b, a, P))
