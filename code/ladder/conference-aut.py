# |Aut| of a zero-diagonal conference matrix S under Gamma = {S -> D P S P^T E} (D, E diagonal +-1, modulo (D,E) ~ (-D,-E)).
# If the enumeration gives N_norm normalized matrices and 2 * L! / |Aut(S)| == N_norm, the class of S is the only one.
import sys
import numpy as np
sys.setrecursionlimit(10000)

def paley_S(q):
    # from the Desargues model of ladder (b-part), which is Paley-type
    from ladder import desargues
    b, a = desargues(q)
    L = q + 1
    return [[0 if x == r else (1 if b[(x, 2*r)] == 0 else -1) for r in range(L)] for x in range(L)]

def count_aut(S):
    L = len(S); total = 0
    for a in range(L):            # pi(0) = a
        for e0 in (1, -1):        # d0 = 1 fixed (mod global sign)
            pi = [a] + [None] * (L - 1); used = {a}
            d = [1] + [0] * (L - 1); e = [e0] + [0] * (L - 1)
            def rec(i):
                nonlocal total
                if i == L:
                    total += 1; return
                for t in range(L):
                    if t in used: continue
                    # signs for index i
                    ei = S[0][i] * S[a][t]          # d0 * e_i * S[a][t] = S[0][i]
                    di = S[i][0] * e0 * S[t][a]     # d_i * e0 * S[t][a] = S[i][0]
                    ok = True
                    for j in range(1, i):
                        if d[i - 0] is None: pass
                        if di * e[j] * S[t][pi[j]] != S[i][j] or d[j] * ei * S[pi[j]][t] != S[j][i]:
                            ok = False; break
                    if not ok: continue
                    pi[i] = t; used.add(t); d[i] = di; e[i] = ei
                    rec(i + 1)
                    used.discard(t); pi[i] = None
            rec(1)
    return total

if __name__ == '__main__':
    q = int(sys.argv[1])
    S = paley_S(q)
    A = count_aut(S)
    import math
    L = q + 1
    print('q', q, 'L', L, '|Aut(S)|', A, 'predicted normalized count if unique = 2*L!/|Aut| =', 2 * math.factorial(L) // A, (2 * math.factorial(L)) % A)
