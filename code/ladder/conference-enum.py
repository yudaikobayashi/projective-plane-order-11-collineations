# Enumerate all normalized conference matrices of order L (zero diagonal, row 0 and column 0 all +1 off the diagonal).
# Written independently. Output: one matrix per line (core rows 1..L-1 as +/- strings).
import sys, itertools
import numpy as np

L = int(sys.argv[1]); out = sys.argv[2]
cands = {}
for i in range(1, L):
    pos = [j for j in range(1, L) if j != i]
    rows = []
    for plus in itertools.combinations(pos, len(pos) // 2):
        v = np.zeros(L, dtype=np.int64)
        for j in pos: v[j] = -1
        for j in plus: v[j] = 1
        rows.append(v)
    cands[i] = np.array(rows)

sols = []
nodes = 0
def rec(i, chosen, pool):
    global nodes
    nodes += 1
    if i == L:
        sols.append(list(chosen)); return
    for v in pool[i]:
        # filter later pools
        newpool = dict(pool)
        ok = True
        for k in range(i + 1, L):
            P = pool[k]
            P = P[(P @ v) == -1]
            if len(P) == 0: ok = False; break
            newpool[k] = P
        if not ok: continue
        chosen.append(v); rec(i + 1, chosen, newpool); chosen.pop()

rec(1, [], cands)
with open(out, 'w') as f:
    for s in sols:
        f.write(' '.join(''.join('+' if x == 1 else ('-' if x == -1 else '0') for x in row[1:]) for row in s) + '\n')
print('L', L, 'normalized matrices', len(sols), 'nodes', nodes)
