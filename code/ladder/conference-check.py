# For every normalized conference matrix S of order q+1, check that the linear system forces D into T + Gauge (mod P).
import sys
import numpy as np
from ladder import analyse, b_from_S

q = int(sys.argv[1]); P = int(sys.argv[2]); fn = sys.argv[3]
L = q + 1
cnt = 0; bad = 0; dims = {}
for line in open(fn):
    rows = line.split()
    S = [[0] + [1] * (L - 1)]
    for i, s in enumerate(rows, start=1):
        S.append([1] + [1 if ch == '+' else (-1 if ch == '-' else 0) for ch in s])
    S_ = np.array(S)
    assert np.array_equal(S_ @ S_.T, q * np.eye(L, dtype=int))
    m = (q - 1) // 2
    s = sum(k % P for k in range(m)) % P
    res = analyse(q, b_from_S(S), P, rhs_override=s)
    key = (res.get('nullity'), res.get('dimD_Sol'), res.get('dimD_Gauge'), res.get('forced'))
    dims[key] = dims.get(key, 0) + 1
    cnt += 1
    if not res.get('forced'): bad += 1
    if cnt % 200 == 0: print(cnt, dims, flush=True)
print('q', q, 'P', P, 'matrices', cnt, 'not forced', bad, dims)
