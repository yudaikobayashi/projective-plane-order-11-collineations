# sat-lift.py - SAT lifting of an orbit matrix A (free action of Z_q, m orbits) to a projective plane.
# Independent second implementation (2026-12-29). Same normalisation as orbit-matrices.cpp
# (BFS spanning tree of the support graph from column 0: tree cells contain 0).
# Constraints (all are exactly the plane axioms, plus the dual axioms which every plane satisfies):
#   |D_jk| = a_jk ;  W(k,d): exactly one (j,x) with x, x+d in D_jk (d=1..(q-1)/2)
#   C(k,l,z): exactly one (j,x) with x in D_jk, x+z in D_jl ;  dual: RW(j,d), RC(j,i,z) analogously.
# Enumerates all solutions with blocking clauses.  Usage: python sat-lift.py n q Aspec out.txt [ncubecells]
#   Aspec: rows as digit strings separated by ',' e.g. 0111333,1133013,...
import sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from collections import deque

n=int(sys.argv[1]); q=int(sys.argv[2]); A=[[int(ch) for ch in r] for r in sys.argv[3].split(',')]
out=sys.argv[4]
m=len(A); assert m*q==n*n+n+1
top=[0]
def nv():
    top[0]+=1; return top[0]
X={}
for j in range(m):
    for k in range(m):
        if A[j][k]:
            for x in range(q): X[j,k,x]=nv()
cl=[]
AND={}
def land(a,b):
    key=(min(a,b),max(a,b))
    if key in AND: return AND[key]
    p=nv(); AND[key]=p
    cl.extend([[-p,a],[-p,b],[p,-a,-b]]); return p
def exactly_one(lits):
    if not lits: cl.append([]); return
    cl.append(list(lits))
    enc=CardEnc.atmost(lits=lits,bound=1,top_id=top[0],encoding=EncType.seqcounter)
    top[0]=max(top[0],enc.nv); cl.extend(enc.clauses)
def exactly_k(lits,kk):
    enc=CardEnc.equals(lits=lits,bound=kk,top_id=top[0],encoding=EncType.seqcounter)
    top[0]=max(top[0],enc.nv); cl.extend(enc.clauses)
for (j,k) in {(j,k) for (j,k,x) in X}:
    exactly_k([X[j,k,x] for x in range(q)],A[j][k])
h=(q-1)//2
# primal
for k in range(m):
    for d in range(1,h+1):
        exactly_one([land(X[j,k,x],X[j,k,(x+d)%q]) for j in range(m) if A[j][k]>=2 for x in range(q)])
    for l in range(k+1,m):
        for z in range(q):
            exactly_one([land(X[j,k,x],X[j,l,(x+z)%q]) for j in range(m) if A[j][k] and A[j][l] for x in range(q)])
# dual
for j in range(m):
    for d in range(1,h+1):
        exactly_one([land(X[j,k,x],X[j,k,(x+d)%q]) for k in range(m) if A[j][k]>=2 for x in range(q)])
    for i in range(j+1,m):
        for z in range(q):
            exactly_one([land(X[j,k,x],X[i,k,(x+z)%q]) for k in range(m) if A[j][k] and A[i][k] for x in range(q)])
# tree normalisation: minimum spanning tree of the support graph with weight a_jk (Kruskal),
# so that as many tree cells as possible have a_jk = 1 (then the normalisation is unique on them)
par=list(range(2*m))
def fd(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
tree=[]
for (a_,r,c) in sorted((A[r][c],r,c) for r in range(m) for c in range(m) if A[r][c]):
    x,y=fd(r),fd(m+c)
    if x!=y: par[x]=y; tree.append((r,c))
assert len(tree)==2*m-1
for (r,c) in tree: cl.append([X[r,c,0]])
import itertools
def distinct_diff_sets(a_):
    res=[]
    for S_ in itertools.combinations(range(q),a_):
        ds=[(x-y)%q for x in S_ for y in S_ if x!=y]
        if len(set(ds))==len(ds): res.append(S_)
    return res
ncube=int(sys.argv[5]) if len(sys.argv)>5 else 0   # number of cube cells (0 = single call)
treeset=set(tree)
cubecells=sorted([(-A[r][c],r,c) for r in range(m) for c in range(m) if A[r][c]>=2 and (r,c) not in treeset])[:ncube]
cubes=[[]]
for (na,r,c) in cubecells:
    opts=distinct_diff_sets(-na)
    cubes=[cb+[(r,c,S_)] for cb in cubes for S_ in opts]
done=set()
import os
if os.path.exists(out):
    for line in open(out):
        if line.startswith('DONE'): done.add(int(line.split()[1]))
xs=sorted(X.values())
t0=time.time(); ns=0
with Solver(name='cadical195',bootstrap_with=cl) as S, open(out,'a') as f:
  for ci,cb in enumerate(cubes):
    if ci in done: continue
    assum=[]
    for (r,c,S_) in cb: assum+=[X[r,c,x] if x in S_ else -X[r,c,x] for x in range(q)]
    nsc=0; blocks=[]
    while S.solve(assumptions=assum):
        mod=S.get_model(); val=set(v for v in mod if v>0)
        ns+=1; nsc+=1
        row=[]
        for j in range(m):
            cells=[]
            for k in range(m):
                if not A[j][k]: cells.append('-')
                else: cells.append(','.join(str(x) for x in range(q) if X[j,k,x] in val))
            row.append(' '.join(cells))
        f.write('S '+' | '.join(row)+'\n'); f.flush()
        S.add_clause([-v if v in val else v for v in xs])
    f.write('DONE %d sols %d time %.1f\n'%(ci,nsc,time.time()-t0)); f.flush()
    if ci%20==0: print('cube',ci,'/',len(cubes),'sols',ns,'time %.1f'%(time.time()-t0),flush=True)
print('n=%d q=%d A=%s vars=%d clauses=%d cubes=%d sols=%d time=%.1fs'%(n,q,sys.argv[3],top[0],len(cl),len(cubes),ns,time.time()-t0),flush=True)
