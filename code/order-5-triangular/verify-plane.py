# verify-plane.py - independent checker for planes found by the searches.
#  * builds the 133 (or v) lines, checks: v lines of size n+1, every pair of points on exactly one line
#  * Desargues test: planar ternary ring from the quadrangle (first 4 points in general position);
#    plane is Desarguesian  <=>  T(x,m,b)=x*m+b and (R,+,*) is a field  (Hall coordinatisation; one quadrangle suffices
#    for "=>"-direction of the test: a linear PTR that is a field gives PG(2,F); PG(2,F) gives a field from any quadrangle)
#  * for prime n also the n-rank of the incidence matrix (67 for PG(2,11))
# usage: python verify-plane.py free n q FILE     (lines 'S c c c | c c c | ...' or 'A0 | ...' , cell = '-' or 'x,y,z')
#        python verify-plane.py lines n FILE      (each line of FILE: a plane as ';'-separated lines of space-separated points)
import sys, itertools
from collections import Counter

def check_plane(L, v, n):
    if len(L)!=v or any(len(set(l))!=n+1 for l in L): return False,'sizes'
    cnt=Counter()
    for l in L:
        for a,b in itertools.combinations(sorted(l),2): cnt[a,b]+=1
    if len(cnt)!=v*(v-1)//2 or any(c!=1 for c in cnt.values()): return False,'pairs'
    return True,'ok'

def ptr_desargues(L, v, n):
    lines=[frozenset(l) for l in L]
    on={p:[i for i,l in enumerate(lines) if p in l] for p in range(v)}
    def join(a,b):
        s=set(on[a])&set(on[b]); assert len(s)==1; return next(iter(s))
    def meet(i,j):
        s=lines[i]&lines[j]; assert len(s)==1; return next(iter(s))
    # quadrangle O,X,Y,I : pick O=0, X=1st point, Y=first point not on OX, I=first not on OX,OY,XY
    O=0; X=1; lOX=join(O,X)
    Y=next(p for p in range(v) if p not in lines[lOX])
    lOY=join(O,Y); lXY=join(X,Y)
    I=next(p for p in range(v) if p not in lines[lOX] and p not in lines[lOY] and p not in lines[lXY])
    linf=lXY; lOI=join(O,I)
    R=[p for p in lines[lOI] if p not in lines[linf]]   # coordinates = points of OI off linf
    idx={p:i for i,p in enumerate(R)}
    def pt(x,y):  # affine point with coords (x,y): vertical through (x,x) meets horizontal through (y,y)
        return meet(join(R[x],Y), join(R[y],X))
    zero=idx[O]; one=idx[I]
    def slope_pt(mm):  # point (m) on linf: line O-(1,m)
        return meet(join(O,pt(one,mm)), linf)
    N=len(R)
    T={}
    for mm in range(N):
        S=slope_pt(mm)
        for b in range(N):
            lb=join(pt(zero,b),S)
            for x in range(N):
                P=meet(lb, join(R[x],Y))
                # y-coordinate of P
                yy=idx[meet(join(P,X), lOI)]
                T[x,mm,b]=yy
    add=lambda a,b:T[a,one,b]; mul=lambda a,b:T[a,b,zero]
    rng=range(N)
    ok = all(T[x,mm,b]==add(mul(x,mm),b) for x in rng for mm in rng for b in rng)
    ok = ok and all(add(a,b)==add(b,a) and mul(a,b)==mul(b,a) for a in rng for b in rng)
    ok = ok and all(add(add(a,b),c)==add(a,add(b,c)) and mul(mul(a,b),c)==mul(a,mul(b,c)) and mul(a,add(b,c))==add(mul(a,b),mul(a,c)) for a in rng for b in rng for c in rng)
    return ok

def prank(L, v, p):
    rows=[]
    for l in L:
        r=[0]*v
        for x in l: r[x]=1
        rows.append(r)
    rank=0; col=0; M=rows
    for col in range(v):
        piv=next((i for i in range(rank,len(M)) if M[i][col]%p),None)
        if piv is None: continue
        M[rank],M[piv]=M[piv],M[rank]
        inv=pow(M[rank][col],p-2,p)
        M[rank]=[(e*inv)%p for e in M[rank]]
        for i in range(len(M)):
            if i!=rank and M[i][col]%p:
                f=M[i][col]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[rank])]
        rank+=1
    return rank

def isprime(x): return x>1 and all(x%d for d in range(2,int(x**0.5)+1))

def free_lines(line, n, q):
    rows=[r.strip() for r in line.split('|')[1:]] if line.startswith('A') else [r.strip() for r in line[1:].split('|')]
    m=len(rows); v=m*q; L=[]
    for j,r in enumerate(rows):
        cells=r.split()
        assert len(cells)==m
        for t in range(q):
            l=[]
            for k,c in enumerate(cells):
                if c=='-': continue
                for x in c.split(','): l.append(k*q+(int(x)+t)%q)
            L.append(l)
    return L, v

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='free':
        n=int(sys.argv[2]); q=int(sys.argv[3]); F=sys.argv[4]
        res=Counter(); bad=0
        for line in open(F):
            line=line.strip()
            if not line: continue
            L,v=free_lines(line,n,q)
            ok,why=check_plane(L,v,n)
            if not ok: bad+=1; print('NOT A PLANE:',why,line[:80]); continue
            d=ptr_desargues(L,v,n)
            r=prank(L,v,n) if isprime(n) else None
            res[(d,r)]+=1
            if not d: print('NON-DESARGUES:',line)
        print('file',F,'planes:',dict(res),'bad:',bad)
    elif mode=='flag':
        p=int(sys.argv[2]); F=sys.argv[3]; v=p*p+p+1
        res=Counter(); bad=0
        for line in open(F):
            line=line.strip()
            if not line.startswith('H'): continue
            H=[[int(ch,16) for ch in row] for row in line.split()[1:]]
            L=[[0]+[1+x for x in range(p)]]
            for t in range(p): L.append([0]+[1+p+k*p+t for k in range(p)])
            for j in range(p):
                for s_ in range(p): L.append([1+s_]+[1+p+H[j][t]*p+(t+s_)%p for t in range(p)])
            ok,why=check_plane(L,v,p)
            if not ok: bad+=1; print('NOT A PLANE:',why); continue
            d=ptr_desargues(L,v,p); r=prank(L,v,p)
            res[(d,r)]+=1
            if not d: print('NON-DESARGUES:',line)
        print('file',F,'planes:',dict(res),'bad:',bad)
    elif mode=='lines':
        n=int(sys.argv[2]); F=sys.argv[3]; v=n*n+n+1
        res=Counter(); bad=0
        for line in open(F):
            line=line.strip()
            if not line: continue
            L=[[int(x) for x in s.split()] for s in line.split(';')]
            ok,why=check_plane(L,v,n)
            if not ok: bad+=1; print('NOT A PLANE:',why); continue
            d=ptr_desargues(L,v,n); r=prank(L,v,n) if isprime(n) else None
            res[(d,r)]+=1
            if not d: print('NON-DESARGUES:',line[:200])
        print('file',F,'planes:',dict(res),'bad:',bad)
