# Separate check of the solutions (no code shared with the C++ program): axioms of a projective plane, the action of H, and for prime order the coordinatisation, compared with y = mx + b
import sys
from itertools import combinations
f,n=sys.argv[1],int(sys.argv[2]);K=n+1;h=(n-1)//2
T=[list(map(int,l.split())) for l in open(f)]
i=0
while i<len(T):
    hd=T[i];R=T[i+1:i+1+2*K];i+=1+2*K
    N=1+K*(n-1)                       # affine points; infinity N+j
    pt=lambda j,c,g:1+(n-1)*j+(c//h)*h+(c%h+g)%h
    L=[frozenset([0,N+j]+[1+(n-1)*j+q for q in range(n-1)]) for j in range(K)]
    for a,r in enumerate(R):
        for g in range(h): L.append(frozenset([N+a//2]+[pt(j,c,g) for j,c in enumerate(r) if c>=0]))
    L.append(frozenset(N+j for j in range(K)))
    v=n*n+n+1
    assert len(set(L))==v and all(len(l)==n+1 for l in L)
    J={}
    for l in L:
        for x,y in combinations(sorted(l),2):
            assert (x,y) not in J; J[x,y]=l
    assert len(J)==v*(v-1)//2
    # homology
    sh=lambda x:x if x==0 or x>=N else (x-1)//h*h+1+((x-1)%h+1)%h
    assert set(frozenset(map(sh,l)) for l in L)==set(L)
    join=lambda x,y:J[min(x,y),max(x,y)]
    meet=lambda a,b:next(iter(a&b))
    res=''
    if n in(5,7,11):
        inf=L[-1];X,Y,D=N,N+1,N+2;O=0
        dg=join(O,D);one=next(p for p in sorted(dg) if p not in(O,D))
        # labels on diagonal: a -> a+1 : line through (0,1) of slope D, at x=a
        P=lambda a,b:meet(join(a,Y),join(b,X)) if a!=b else a   # a,b points on diagonal: point (a,b)
        l1=join(P(O,one),D);lab=[O];
        while True:
            q=meet(l1,join(lab[-1],Y)); nx=meet(join(q,X),dg)
            if nx==O:break
            lab.append(nx)
        ok=len(lab)==n
        if ok:
            pts=[[P(lab[x],lab[y]) for y in range(n)] for x in range(n)]
            S=set(l-inf for l in L)
            ok=all(frozenset(pts[x][(m*x+b)%n] for x in range(n)) in S for m in range(n) for b in range(n))
        res='Desarguesian(y=mx+b)' if ok else 'NOT Desarguesian in these coordinates'
    print(hd,'plane axioms OK, H OK',res)
