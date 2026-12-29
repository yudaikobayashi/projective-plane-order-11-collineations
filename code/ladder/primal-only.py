# Does the primal half of the system (line-line conditions only, as in Matulic-Bedenic 1985) already force D?
import sys, numpy as np
import ladder as lc
q=int(sys.argv[1]); P=int(sys.argv[2])
b,a=lc.desargues(q)
A,rhs,Dp,G,T,var=lc.system(q,b)
L=q+1; npr=L*(L-1)//2*4
for name,rows in (('primal',A[:npr]),('dual',A[npr:]),('both',A)):
    s=sum(k%P for k in range((q-1)//2))%P
    x0,N=lc.solve_affine(rows,np.full(rows.shape[0],s,dtype=np.int64),P)
    DN=(Dp@N)%P; DG=(Dp@G)%P
    print(q,P,name,'nullity',N.shape[1],'dimD_Sol',lc.rank(DN.T,P),'dimD_Gauge',lc.rank(DG.T,P))
