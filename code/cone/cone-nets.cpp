// Nets of order n with a group H of n-1 homologies (centre O, axis at infinity), H any group.
// Labels: H = 0..m-1 (identity 0), zero label = m. Rays r=0..n; col[r] = label of the ray representative; H acts by left mult.
#include "rc.h"
int m,n,R,pr; vector<vector<int>>mu;vector<int>iv; vector<vector<u32>> img; // img[g][mask]= g*mask
typedef vector<int> Col;
void group(string s){ // each as permutation-free explicit tables
 auto mk=[&](int mm,function<int(int,int)>f){m=mm;mu.assign(m,vector<int>(m));for(int a=0;a<m;a++)for(int b=0;b<m;b++)mu[a][b]=f(a,b);};
 if(s[0]=='Z'){int k=atoi(s.c_str()+1);mk(k,[=](int a,int b){return(a+b)%k;});}
 else if(s[0]=='D'){int k=atoi(s.c_str()+1);mk(2*k,[=](int a,int b){int i=a%k,e=a/k,j=b%k,f=b/k;return((e?i-j+k:i+j)%k)+k*(e^f);});}
 else if(s=="E8")mk(8,[](int a,int b){return a^b;});
 else if(s=="C4xC2")mk(8,[](int a,int b){return((a+b)&3)|((a^b)&4);});
 else if(s=="Q8")mk(8,[](int a,int b){int i=a&3,e=a>>2,j=b&3,f=b>>2;int k=e?i-j:i+j;if(e&&f)k+=2;return((k%4+4)%4)+4*(e^f);});
 else exit(1);
 for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int c=0;c<m;c++)if(mu[mu[a][b]][c]!=mu[a][mu[b][c]]){puts("not assoc");exit(1);}
 iv.assign(m,0);for(int a=0;a<m;a++)for(int b=0;b<m;b++)if(!mu[a][b])iv[a]=b;
 n=m+1;R=n+1;img.assign(m,vector<u32>(1<<m,0));for(int g=0;g<m;g++)for(int q=0;q<1<<m;q++)for(int a=0;a<m;a++)if(q>>a&1)img[g][q]|=1u<<mu[g][a];}
long nodes=0;
// all columns compatible with the columns C, with c[fix]=0(identity) if fix>=0 (and then c[fix]!=zero)
void columns(const vector<Col>&C,int fix,const function<void(const Col&)>&cb){ int k=C.size();Col c(R,-1);vector<u32>un(k,(1u<<m)-1);
 u32 zr=0;for(auto&x:C)for(int r=0;r<R;r++)if(x[r]==m)zr|=1u<<r;
 function<void(u32,bool)>rec=[&](u32 left,bool zero){nodes++;if(!left){if(zero)cb(c);return;}
  int b=-1,bc=99;u32 bm=0;for(int r=0;r<R;r++)if(left>>r&1){u32 a=(1u<<m)-1;for(int j=0;j<k;j++)if(C[j][r]!=m)a&=img[C[j][r]][un[j]];if(!zero&&!(zr>>r&1))a|=1u<<m;int t=__builtin_popcount(a);if(t<bc){bc=t;b=r;bm=a;if(!t)return;}}
  for(u32 a=bm;a;a&=a-1){int x=__builtin_ctz(a);c[b]=x;if(x==m){rec(left&~(1u<<b),true);continue;}
   for(int j=0;j<k;j++)if(C[j][b]!=m)un[j]^=1u<<mu[iv[C[j][b]]][x];
   rec(left&~(1u<<b),zero);for(int j=0;j<k;j++)if(C[j][b]!=m)un[j]^=1u<<mu[iv[C[j][b]]][x];}};
 u32 all=(1u<<R)-1;if(fix>=0){c[fix]=0;for(int j=0;j<k;j++)if(C[j][fix]!=m)un[j]^=1u<<iv[C[j][fix]];all&=~(1u<<fix);}rec(all,false);}
bool compat(const Col&a,const Col&b){u32 u=0;for(int r=0;r<R;r++){if(a[r]==m&&b[r]==m)return false;if(a[r]==m||b[r]==m)continue;u32 t=1u<<mu[iv[a[r]]][b[r]];if(u&t)return false;u|=t;}return true;}
VV points(const vector<Col>&C){VV P;int k=C.size();P.push_back(vector<int>(k,m));for(int r=0;r<R;r++)for(int h=0;h<m;h++){vector<int>q(k);for(int j=0;j<k;j++)q[j]=C[j][r]==m?m:mu[h][C[j][r]];P.push_back(q);}return P;}
string prof(const VV&P,int k,int p){string s;char b[99];for(int t=3;t<=k;t++){map<int,int>h;subsets(k,t,[&](const vector<int>&K){h[V0(P,n,K,p)]++;});sprintf(b,"|%d:",t);s+=b;for(auto&x:h){sprintf(b," V0=%dx%d",x.first,x.second);s+=b;}}return s;}
// projective plane invariants for a complete net: axioms, p-rank, Fano subplanes per point / line
string planeinv(const VV&P,int k,int p){int N=n*n+n+1;vector<vector<int>>L(N,vector<int>());auto inc=vector<vector<char>>(N,vector<char>(N,0));
 for(size_t i=0;i<P.size();i++)for(int j=0;j<k;j++)inc[i][j*n+P[i][j]]=1;for(int j=0;j<k;j++){for(int a=0;a<n;a++)inc[n*n+j][j*n+a]=1;inc[n*n+j][N-1]=1;}
 vector<vector<int>>J(N,vector<int>(N,-1)),M(N,vector<int>(N,-1));for(int l=0;l<N;l++){vector<int>q;for(int x=0;x<N;x++)if(inc[x][l])q.push_back(x);if((int)q.size()!=n+1)return"BAD";for(int a:q)for(int b:q)if(a!=b){if(J[a][b]>=0)return"BAD";J[a][b]=l;}}
 for(int x=0;x<N;x++){vector<int>q;for(int l=0;l<N;l++)if(inc[x][l])q.push_back(l);for(int a:q)for(int b:q)if(a!=b)M[a][b]=x;}
 VV Q;/*rank*/int rk=0;{vector<vector<int>>B(N);for(int x=0;x<N;x++){vector<int>v(inc[x].begin(),inc[x].end());for(int c=0;c<N;c++)if(v[c]){if(B[c].empty()){int t=1;while(t*v[c]%p!=1)t++;for(int&y:v)y=y*t%p;B[c]=v;rk++;break;}int t=p-v[c];for(int d=c;d<N;d++)v[d]=(v[d]+t*B[c][d])%p;}}}
 vector<long>fp(N,0),fl(N,0);long F=0;if(n<=9)for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){int ab=J[a][b],ac=J[a][c],bc=J[b][c];if(ab==ac)continue;for(int d=c+1;d<N;d++){if(inc[d][ab]||inc[d][ac]||inc[d][bc])continue;int x=M[ab][J[c][d]],y=M[ac][J[b][d]],z=M[bc][J[a][d]];int l=J[x][y];if(!inc[z][l])continue;F++;for(int q:{a,b,c,d,x,y,z})fp[q]++;for(int q:{ab,ac,bc,J[c][d],J[b][d],J[a][d],l})fl[q]++;}}
 map<long,int>hp,hl;for(int i=0;i<N;i++)hp[fp[i]/7]++,hl[fl[i]/7]++;char b[99];sprintf(b,"rank=%d Fano=%ld points:",rk,F/7);string s=b;for(auto&x:hp){sprintf(b," %ldx%d",x.first,x.second);s+=b;}s+=" lines:";for(auto&x:hl){sprintf(b," %ldx%d",x.first,x.second);s+=b;}return s;}
void show(const vector<Col>&C){for(int r=0;r<R;r++){printf("(");for(size_t j=0;j<C.size();j++)printf("%s%d",j?",":"",C[j][r]);printf(") ");}puts("");}
int main(int ac,char**av){ group(av[1]);pr=atoi(av[2]);bool tr=ac>3&&atoi(av[3]); setvbuf(stdout,0,_IONBF,0);
 // rays: 0=(0,1), 1=(1,0), 2+s=(1,s); columns 1,2:
 Col c1(R,0),c2(R);c1[0]=m;c2[0]=0;c2[1]=m;for(int s=0;s<m;s++)c2[2+s]=s;
 vector<Col>C3;columns({c1,c2},2,[&](const Col&c){C3.push_back(c);});
 printf("group %s order n=%d; cone 3-nets (normal form): %zu\n",av[1],n,C3.size());
 long n4=0;map<string,long>H4,HT,H5,H6,HP;map<int,long>reach;map<string,int>ex;map<int,long>cand;long planes=0;set<vector<Col>>s5,s6;
 for(auto&c3:C3)columns({c1,c2,c3},2,[&](const Col&c4){ n4++;vector<Col>C={c1,c2,c3,c4};
  VV P=points(C);if(!isnet(P,n,4)){puts("NOT NET");exit(1);}
  if(!tr||tr){string q=prof(P,4,pr);H4[q]++;if(tr){char b[32];long t=transv(P,n,4);sprintf(b," T=%ld",t);HT[q+b]++;if(!ex[q+b]++){printf("ex4 %s%s: ",q.c_str(),b);show(C);}}}
  vector<Col>E;columns(C,2,[&](const Col&c){E.push_back(c);});
  // columns with zero at ray 2: normalise at ray 0
  columns(C,0,[&](const Col&c){if(c[2]==m)E.push_back(c);});
  cand[E.size()]++;int e=E.size();vector<vector<char>>A(e,vector<char>(e));for(int i=0;i<e;i++)for(int j=0;j<e;j++)A[i][j]=i!=j&&compat(E[i],E[j]);
  int best=0;vector<int>cl;function<void(vector<int>)>rec=[&](vector<int>S){
    if((int)cl.size()>best)best=cl.size();
    if((int)cl.size()==R-4){planes++;vector<Col>D=C;for(int i:cl)D.push_back(E[i]);VV Q=points(D);if(!isnet(Q,n,R)){puts("bad plane");exit(1);}int cy=0;subsets(R,3,[&](const vector<int>&K){cy+=V0(Q,n,K,pr)>0;});char b[64];sprintf(b,"3-subnets with relation %d ",cy);string t=b+planeinv(Q,R,pr);if(!HP[t]++){printf("plane %s: ",t.c_str());show(D);}return;}
    for(size_t a=0;a<S.size();a++){vector<int>T;for(size_t b=a+1;b<S.size();b++)if(A[S[a]][S[b]])T.push_back(S[b]);cl.push_back(S[a]);rec(T);cl.pop_back();}};
  vector<int>S(e);for(int i=0;i<e;i++)S[i]=i;rec(S);reach[best+4]++;
  if(pr==11&&(best==1||best==2)){for(int i=0;i<e;i++){vector<Col>D=C;D.push_back(E[i]);VV Q=points(D);char b[64];sprintf(b,"reach %d ",best+4);string t=b+prof(Q,5,pr);
      if(!H5[t]++){vector<vector<int>>T;transv(Q,n,5,&T);printf("ex5 %s transversals=%zu parallel classes=%ld: ",t.c_str(),T.size(),parclasses(Q,n,T));show(D);}
      for(int j=i+1;j<e;j++)if(A[i][j]){vector<Col>G=D;G.push_back(E[j]);VV Q=points(G);string t=prof(Q,6,pr);if(!H6[t]++){vector<vector<int>>T;transv(Q,n,6,&T);printf("ex6 %s transversals=%zu parallel classes=%ld: ",t.c_str(),T.size(),parclasses(Q,n,T));show(G);}}}}
 });
 printf("cone 4-nets (normal form): %ld  nodes %ld\n",n4,nodes);for(auto&x:H4)printf("4net %s : %ld\n",x.first.c_str(),x.second);for(auto&x:HT)printf("4net+T %s : %ld\n",x.first.c_str(),x.second);
 for(auto&x:cand)printf("candidate columns %d : %ld\n",x.first,x.second);for(auto&x:reach)printf("largest cone extension: %d classes : %ld\n",x.first,x.second);
 for(auto&x:H5)printf("5net %s : %ld\n",x.first.c_str(),x.second);for(auto&x:H6)printf("6net %s : %ld\n",x.first.c_str(),x.second);
 printf("complete planes (sets of columns): %ld\n",planes);for(auto&x:HP)printf("plane %s : %ld\n",x.first.c_str(),x.second);puts("DONE");}
