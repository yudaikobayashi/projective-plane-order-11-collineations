// Independent recheck: affine planes of order n with a group H = Z_h of (O, l_inf)-homologies, 2h = n-1.
// Stage 1: the quotient P (k x (n+1), zero diagonal, other entries 0/1 = signs, rows orthogonal), listed up to equivalence.
// Stage 2: complete search for the lifts of P to values in H = Z_h.  Stage 3: isomorphism classes, extensions, invariants.
// usage: recheck-lift n k [outfile]      k = number of parallel classes (k = n+1: planes)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <functional>
#include <ctime>
using namespace std;
typedef unsigned char u8; typedef vector<int> VI;
int n,K,h,k;
typedef vector<VI> Mat;               // P[i][j], i<rows, j<K, P[i][i]=-1
struct Row{ int cls; signed char s[16], v[16]; }; // s=-1 : no entry
typedef vector<Row> Net;              // rows (0,0),(0,1),(1,0),(1,1),...  row 2i+t in class i
// ---------- quotient ----------
bool orth(const VI&a,const VI&b){int d=0;for(int j=0;j<K;j++)if(a[j]>=0&&b[j]>=0)d+=(a[j]==b[j])?1:-1;return d==0;}
// normalise at class c: row c all 0, column c all 0
Mat norm(const Mat&P,int c){Mat Q=P;int r=P.size();
  for(int i=0;i<r;i++)for(int j=0;j<K;j++)if(j!=i){int cs=(j==c)?0:P[c][j];int rs=(i==c)?0:(P[i][c]);Q[i][j]=P[i][j]^cs^rs;}
  return Q;} // i=c: P[c][j]^P[c][j]=0 ; j=c: P[i][c]^P[i][c]=0
// the normal form leaves only the simultaneous reversal e of the core (i, j != c) undetermined (the signs of row c and of column c are independent), so e is also tried
// all maps sigma (columns, rows->rows) with norm(P,0)(i,j)=norm(Q,sigma0)(si,sj)
void isos(const Mat&P,const Mat&Q,function<bool(const VI&,int)>f){int r=P.size();Mat A=norm(P,0);bool stop=false;
  for(int c=0;c<r&&!stop;c++)for(int e=0;e<2&&!stop;e++){Mat B=norm(Q,c);VI s(K,-1),used(K,0);s[0]=c;used[c]=1;
    function<void(int)>rec=[&](int i){if(stop)return;if(i==K){if(f(s,e))stop=true;return;}
      for(int x=(i<r?0:r);x<(i<r?r:K);x++)if(!used[x]){bool ok=true;
        for(int a=0;a<i&&ok;a++){if(a<r&&A[a][i]!=(B[s[a]][x]^(a?e:0)))ok=false;if(i<r&&A[i][a]!=(B[x][s[a]]^(a?e:0)))ok=false;}
        if(!ok)continue;s[i]=x;used[x]=1;rec(i+1);used[x]=0;s[i]=-1;if(stop)return;}};
    rec(1);}}
VI inv(const Mat&P){ // iso invariant: for each class c, sorted column weights/rows of norm -> cheap hash
  int r=P.size();vector<VI> all;for(int c=0;c<r;c++){VI best;for(int e=0;e<2;e++){Mat B=norm(P,c);for(int i=0;i<r;i++)if(i!=c)for(int j=0;j<K;j++)if(j!=c&&j!=i)B[i][j]^=e;VI v;
    VI a,b;for(int j=r;j<K;j++){int w=0;for(int i=0;i<r;i++)w+=B[i][j];a.push_back(w);}
    for(int j=0;j<r;j++){int w=0,u=0;for(int i=0;i<r;i++)if(i!=j)w+=B[i][j];for(int i=0;i<r;i++)if(i!=j)u+=B[j][i];b.push_back(w*100+u);}
    sort(a.begin(),a.end());sort(b.begin(),b.end());v=a;v.insert(v.end(),b.begin(),b.end());if(e==0||v<best)best=v;}all.push_back(best);}
  sort(all.begin(),all.end());VI o;for(auto&v:all)o.insert(o.end(),v.begin(),v.end());return o;}
vector<Mat> quotients(int kk){
  VI r0(K,0);r0[0]=-1;vector<Mat> L={Mat{r0}};
  for(int r=1;r<kk;r++){map<VI,vector<Mat>> M;long gen=0;
    for(auto&P:L)for(int j=r;j<K;j++){
      Mat Q=P;if(j!=r)for(auto&row:Q)swap(row[j],row[r]);       // new class -> position r
      VI pos;for(int c=1;c<K;c++)if(c!=r)pos.push_back(c);
      for(int m=0;m<(1<<pos.size());m++){if(__builtin_popcount(m)!=(int)pos.size()/2)continue;
        VI w(K,0);w[r]=-1;for(size_t a=0;a<pos.size();a++)w[pos[a]]=m>>a&1;
        bool ok=true;for(auto&row:Q)if(!orth(row,w)){ok=false;break;}
        if(!ok)continue;gen++;Mat R=Q;R.push_back(w);VI key=inv(R);auto&bk=M[key];bool dup=false;
        for(auto&S:bk){isos(R,S,[&](const VI&,int){dup=true;return true;});if(dup)break;}
        if(!dup)bk.push_back(R);}}
    L.clear();for(auto&e:M)for(auto&S:e.second)L.push_back(S);
    printf("quotient k=%d: generated %ld, classes %d\n",r+1,gen,(int)L.size());fflush(stdout);}
  return L;}
// ---------- lifting ----------
inline bool compat(const Row&a,const Row&b){unsigned m=0;for(int j=0;j<K;j++)if(a.s[j]>=0&&a.s[j]==b.s[j]){int d=a.v[j]-b.v[j];if(d<0)d+=h;if(m>>d&1)return false;m|=1u<<d;}return m==(1u<<h)-1;}
long nodes;
void lifts(const Mat&P,function<void(const Net&)>out){
  int r=P.size();vector<VI> perms;VI p(h);for(int i=0;i<h;i++)p[i]=i;do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
  Net net(2*r);auto blank=[&](int c){Row x;x.cls=c;memset(x.s,-1,16);memset(x.v,0,16);return x;};
  for(int t=0;t<2;t++){net[t]=blank(0);for(int j=1;j<K;j++)net[t].s[j]=t;}
  VI order;for(int t=0;t<2;t++)for(int i=1;i<r;i++)order.push_back(2*i+t);
  vector<vector<Row>> C(order.size());
  for(size_t a=0;a<order.size();a++){int i=order[a]/2,t=order[a]&1;
    for(auto&p0:perms)for(auto&p1:perms){Row x=blank(i);x.s[0]=t;int c[2]={0,0};
      for(int j=1;j<K;j++)if(j!=i){int s=P[i][j]^t;x.s[j]=s;x.v[j]=s?p1[c[1]++]:p0[c[0]++];}
      if(a==0){ // reduce first row: values (side0),(side1) independent shifts -> first entries 0; multiplier -> min
        if(p0[0]||p1[0])continue;bool mn=true;
        for(int m=2;m<h&&mn;m++){bool unit=true;for(int q=2;q<=m;q++)if(h%q==0&&m%q==0)unit=false;if(!unit)continue;
          VI u;for(int z:p0)u.push_back(z*m%h);for(int z:p1)u.push_back(z*m%h);VI w=p0;w.insert(w.end(),p1.begin(),p1.end());if(u<w)mn=false;}
        if(!mn)continue;}
      if(!compat(x,net[0])||!compat(x,net[1])){puts("BUG cand");exit(1);}
      C[a].push_back(x);}}
  function<void(size_t,vector<vector<Row>>&)>rec=[&](size_t d,vector<vector<Row>>&L){nodes++;
    if(d==order.size()){out(net);return;}
    for(auto&x:L[d]){net[order[d]]=x;vector<vector<Row>> N(order.size());bool ok=true;
      for(size_t e=d+1;e<order.size()&&ok;e++){
        if(order[e]/2==x.cls){N[e]=L[e];continue;} // same class: supports disjoint automatically
        for(auto&y:L[e])if(compat(x,y))N[e].push_back(y);if(N[e].empty())ok=false;}
      if(ok)rec(d+1,N);}};
  rec(0,C);}
// ---------- canonical form mod gauge (shifts) ----------
void gauge(Net&N){ // rows indexed 2i+t with class i, class-0 rows N[0],N[1]
  int r=N.size();int cs[16][2];memset(cs,0,sizeof cs);
  for(int a=0;a<2;a++)for(int j=1;j<K;j++)cs[j][(int)N[a].s[j]]=N[a].v[j];
  for(auto&x:N)for(int j=1;j<K;j++)if(x.s[j]>=0)x.v[j]=(x.v[j]-cs[j][(int)x.s[j]]+h)%h;
  for(int a=2;a<r;a++){int z=N[a].v[0];for(int j=0;j<K;j++)if(N[a].s[j]>=0)N[a].v[j]=(N[a].v[j]-z+h)%h;}
  // residual: entries (x;j>=1) += A[x.s[0]] + B[N0-side of (j,side)]
  int s0=N[0].s[1]; (void)s0;
  auto cl=[&](const Row&x,int j){return N[0].s[j]==x.s[j]?0:1;};
  auto first=[&](int t,int s){for(int a=2;a<r;a++)if(N[a].s[0]==t)for(int j=1;j<K;j++)if(N[a].s[j]>=0&&cl(N[a],j)==s)return (int)N[a].v[j];return 0;};
  int f00=first(0,0),f01=first(0,1),f10=first(1,0); // want A0+B0=-f00, A0+B1=-f01, A1+B0=-f10 ; A0=0
  int A[2],B[2];A[0]=0;B[0]=-f00;B[1]=-f01;A[1]=-f10-B[0];
  for(int a=2;a<r;a++)for(int j=1;j<K;j++)if(N[a].s[j]>=0)N[a].v[j]=((N[a].v[j]+A[(int)N[a].s[0]]+B[cl(N[a],j)])%h+3*h)%h;}
typedef vector<signed char> Key;
Key key(const Net&N){Key z;for(auto&x:N){for(int j=0;j<K;j++){z.push_back(x.s[j]);z.push_back(x.s[j]<0?0:x.v[j]);}}return z;}
Net unkey(const Key&z){Net N(z.size()/(2*K));for(size_t a=0;a<N.size();a++){N[a].cls=a/2;memset(N[a].s,-1,16);memset(N[a].v,0,16);for(int j=0;j<K;j++){N[a].s[j]=z[2*K*a+2*j];N[a].v[j]=z[2*K*a+2*j+1];}}return N;}
Net mult(Net N,int m){for(auto&x:N)for(int j=0;j<K;j++)x.v[j]=x.v[j]*m%h;return N;}
bool unit(int m){for(int q=2;q<=m;q++)if(h%q==0&&m%q==0)return false;return true;}
// apply automorphism sigma of P (with induced signs), extra global flip g
Net apply(const Net&N,const Mat&P,const VI&s,int e,int g){int r=P.size(),c=s[0];
  // norm(P,0)[i][j]=P[i][j]^P[0][j]^P[i][0] ; norm(P,c)[si][sj]=P[si][sj]^P[c][sj]^P[si][c]
  VI al(r),be(K);for(int j=0;j<K;j++)be[j]=(j==0?e:(P[0][j]^P[c][s[j]]))^g;
  for(int i=0;i<r;i++)al[i]=(i==0?0:(P[i][0]^P[s[i]][c]^e))^g;
  Net R(N.size());for(int i=0;i<r;i++)for(int t=0;t<2;t++){const Row&x=N[2*i+t];Row y;y.cls=s[i];memset(y.s,-1,16);memset(y.v,0,16);
    for(int j=0;j<K;j++)if(x.s[j]>=0){y.s[s[j]]=x.s[j]^be[j];y.v[s[j]]=x.v[j];}
    R[2*s[i]+(t^al[i])]=y;}
  return R;}
void check(const Net&N,const Mat&P){for(size_t a=0;a<N.size();a++){int i=a/2,t=a&1;for(int j=0;j<K;j++)if(N[a].s[j]!=(j==i?-1:(P[i][j]^t))){puts("BUG pattern");exit(1);}
  for(size_t b=0;b<a;b++)if(b/2!=a/2&&!compat(N[a],N[b])){puts("BUG incompat");exit(1);}}}
// ---------- extension by one class c (c = column class not yet used) ----------
vector<Row> extRows(const Net&N,int c){vector<Row> out;Row x;x.cls=c;memset(x.s,-1,16);memset(x.v,0,16);int R=N.size();
  function<void(int,vector<int>&)>rec=[&](int j,vector<int>&m){if(j==K){for(int q:m)if(q!=(1<<h)-1)return;out.push_back(x);return;}
    if(j==c){rec(j+1,m);return;}
    bool fst=(j==(c==0?1:0));
    for(int s=0;s<2;s++)for(int v=0;v<(fst?1:h);v++){vector<int> q=m;bool ok=true;
      for(int a=0;a<R&&ok;a++)if(N[a].s[j]==s){int d=(v-N[a].v[j]+h)%h;if(q[a]>>d&1)ok=false;q[a]|=1<<d;}
      if(!ok)continue;x.s[j]=s;x.v[j]=v;rec(j+1,q);x.s[j]=-1;x.v[j]=0;}};
  vector<int> m(R,0);rec(0,m);return out;}
vector<pair<Row,Row>> ext(const Net&N,int c){auto E=extRows(N,c);vector<pair<Row,Row>> o;
  for(auto&x:E)if(x.s[c==0?1:0]==0)for(auto&y:E){bool ok=true;for(int j=0;j<K;j++)if(j!=c&&x.s[j]==y.s[j])ok=false;if(ok)o.push_back({x,y});}return o;}
// ---------- invariants ----------
// points: 0=O, 1+h*(2j+s)+v ; lines of the net
vector<VI> lines(const Net&N,int c0,int c1){vector<VI> L;(void)c1;
  for(size_t a=0;a<N.size();a++){int i=N[a].cls;if(c0>>i&1){if(a%2==0){VI l={0};for(int q=0;q<2*h;q++)l.push_back(1+h*2*i+q);L.push_back(l);}
    for(int g=0;g<h;g++){VI l;for(int j=0;j<K;j++)if(N[a].s[j]>=0)l.push_back(1+h*(2*j+N[a].s[j])+(N[a].v[j]+g)%h);L.push_back(l);}}}
  return L;}
int rankp(const vector<VI>&L,int cols,int p){vector<VI> A;for(auto&l:L){VI r(cols,0);for(int x:l)r[x]=1;A.push_back(r);}int rk=0;
  for(int c=0;c<cols&&rk<(int)A.size();c++){int q=-1;for(size_t i=rk;i<A.size();i++)if(A[i][c]){q=i;break;}if(q<0)continue;swap(A[q],A[rk]);
    int iv=1;while(iv*A[rk][c]%p!=1)iv++;for(int&z:A[rk])z=z*iv%p;
    for(size_t i=rk+1;i<A.size();i++)if(A[i][c]){int f=A[i][c];for(int z=c;z<cols;z++)A[i][z]=((A[i][z]-f*A[rk][z])%p+p)%p;}rk++;}
  return rk;}
int charp;
int V0(const Net&N,int mask){int kk=__builtin_popcount(mask);auto L=lines(N,mask,0);return n*kk-(kk-1)-rankp(L,n*n,charp);}
long transversals(const Net&N){ // n-sets meeting every net line once
  auto L=lines(N,(1<<K)-1,0);vector<VI> on(n*n);for(size_t i=0;i<L.size();i++)for(int x:L[i])on[x].push_back(i);
  vector<char> hit(L.size(),0);long cnt=0;
  function<void(int)>rec=[&](int d){if(d==n){cnt++;return;}int bl=-1,bc=1e9;
    for(size_t i=0;i<L.size();i++)if(!hit[i]){int c=0;for(int x:L[i]){bool ok=true;for(int z:on[x])if(hit[z]){ok=false;break;}c+=ok;}if(c<bc){bc=c;bl=i;if(!c)return;}}
    for(int x:L[bl]){bool ok=true;for(int z:on[x])if(hit[z]){ok=false;break;}if(!ok)continue;for(int z:on[x])hit[z]=1;rec(d+1);for(int z:on[x])hit[z]=0;}};
  rec(0);return cnt;}
int main(int ac,char**av){n=atoi(av[1]);k=atoi(av[2]);K=n+1;h=(n-1)/2;charp=n==9?3:n;FILE*fo=ac>3?fopen(av[3],"w"):0;
  auto Q=quotients(k);long totG=0;int totI=0;
  for(size_t qi=0;qi<Q.size();qi++){Mat P=norm(Q[qi],0);clock_t t0=clock();nodes=0;long raw=0;set<Key> S;
    lifts(P,[&](const Net&N){raw++;for(int m=1;m<h;m++)if(unit(m)){Net X=mult(N,m);gauge(X);S.insert(key(X));}if(h==1){Net X=N;gauge(X);S.insert(key(X));}});
    vector<pair<VI,int>> au;isos(P,P,[&](const VI&s,int e){au.push_back({s,e});return false;});
    // orbits under Aut(P) x flip x multipliers
    set<Key> left=S;vector<Net> reps;VI osz;
    while(!left.empty()){Key z=*left.begin();vector<Key> st={z};left.erase(z);int c=0;reps.push_back(unkey(z));
      while(!st.empty()){Net N=unkey(st.back());st.pop_back();c++;
        for(auto&s:au)for(int g=0;g<2;g++)for(int m=1;m<max(h,2);m++)if(unit(m)||h==1){Net X=mult(apply(N,P,s.first,s.second,g),m);gauge(X);Key y=key(X);
          if(!S.count(y)){puts("BUG: orbit leaves solution set");check(X,P);exit(1);}
          if(left.erase(y))st.push_back(y);}
      }osz.push_back(c);}
    printf("P#%d |Aut P|=%d(perm)x2 nodes=%ld raw=%ld gaugeclasses=%ld isoclasses=%d  %.1fs\n",(int)qi,(int)au.size(),nodes,raw,(long)S.size(),(int)reps.size(),(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);
    totG+=S.size();totI+=reps.size();
    for(size_t u=0;u<reps.size();u++){Net&N=reps[u];check(N,P);
      printf("  net#%d.%d orbit=%d",(int)qi,(int)u,osz[u]);
      if(k<=8||k==K)for(int a=3;a<=min(k,8);a++){map<int,int> m;for(int b=0;b<(1<<k);b++)if(__builtin_popcount(b)==a)m[V0(N,b)]++;printf(" V0[%d]:",a);for(auto&e:m)printf(" %dx%d",e.first,e.second);if(k==K&&a==3)break;}
      if(k==K)printf(" rank=%d",rankp(lines(N,(1<<K)-1,0),n*n,charp));
      if(k>=5&&k<K)printf(" transversals=%ld",transversals(N));
      if(k<K){printf(" ext:");for(int c=k;c<K;c++)printf(" %d",(int)ext(N,c).size());
        // deep extension: max number of classes reachable, number of completions
        int best=k;long full=0;function<void(Net&,int)>go=[&](Net&M,int from){best=max(best,(int)M.size()/2);if((int)M.size()/2==K){full++;return;}
          // full search over subsets in increasing class order
          for(int c=from;c<K;c++)for(auto&pr:ext(M,c)){M.push_back(pr.first);M.push_back(pr.second);go(M,c+1);M.pop_back();M.pop_back();}};
        Net M=N;go(M,k);printf(" maxclasses=%d completions=%ld",best,full);}
      puts("");fflush(stdout);
      if(fo){fprintf(fo,"%d %d\n",(int)qi,(int)u);for(auto&x:N){for(int j=0;j<K;j++)fprintf(fo,"%d ",x.s[j]<0?-1:h*x.s[j]+x.v[j]);fprintf(fo,"\n");}}
    }}
  printf("TOTAL n=%d k=%d quotients=%d gaugeclasses=%ld isoclasses=%d  cpu %.1fs\n",n,k,(int)Q.size(),totG,totI,(double)clock()/CLOCKS_PER_SEC);
  if(fo)fclose(fo);}
