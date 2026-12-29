// Control (iii): order 9, H = Z_2. Each class has 4 point orbits (+ sign) => a point of class j >= 1 has code = 2*orbit + sign (0..7).
// Row r of class 0: (r,0) in all classes. Row t of class i >= 1: (t,0) in class 0, a bijection of the codes in the other 8 classes.
// Check of the count: the predicted value of sum(orbit*completions) is 1288 = 24 (Desarguesian) + 152 + 152 (Hall, dual Hall) + 960 (Hughes)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <set>
#include <map>
#include <array>
#include <algorithm>
#include <functional>
#include <bitset>
#include <ctime>
using namespace std;typedef array<signed char,10> Row; // code per class (own class -1)
typedef array<signed char,24> Cfg; // rows1..3 of class 1 on classes 2..9, sorted, entry at col0 even
Cfg canon(array<array<int,8>,3> R){for(auto&r:R)if(r[0]&1)for(int&x:r)x^=1;sort(R.begin(),R.end());Cfg z;for(int i=0;i<24;i++)z[i]=R[i/8][i%8];return z;}
bool compat(const Row&a,const Row&b){int m[4]={0,0,0,0};int tot=0;for(int j=0;j<10;j++)if(a[j]>=0&&b[j]>=0&&(a[j]>>1)==(b[j]>>1)){int d=(a[j]^b[j])&1;if(tot>>d&1)return false;tot|=1<<d;}(void)m;return tot==3;}
bool disj(const Row&a,const Row&b){for(int j=0;j<10;j++)if(a[j]>=0&&(a[j]>>1)==(b[j]>>1))return false;return true;}
struct Inv{int rk;map<int,int>p,l;long f;};
Inv invar(const vector<Row>&N){ // N: 40 rows, class = idx/4. projective plane: O=0, pts 1+8j+code, infinity 81+j
  vector<vector<int>> L;for(int c=0;c<10;c++){vector<int> l={0,81+c};for(int q=0;q<8;q++)l.push_back(1+8*c+q);L.push_back(l);}
  for(int a=0;a<40;a++)for(int g=0;g<2;g++){vector<int> l={81+a/4};for(int j=0;j<10;j++)if(N[a][j]>=0)l.push_back(1+8*j+(N[a][j]^g));L.push_back(l);}
  {vector<int>l;for(int j=0;j<10;j++)l.push_back(81+j);L.push_back(l);}
  static int J[91][91];memset(J,-1,sizeof J);static bool I[91][91];memset(I,0,sizeof I);
  if(L.size()!=91){puts("BUG");exit(1);}
  for(int i=0;i<91;i++){if(L[i].size()!=10){puts("BUG size");exit(1);}for(int x:L[i]){I[x][i]=1;for(int y:L[i])if(x!=y){if(J[x][y]>=0){puts("BUG not plane");exit(1);}J[x][y]=i;}}}
  static int M[91][91];for(int a=0;a<91;a++)for(int b=0;b<91;b++)if(a!=b)for(int x:L[a])if(I[x][b])M[a][b]=x;
  vector<long> pc(91,0),lc(91,0);long f=0;
  for(int a=0;a<91;a++)for(int b=a+1;b<91;b++)for(int c=b+1;c<91;c++)if(!I[c][J[a][b]])for(int d=c+1;d<91;d++)if(!I[d][J[a][b]]&&!I[d][J[a][c]]&&!I[d][J[b][c]]){
    int x=M[J[a][b]][J[c][d]],y=M[J[a][c]][J[b][d]],z=M[J[a][d]][J[b][c]];if(I[z][J[x][y]]){f++;for(int q:{a,b,c,d,x,y,z})pc[q]++;for(int q:{J[a][b],J[c][d],J[a][c],J[b][d],J[a][d],J[b][c],J[x][y]})lc[q]++;}}
  Inv v;v.f=f/7;for(long q:pc)v.p[q/7]++;for(long q:lc)v.l[q/7]++;
  vector<vector<int>>A(91,vector<int>(91,0));for(int i=0;i<91;i++)for(int x:L[i])A[i][x]=1;int rk=0;
  for(int c=0;c<91;c++){int q=-1;for(int i=rk;i<91;i++)if(A[i][c]){q=i;break;}if(q<0)continue;swap(A[q],A[rk]);if(A[rk][c]==2)for(int&z:A[rk])z=z*2%3;for(int i=rk+1;i<91;i++)if(A[i][c]){int e=A[i][c];for(int z=0;z<91;z++)A[i][z]=(A[i][z]+(3-e)*A[rk][z])%3;}rk++;}
  v.rk=rk;return v;}
int main(int ac,char**av){int lo=ac>1?atoi(av[1]):0,hi=ac>2?atoi(av[2]):1<<30;
  // wreath group on codes
  vector<array<int,8>> W;int p[4]={0,1,2,3};do for(int e=0;e<16;e++){array<int,8>w;for(int x=0;x<8;x++)w[x]=2*p[x>>1]+((x&1)^(e>>(x>>1)&1));W.push_back(w);}while(next_permutation(p,p+4));
  vector<array<int,8>> Rr;{array<int,8>q;for(int i=0;i<8;i++)q[i]=i;do{bool ok=!(q[0]&1);for(int i=0;i<8&&ok;i++)if((q[i]>>1)==(i>>1))ok=false;if(ok)Rr.push_back(q);}while(next_permutation(q.begin(),q.end()));}
  auto dj=[&](const array<int,8>&a,const array<int,8>&b){for(int i=0;i<8;i++)if((a[i]>>1)==(b[i]>>1))return false;return true;};
  set<Cfg> S;for(size_t a=0;a<Rr.size();a++){vector<int> B;for(size_t b=a+1;b<Rr.size();b++)if(dj(Rr[a],Rr[b]))B.push_back(b);for(size_t x=0;x<B.size();x++)for(size_t y=x+1;y<B.size();y++)if(dj(Rr[B[x]],Rr[B[y]]))S.insert(canon({Rr[a],Rr[B[x]],Rr[B[y]]}));}
  size_t tot=S.size();vector<pair<Cfg,int>> T;
  while(!S.empty()){Cfg z=*S.begin();vector<array<int,8>> R(4);for(int i=0;i<8;i++){R[0][i]=i;for(int r=0;r<3;r++)R[r+1][i]=z[8*r+i];}int c=0;
    for(int b=0;b<4;b++)for(auto&w:W){array<array<int,8>,3>Q;int m=0;for(int r=0;r<4;r++)if(r!=b){for(int i=0;i<8;i++)Q[m][w[R[b][i]]]=w[R[r][i]];m++;}auto it=S.find(canon(Q));if(it!=S.end()){S.erase(it);c++;}}
    T.push_back({z,c});}
  printf("rows %d configs %d types %d  %.1fs\n",(int)Rr.size(),(int)tot,(int)T.size(),(double)clock()/CLOCKS_PER_SEC);fflush(stdout);
  map<string,long> mass;long grand=0;
  for(int ti=lo;ti<min(hi,(int)T.size());ti++){vector<Row> N(40);for(auto&r:N)r.fill(-1);
    for(int r=0;r<4;r++)for(int j=1;j<10;j++)N[r][j]=2*r;
    for(int r=0;r<4;r++){N[4+r][0]=2*r;for(int i=0;i<8;i++)N[4+r][2+i]=r?T[ti].first[8*(r-1)+i]:i;}
    vector<vector<Row>> C(40);size_t nc=0;
    for(int a=8;a<40;a++){Row x;x.fill(-1);x[0]=2*(a%4);int c=a/4;
      function<void(int,int,array<int,4>)>rec=[&](int j,int used,array<int,4>m){if(j==c)j++;if(j==10){for(int q:m)if(q!=3)return;C[a].push_back(x);return;}
        for(int v=0;v<8;v++)if(!(used>>v&1)){auto q=m;bool ok=true;for(int r=0;r<4&&ok;r++)if(N[4+r][j]>=0&&(N[4+r][j]>>1)==(v>>1)){int d=(v^N[4+r][j])&1;if(q[r]>>d&1)ok=false;q[r]|=1<<d;}
          if(!ok)continue;x[j]=v;rec(j+1,used|1<<v,q);x[j]=-1;}};
      array<int,4>m={0,0,0,0};m[a%4]=1;/* class0 common point, diff 0 with row a%4 of class1 */
      rec(1,0,m);nc+=C[a].size();}
    long comp=0;map<string,long> loc;long nodes=0;
    vector<int> open;for(int a=8;a<40;a++)open.push_back(a);
    function<void(vector<vector<Row>>&,vector<int>)>go=[&](vector<vector<Row>>&L,vector<int> op){nodes++;if(op.empty()){comp++;Inv v=invar(N);string s="rank "+to_string(v.rk)+" Fano "+to_string(v.f)+" pts";for(auto&e:v.p)s+=" "+to_string(e.first)+"x"+to_string(e.second);s+=" lines";for(auto&e:v.l)s+=" "+to_string(e.first)+"x"+to_string(e.second);loc[s]++;return;}
      int bi=0;for(size_t i=1;i<op.size();i++)if(L[op[i]].size()<L[op[bi]].size())bi=i;int a=op[bi];op.erase(op.begin()+bi);
      for(auto&x:L[a]){N[a]=x;vector<vector<Row>> M(40);bool ok=true;for(int b:op){for(auto&y:L[b])if(a/4==b/4?disj(x,y):compat(x,y))M[b].push_back(y);if(M[b].empty()){ok=false;break;}}if(ok)go(M,op);}};
    go(C,open);
    printf("T%d orbit=%d cand=%d nodes=%ld completions=%ld %.1fs\n",ti,T[ti].second,(int)nc,nodes,comp,(double)clock()/CLOCKS_PER_SEC);fflush(stdout);
    for(auto&e:loc){printf("   %s : %ld\n",e.first.c_str(),e.second);mass[e.first]+=e.second*T[ti].second;}grand+=comp*T[ti].second;}
  for(auto&e:mass)printf("MASS %s : %ld\n",e.first.c_str(),e.second);printf("GRAND %ld (theory 1288)\n",grand);}
