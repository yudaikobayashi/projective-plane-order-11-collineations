// Planes of prime order p with a cyclic (O,l_inf)-homology group Z_{p-1}: full search by zero-ray order.
// Same normal form and column generator as cone-nets.cpp (copied). Desargues test: some twist of the label matrix has F_p-rank 2.
#include "rc.h"
#include <chrono>
int m,n,R; vector<vector<int>>mu;vector<int>iv; vector<vector<u32>> img;
typedef vector<int> Col;
void group(int k){m=k;mu.assign(m,vector<int>(m));for(int a=0;a<m;a++)for(int b=0;b<m;b++)mu[a][b]=(a+b)%k;
 iv.assign(m,0);for(int a=0;a<m;a++)iv[a]=(m-a)%m;
 n=m+1;R=n+1;img.assign(m,vector<u32>(1<<m,0));for(int g=0;g<m;g++)for(int q=0;q<1<<m;q++)for(int a=0;a<m;a++)if(q>>a&1)img[g][q]|=1u<<mu[g][a];}
long nodes=0;
void columns(const vector<Col>&C,int fix,const function<void(const Col&)>&cb){ int k=C.size();Col c(R,-1);vector<u32>un(k,(1u<<m)-1);
 u32 zr=0;for(auto&x:C)for(int r=0;r<R;r++)if(x[r]==m)zr|=1u<<r;
 function<void(u32,bool)>rec=[&](u32 left,bool zero){nodes++;if(!left){if(zero)cb(c);return;}
  int b=-1,bc=99;u32 bm=0;for(int r=0;r<R;r++)if(left>>r&1){u32 a=(1u<<m)-1;for(int j=0;j<k;j++)if(C[j][r]!=m)a&=img[C[j][r]][un[j]];if(!zero&&!(zr>>r&1))a|=1u<<m;int t=__builtin_popcount(a);if(t<bc){bc=t;b=r;bm=a;if(!t)return;}}
  for(u32 a=bm;a;a&=a-1){int x=__builtin_ctz(a);c[b]=x;if(x==m){rec(left&~(1u<<b),true);continue;}
   for(int j=0;j<k;j++)if(C[j][b]!=m)un[j]^=1u<<mu[iv[C[j][b]]][x];
   rec(left&~(1u<<b),zero);for(int j=0;j<k;j++)if(C[j][b]!=m)un[j]^=1u<<mu[iv[C[j][b]]][x];}};
 u32 all=(1u<<R)-1;if(fix>=0){c[fix]=0;for(int j=0;j<k;j++)if(C[j][fix]!=m)un[j]^=1u<<iv[C[j][fix]];all&=~(1u<<fix);}rec(all,false);}
bool compat(const Col&a,const Col&b){u32 u=0;for(int r=0;r<R;r++){if(a[r]==m&&b[r]==m)return false;if(a[r]==m||b[r]==m)continue;u32 t=1u<<mu[iv[a[r]]][b[r]];if(u&t)return false;u|=t;}return true;}
int p,g;long START=0,PER=1;chrono::steady_clock::time_point T0;
int rankp(vector<vector<int>>M){int r=0,rows=M.size(),cols=M[0].size();for(int c=0;c<cols&&r<rows;c++){int pv=-1;for(int i=r;i<rows;i++)if(M[i][c]){pv=i;break;}if(pv<0)continue;swap(M[r],M[pv]);int iv_=1;while(iv_*M[r][c]%p!=1)iv_++;for(int&x:M[r])x=x*iv_%p;for(int i=0;i<rows;i++)if(i!=r&&M[i][c]){int f=M[i][c];for(int d=0;d<cols;d++)M[i][d]=((M[i][d]-f*M[r][d])%p+p)%p;}r++;}return r;}
int gcd(int a,int b){return b?gcd(b,a%b):a;}
string desarg(const vector<Col>&D){ // ranks of twists
 string s; for(int e=1;e<m;e++)if(gcd(e,m)==1){vector<vector<int>>M(R,vector<int>(D.size()));for(int r=0;r<R;r++)for(size_t j=0;j<D.size();j++){int x=D[j][r];int v=1;if(x==m)v=0;else{for(int t=0;t<(e*x)%m;t++)v=v*g%p;}M[r][j]=v;}char b[16];sprintf(b,"%d",rankp(M));s+=s.empty()?b:string(",")+b;}return s;}
int main(int ac,char**av){ p=atoi(av[1]);group(p-1);setvbuf(stdout,0,_IONBF,0);
 for(g=2;g<p;g++){int o=1,x=g;while(x!=1){x=x*g%p;o++;}if(o==p-1)break;}
 auto t0=chrono::steady_clock::now();T0=t0;if(ac>2)START=atol(av[2]);if(ac>3)PER=atol(av[3]);
 Col c1(R,0),c2(R);c1[0]=m;c2[0]=0;c2[1]=m;for(int s=0;s<m;s++)c2[2+s]=s;
 // candidates by zero ray r=2..R-1, normalised: label 0 at ray 0
 vector<vector<Col>>L(R);
 columns({c1,c2},0,[&](const Col&c){for(int r=2;r<R;r++)if(c[r]==m){L[r].push_back(c);}});
 long tot=0;for(int r=2;r<R;r++)tot+=L[r].size();
 printf("p %d: columns compatible with the two normal columns: %ld (per zero ray %zu)\n",p,tot,L[2].size());
 vector<Col>cur={c1,c2};long planes=0;map<string,long>H;
 // DFS: pick ray with fewest remaining candidates
 function<void(vector<vector<int>>&)>rec=[&](vector<vector<int>>&cand){ // cand[r] indices into L[r], empty vector for done rays marked by size -1 via flag
  int best=-1;size_t bs=1e18;for(int r=2;r<R;r++){if(cand[r].size()==1&&cand[r][0]<0)continue;if(cand[r].size()<bs){bs=cand[r].size();best=r;}}
  if(best<0){planes++;string s=desarg(cur);if(!H[s]++){printf("plane twist-ranks %s:",s.c_str());for(int r=0;r<R;r++){printf(" (");for(size_t j=0;j<cur.size();j++)printf("%s%d",j?",":"",cur[j][r]);printf(")");}puts("");}return;}
  if(bs==0)return;
  bool top=cur.size()==2;long ti=-1;for(int i:cand[best]){ti++;if(top&&ti<START)continue;if(top&&ti%PER==0)printf(" top %ld / %zu planes %ld nodes %ld t %.0f\n",ti,cand[best].size(),planes,nodes,chrono::duration<double>(chrono::steady_clock::now()-T0).count());const Col&c=L[best][i];nodes++;
   vector<vector<int>>nc(R);bool dead=false;
   for(int r=2;r<R&&!dead;r++){if(r==best){nc[r]={-1};continue;}if(cand[r].size()==1&&cand[r][0]<0){nc[r]={-1};continue;}
     for(int j:cand[r])if(compat(c,L[r][j]))nc[r].push_back(j);if(nc[r].empty())dead=true;}
   if(dead)continue;cur.push_back(c);rec(nc);cur.pop_back();}};
 vector<vector<int>>cand(R);for(int r=2;r<R;r++)for(size_t i=0;i<L[r].size();i++)cand[r].push_back(i);
 cand[0]={-1};cand[1]={-1};
 rec(cand);
 double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 printf("planes (column sets, normal form): %ld  nodes %ld  time %.1f s\n",planes,nodes,sec);
 for(auto&x:H)printf("  twist-ranks %s : %ld\n",x.first.c_str(),x.second);puts("DONE");}
