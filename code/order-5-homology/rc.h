// recheck: common tools. A net is a list of points, each a vector of k labels in 0..n-1.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <array>
#include <string>
#include <algorithm>
#include <functional>
using namespace std; typedef vector<vector<int>> VV; typedef unsigned u32;
static bool isnet(const VV&P,int n,int k){ if((int)P.size()!=n*n)return false;
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){vector<char>s(n*n,0);for(auto&p:P){int q=p[i]*n+p[j];if(s[q])return false;s[q]=1;}}return true;}
// rank mod p of the point x line matrix restricted to classes K
static int rankp(const VV&P,int n,const vector<int>&K,int p){ int w=n*K.size(); vector<vector<int>> bas(w); int r=0;
  vector<int> v(w); auto inv=[&](int a){for(int b=1;b<p;b++)if(a*b%p==1)return b;return 0;};
  for(auto&q:P){fill(v.begin(),v.end(),0);for(size_t i=0;i<K.size();i++)v[i*n+q[K[i]]]=1;
    for(int c=0;c<w;c++)if(v[c]){ if(bas[c].empty()){int t=inv(v[c]);for(int d=c;d<w;d++)v[d]=v[d]*t%p;bas[c]=v;r++;break;}
      int t=p-v[c];auto&b=bas[c];for(int d=c;d<w;d++)v[d]=(v[d]+t*b[d])%p;}}
  return r;}
static int V0(const VV&P,int n,const vector<int>&K,int p){int k=K.size();return n*k-(k-1)-rankp(P,n,K,p);}
static void subsets(int k,int t,function<void(const vector<int>&)>f){for(int m=0;m<1<<k;m++)if(__builtin_popcount(m)==t){vector<int>K;for(int i=0;i<k;i++)if(m>>i&1)K.push_back(i);f(K);}}
// all common transversals (sets of n points); callback gets indices of points
static long transv(const VV&P,int n,int k,vector<vector<int>>*out=nullptr){
  vector<vector<int>> on(n);for(int i=0;i<(int)P.size();i++)on[P[i][0]].push_back(i);
  vector<unsigned long long>m(P.size(),0);for(size_t i=0;i<P.size();i++)for(int c=1;c<k;c++)m[i]|=1ULL<<((c-1)*n+P[i][c]);
  if((k-1)*n>64){fprintf(stderr,"mask\n");exit(1);}
  long cnt=0;vector<int>cur;
  function<void(int,unsigned long long)> rec=[&](int left,unsigned long long used){ if(!left){cnt++;if(out)out->push_back(cur);return;}
    int best=-1,bc=99;for(int i=0;i<n;i++)if(left>>i&1){int c=0;for(int q:on[i])if(!(m[q]&used))c++;if(c<bc){bc=c;best=i;if(!c)return;}}
    for(int q:on[best])if(!(m[q]&used)){cur.push_back(q);rec(left&~(1<<best),used|m[q]);cur.pop_back();}};
  rec((1<<n)-1,0);return cnt;}
// number of partitions of the point set into transversals
static long parclasses(const VV&P,int n,const vector<vector<int>>&T){ int N=P.size();vector<vector<int>>at(N);for(size_t t=0;t<T.size();t++)for(int q:T[t])at[q].push_back(t);
  vector<char>u(N,0);long c=0;function<void()>rec=[&](){int b=-1,bc=1<<30;for(int q=0;q<N;q++)if(!u[q]){int x=0;for(int t:at[q]){bool ok=true;for(int z:T[t])if(u[z]){ok=false;break;}x+=ok;}if(x<bc){bc=x;b=q;if(!x)return;}}
    if(b<0){c++;return;}for(int t:at[b]){bool ok=true;for(int z:T[t])if(u[z]){ok=false;break;}if(!ok)continue;for(int z:T[t])u[z]=1;rec();for(int z:T[t])u[z]=0;}};rec();return c;}
