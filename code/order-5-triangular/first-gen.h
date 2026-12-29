// generic: points 0..n-1 with permutation sigma of prime order q; enumerate line orbits covering each pair orbit once
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct B{u64 a[3];B(){a[0]=a[1]=a[2]=0;}void s(int i){a[i>>6]|=1ull<<(i&63);}void r(int i){a[i>>6]&=~(1ull<<(i&63));}bool t(int i)const{return a[i>>6]>>(i&63)&1;}
 int c()const{return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2]);}
 B operator&(const B&o)const{B x;for(int i=0;i<3;i++)x.a[i]=a[i]&o.a[i];return x;}B operator|(const B&o)const{B x;for(int i=0;i<3;i++)x.a[i]=a[i]|o.a[i];return x;}
 B an(const B&o)const{B x;for(int i=0;i<3;i++)x.a[i]=a[i]&~o.a[i];return x;}bool z()const{return !(a[0]|a[1]|a[2]);}};
#define FORB(b,i) for(int _w=0;_w<3;_w++)for(u64 _m=(b).a[_w];_m;_m&=_m-1)if(int i=_w*64+__builtin_ctzll(_m);1)
struct G{int n,q,k;vector<int> sg;int po[133][133];int npo;vector<char> bad; // bad: pair orbit shorter than q (both fixed) 
 vector<array<B,133>> nb; // nb[o][m]
 vector<B> known; B cov[133]; vector<char> pc; // pair orbit covered
 void init(int n_,int q_,int k_,vector<int> s){n=n_;q=q_;k=k_;sg=s;npo=0;memset(po,-1,sizeof po);nb.clear();bad.clear();
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(po[i][j]<0){int a=i,b=j,c=0;nb.push_back({});do{if(po[a][b]<0){po[a][b]=po[b][a]=npo;nb[npo][a].s(b);nb[npo][b].s(a);c++;}a=sg[a];b=sg[b];}while(!((a==i&&b==j)));bad.push_back(c<q);npo++;}
  mkrot();reset();}
 void reset(){known.clear();for(int i=0;i<n;i++)cov[i]=B();pc.assign(npo,0);}
 // add line orbit; returns false if conflict. Fixed lines: fixedline=true
 bool add(const vector<int>&L,bool fixedline=false){set<int> S;for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++){int o=po[L[i]][L[j]];if(pc[o])return false;if(!S.insert(o).second&&!fixedline)return false;if(bad[o]&&!fixedline)return false;}
  for(int o:S){pc[o]=1;for(int m=0;m<n;m++)cov[m]=cov[m]|nb[o][m];}
  vector<int> M=L;for(int t=0;t<(fixedline?1:q);t++){B b;for(int x:M)b.s(x);known.push_back(b);for(int&x:M)x=sg[x];}return true;}
 // enumerate candidate lines
 vector<vector<int>> out; long long nodes,limit; int st[16]; int us[80]; int rot[7][133]; // rot[d][x]=sigma^d x
 int df[133][133]; // same-orbit difference class (1..(q-1)/2), 0 otherwise
 void mkrot(){memset(df,0,sizeof df);memset(orb,-1,sizeof orb);need=0;for(int z=0;z<20;z++)if(z*(z-1)<=q-1)mxs=z;for(int x=0;x<n;x++){int y=x;do{if(orb[y]<0)orb[y]=x;y=sg[y];}while(y!=x);for(int d=1;d<=(q-1)/2;d++){y=sg[y];if(y!=x)df[x][y]=df[y][x]=d;}}}
 int need,mxs; B forb; int orb[133];
 void rec(int d,int nu,B M,B av){nodes++;if(limit&&nodes>limit)return;
  if(d==k){for(auto&b:known)if((b&M).z())return;if(need){unsigned u=0;for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(df[st[i]][st[j]])u|=1u<<df[st[i]][st[j]];if(__builtin_popcount(u)<need)return;}out.push_back(vector<int>(st,st+k));return;}
  if(need){int c=0,mo=0;for(int i=0;i<d;i++){for(int j=0;j<i;j++)c+=df[st[i]][st[j]]>0;}
   // upper bound: put the r remaining points one by one on the currently fullest orbits
   int r=k-d,ex=need-c;if(ex<0)return;if(ex>0){int cnt[133]={0},m=0;for(int i=0;i<d;i++){int o=orb[st[i]];m=max(m,++cnt[o]);}int g=0;for(int t=0;t<r;t++)g+=min(m+t,mxs-1);if(g<ex)return;}}
  int best=1e9;B bb;bool any=false;for(auto&b:known)if((b&M).z()){B c=b&av;int x=c.c();if(!x)return;if(x<best){best=x;bb=c;any=true;if(x==1)break;}}
  if(!any){if(av.c()<k-d)return;bb=av;}
  FORB(bb,p){int nn=nu;bool ok=true;for(int i=0;i<d&&ok;i++){int o=po[p][st[i]];if(bad[o])ok=false;for(int j=nu;j<nn&&ok;j++)if(us[j]==o)ok=false;us[nn++]=o;}
   if(ok){B a=av.an(cov[p]);a.r(p);for(int i=0;i<d;i++)for(int j=nu;j<nn;j++)a=a.an(nb[us[j]][st[i]]);for(int j=0;j<nn;j++)a=a.an(nb[us[j]][p]);
    st[d]=p;B M2=M;M2.s(p);rec(d+1,nn,M2,a);}
   av.r(p);}
 }
 void cands(vector<int> pre,long long lim=0){out.clear();nodes=0;limit=lim;B av;for(int i=0;i<n;i++)av.s(i);B M;av=av.an(forb);int nu=0;int d=0;for(int p:pre){for(int i=0;i<d;i++)us[nu++]=po[p][st[i]];av=av.an(cov[p]);av.r(p);st[d++]=p;M.s(p);
   }for(int i=0;i<d;i++)for(int j=0;j<nu;j++)av=av.an(nb[us[j]][st[i]]);rec(d,nu,M,av);}
 // completion: exact cover of uncovered pair orbits by candidate line orbits
 vector<vector<int>> cp; vector<vector<int>> byo; long long sols,cn; int maxd; vector<int> cur; vector<vector<int>> firstsol; int fixedOrb;
 long long cnlim=getenv("CNLIM")?atoll(getenv("CNLIM")):0; vector<long long> lev=vector<long long>(40,0);
 void comp(vector<char>&cv,vector<char>&al,int d){cn++;if(cnlim&&cn>cnlim)return;lev[d]++;maxd=max(maxd,d);int bo=-1,bc=1e9;for(int o=0;o<npo;o++)if(!cv[o]&&!bad[o]){int c=0;for(int i:byo[o])if(al[i])if(++c>=bc)break;if(c<bc){bc=c;bo=o;if(!c)return;}}
  if(cnlim&&d==0)fprintf(stderr,"top branch %d\n",bc);if(bo<0){sols++;if(firstsol.size()<50)firstsol.push_back(cur);return;}
  for(int i:byo[bo])if(al[i]){vector<char> c2=cv,a2=al;for(int o:cp[i]){c2[o]=1;for(int j:byo[o])a2[j]=0;}cur.push_back(i);comp(c2,a2,d+1);cur.pop_back();}}
 void complete(vector<vector<int>>&C){cp.clear();byo.assign(npo,{});for(size_t i=0;i<C.size();i++){vector<int> v;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){int o=po[C[i][a]][C[i][b]];v.push_back(o);byo[o].push_back(i);}cp.push_back(v);}
  sols=cn=0;maxd=0;cur.clear();firstsol.clear();vector<char> cv=pc,al(C.size(),1);comp(cv,al,0);}
 vector<int> canon(const vector<int>&L){vector<int> b,M=L;for(int t=0;t<q;t++){for(int&x:M)x=sg[x];vector<int> s=M;sort(s.begin(),s.end());if(b.empty()||s<b)b=s;}return b;}
 void dedup(){set<vector<int>> S;for(auto&L:out)S.insert(canon(L));out.assign(S.begin(),S.end());}
 // full incidence for a solution; returns lines
 vector<vector<int>> lines(vector<vector<int>> base,vector<vector<int>>&C,vector<int>&sol){for(int i:sol){auto M=C[i];for(int t=0;t<q;t++){auto s=M;sort(s.begin(),s.end());base.push_back(s);for(int&x:M)x=sg[x];}}return base;}

 // fast exact cover with filtered alive lists
 vector<vector<int>> cpo; long long fsols,fnodes,flim; vector<long long> flev; vector<vector<int>> fsol1; vector<int> fcur; double ft0;
 void frec(vector<int>&alive,vector<u64>&cv,int d){fnodes++;if(flim&&fnodes>flim)return;if((int)flev.size()<=d)flev.resize(d+1);flev[d]++;
  vector<int> cnt(npo,0);for(int i:alive)for(int o:cpo[i])cnt[o]++;int bo=-1,bc=INT_MAX;for(int o=0;o<npo;o++)if(!(cv[o>>6]>>(o&63)&1)&&!bad[o]){if(cnt[o]<bc){bc=cnt[o];bo=o;if(!bc)break;}}
  if(bo<0){fsols++;if(fsol1.size()<50)fsol1.push_back(fcur);return;}if(!bc)return;
  for(int i:alive){bool has=false;for(int o:cpo[i])if(o==bo){has=true;break;}if(!has)continue;
   vector<u64> c2=cv;for(int o:cpo[i])c2[o>>6]|=1ull<<(o&63);vector<int> a2;a2.reserve(alive.size()/4);
   for(int j:alive){bool ok=true;for(int o:cpo[j])if(c2[o>>6]>>(o&63)&1){ok=false;break;}if(ok)a2.push_back(j);}
   fcur.push_back(i);frec(a2,c2,d+1);fcur.pop_back();if(flim&&fnodes>flim)return;}}
 void fcomplete(vector<vector<int>>&C,long long lim=0){cpo.clear();for(auto&L:C){vector<int> v;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)v.push_back(po[L[a]][L[b]]);cpo.push_back(v);}
  vector<u64> cv((npo+63)/64,0);for(int o=0;o<npo;o++)if(pc[o])cv[o>>6]|=1ull<<(o&63);vector<int> al;for(size_t i=0;i<C.size();i++){bool ok=true;for(int o:cpo[i])if(pc[o]){ok=false;break;}if(ok)al.push_back(i);}
  fsols=fnodes=0;flim=lim;flev.clear();fsol1.clear();fcur.clear();frec(al,cv,0);}

 // Knuth estimator over the fcomplete tree
 double knuth(vector<vector<int>>&C,int R,mt19937_64&rng,double&leafest,vector<double>&levest){cpo.clear();for(auto&L:C){vector<int> v;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)v.push_back(po[L[a]][L[b]]);cpo.push_back(v);}
  vector<u64> cv0((npo+63)/64,0);for(int o=0;o<npo;o++)if(pc[o])cv0[o>>6]|=1ull<<(o&63);vector<int> al0;for(size_t i=0;i<C.size();i++){bool ok=true;for(int o:cpo[i])if(pc[o]){ok=false;break;}if(ok)al0.push_back(i);}
  double tot=0;leafest=0;levest.assign(40,0);for(int r=0;r<R;r++){vector<int> alive=al0;vector<u64> cv=cv0;double w=1;int d=0;
   while(true){tot+=w;levest[d]+=w;vector<int> cnt(npo,0);for(int i:alive)for(int o:cpo[i])cnt[o]++;int bo=-1,bc=INT_MAX;for(int o=0;o<npo;o++)if(!(cv[o>>6]>>(o&63)&1)&&!bad[o]){if(cnt[o]<bc){bc=cnt[o];bo=o;if(!bc)break;}}
    if(bo<0){leafest+=w;break;}if(!bc)break;vector<int> ch;for(int i:alive)for(int o:cpo[i])if(o==bo){ch.push_back(i);break;}
    int i=ch[rng()%ch.size()];w*=ch.size();for(int o:cpo[i])cv[o>>6]|=1ull<<(o&63);vector<int> a2;for(int j:alive){bool ok=true;for(int o:cpo[j])if(cv[o>>6]>>(o&63)&1){ok=false;break;}if(ok)a2.push_back(j);}alive.swap(a2);d++;}}
  leafest/=R;for(auto&x:levest)x/=R;return tot/R;}
};
// Desargues test through random triangles: count failures
inline int desfail(const vector<vector<int>>&Ls,int n,int trials){vector<vector<int>> lt(n,vector<int>(n,-1));for(size_t l=0;l<Ls.size();l++)for(int a:Ls[l])for(int b:Ls[l])if(a!=b)lt[a][b]=l;
 vector<vector<char>> in(Ls.size(),vector<char>(n,0));for(size_t l=0;l<Ls.size();l++)for(int a:Ls[l])in[l][a]=1;
 auto meet=[&](int l,int m){for(int a:Ls[l])if(in[m][a])return a;return -1;};mt19937 r(5);int f=0,t=0;while(t<trials){int O=r()%n,a=r()%n,b=r()%n,c=r()%n;if(O==a||O==b||O==c||a==b||b==c||a==c)continue;int la=lt[O][a],lb=lt[O][b],lc=lt[O][c];if(la==lb||lb==lc||la==lc)continue;if(in[lt[a][b]][c])continue;int A=Ls[la][r()%Ls[la].size()],B2=Ls[lb][r()%Ls[lb].size()],C=Ls[lc][r()%Ls[lc].size()];if(A==O||A==a||B2==O||B2==b||C==O||C==c)continue;if(in[lt[A][B2]][C])continue;t++;
  int x=meet(lt[a][b],lt[A][B2]),y=meet(lt[b][c],lt[B2][C]),z=meet(lt[a][c],lt[A][C]);if(x!=y&&!in[lt[x][y]][z])f++;}return f;}
