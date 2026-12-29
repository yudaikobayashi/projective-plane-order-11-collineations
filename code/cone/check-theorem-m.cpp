// Check of the statements of Theorem M and its lemmas on all cone nets (the column enumerator is that of cone-nets.cpp, the rest is new)
#define main cone_main
#include "cone-nets.cpp"
#undef main
typedef vector<vector<int>> M;
int P_,G_; vector<int> pw; int inv_(int a){int r=1,e=P_-2;a%=P_;while(e){if(e&1)r=r*a%P_;a=a*a%P_;e>>=1;}return r;}
int rk(M a){int r=0,h=a.size(),w=h?a[0].size():0;for(int c=0;c<w&&r<h;c++){int i=r;while(i<h&&!a[i][c])i++;if(i==h)continue;swap(a[i],a[r]);int t=inv_(a[r][c]);for(i=r+1;i<h;i++)if(a[i][c]){int f=a[i][c]*t%P_;for(int d=c;d<w;d++)a[i][d]=(a[i][d]+(P_-f)*a[r][d])%P_;}r++;}return r;}
int gcd_(int a,int b){return b?gcd_(b,a%b):a;}
M W(const vector<Col>&C,int j){M a(R,vector<int>(C.size()));for(int s=0;s<R;s++)for(size_t c=0;c<C.size();c++)a[s][c]=C[c][s]==m?0:pw[((long)C[c][s]*j)%m];return a;}
// is the code spanned by the rows of g MDS (every d columns independent, d=rank)?
bool mds(const M&g0){M g=g0;int d=rk(g);int w=g[0].size();bool ok=true;vector<int>S;
 function<void(int)>rec=[&](int i){if(!ok)return;if((int)S.size()==d){M b;for(auto&r:g){vector<int>v;for(int c:S)v.push_back(r[c]);b.push_back(v);}if(rk(b)<d)ok=false;return;}if(w-i<d-(int)S.size())return;S.push_back(i);rec(i+1);S.pop_back();rec(i+1);};rec(0);return ok;}
M tr(const M&a){M b(a[0].size(),vector<int>(a.size()));for(size_t i=0;i<a.size();i++)for(size_t j=0;j<a[0].size();j++)b[j][i]=a[i][j];return b;}
map<string,long> cnt;
void check(const vector<Col>&C){int k=C.size();string kk="k="+to_string(k)+" ";cnt[kk+"nets"]++;
 VV P=points(C);if(!isnet(P,n,k))cnt[kk+"NOTNET"]++;vector<int>K;for(int i=0;i<k;i++)K.push_back(i);
 vector<int>rho(m),nu(m);int sum=0;string s;for(int j=1;j<m;j++){rho[j]=rk(W(C,j));nu[j]=k-rho[j];sum+=nu[j];s+=to_string(nu[j]);}
 int v=V0(P,n,K,P_);if(v!=sum+(k==R))cnt[kk+"V0 MISMATCH"]++; // +1 for all p+1 classes (weight 0)
 for(int j=1;j<m;j++)if(nu[j]+nu[m-j]<2*k-R)cnt[kk+"WALL VIOLATION"]++;
 if(k==R){for(int j=1;j<m;j++)if(rho[j]+rho[m-j]!=R)cnt[kk+"DUAL VIOLATION"]++;}
 // skew normalisation on zero rows
 vector<int>z(k);for(int c=0;c<k;c++)for(int r=0;r<R;r++)if(C[c][r]==m)z[c]=r;
 M a=W(C,1);M b(k,vector<int>(k));for(int i=0;i<k;i++)for(int c=0;c<k;c++){int be=c==0?1:(P_-a[z[c]][0]*inv_(a[z[0]][c])%P_)%P_;b[i][c]=a[z[i]][c]*be%P_;}
 for(int i=0;i<k;i++)for(int c=0;c<k;c++)if((b[i][c]+b[c][i])%P_)cnt[kk+"SKEW VIOLATION"]++;
 for(int j=1;j<m;j+=2){M w=W(C,j),q;for(int i=0;i<k;i++)q.push_back(w[z[i]]);if(rk(q)&1)cnt[kk+"ODD RANK"]++;}
 int des=(k-1)*(k-2)/2;bool D=v==des+(k==R?0:0);if(k==R)D=true; // Desarguesian value of V0: sum max(0,k-1-j)
 cnt[kk+(D?"Desarg-type":"non-Desarg")+" nu="+s]++;
 for(int j=1;j<m;j++)if(gcd_(j,m)==1){M w=W(C,j);string t=kk+(D?"Desarg-type":"non-Desarg");
  if(mds(tr(w)))cnt[t+" Col_j MDS length p+1, rank "+to_string(rho[j])]++;
  if(rho[j]<k&&mds(w))cnt[t+" R_j|K MDS with rank "+to_string(rho[j])+"<k"]++;}
}
int main(int ac,char**av){P_=atoi(av[1]);string gs="Z"+to_string(P_-1);group(gs);for(G_=2;;G_++){int x=1,o=0;do{x=x*G_%P_;o++;}while(x!=1);if(o==P_-1)break;}pw.assign(m,1);for(int i=1;i<m;i++)pw[i]=pw[i-1]*G_%P_;
 // Desargues plane: a_s(m)=L_s(m), points (x,y): det
 {vector<Col>C;vector<array<int,2>>pt;pt.push_back({0,1});for(int t=0;t<P_;t++)pt.push_back({1,t});vector<int>lg(P_);for(int i=0;i<m;i++)lg[pw[i]]=i;
  for(auto&u:pt){Col c;for(auto&w:pt){int d=((u[0]*w[1]-u[1]*w[0])%P_+P_)%P_;c.push_back(d?lg[d]:m);}C.push_back(c);}
  check(C);printf("Desargues p=%d r_j:",P_);for(int j=1;j<m;j++)printf(" %d",rk(W(C,j)));
  bool perp=true;for(int j=1;j<m;j++){M x=W(C,j),y=W(C,m-j);for(int s=0;s<R;s++)for(int t=0;t<R;t++){int q=0;for(int c=0;c<R;c++)q+=x[s][c]*y[t][c];if(q%P_)perp=false;}}printf("  R_j perp R_-j: %d",perp);
  bool ok=true;srand(1);for(int it=0;it<300;it++){vector<Col>K,Kc;for(auto&c:C)(rand()&1?K:Kc).push_back(c);if(K.empty()||Kc.empty())continue;for(int j=1;j<m;j++)if((int)K.size()-rk(W(K,j))-((int)Kc.size()-rk(W(Kc,m-j)))!=(int)K.size()-rk(W(C,j)))ok=false;}printf("  nu_j(K)-nu_-j(K^c)=|K|-r_j: %d\n",ok);}
 if(ac>2&&atoi(av[2])){Col c1(R,0),c2(R);c1[0]=m;c2[0]=0;c2[1]=m;for(int s=0;s<m;s++)c2[2+s]=s;vector<Col>C3;columns({c1,c2},2,[&](const Col&c){C3.push_back(c);});
  for(auto&c3:C3){check({c1,c2,c3});columns({c1,c2,c3},2,[&](const Col&c4){vector<Col>C={c1,c2,c3,c4};check(C);vector<Col>E;columns(C,2,[&](const Col&c){E.push_back(c);});columns(C,0,[&](const Col&c){if(c[2]==m)E.push_back(c);});
   vector<int>cl;function<void(int)>rec=[&](int a){for(int i=a;i<(int)E.size();i++){bool g=true;for(int q:cl)g=g&&compat(E[q],E[i]);if(!g)continue;cl.push_back(i);vector<Col>H=C;for(int q:cl)H.push_back(E[q]);if(H.size()<=6||(int)H.size()==R)check(H);if(H.size()<6||P_<11)rec(i+1);cl.pop_back();}};rec(0);});}}
 for(auto&x:cnt)printf("%s : %ld\n",x.first.c_str(),x.second);puts("DONE");}
