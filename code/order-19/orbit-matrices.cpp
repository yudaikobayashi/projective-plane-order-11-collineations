// orbit-matrices.cpp - projective planes of order n with a collineation sigma of prime order q acting
// without fixed points (v = n^2+n+1 = q*m, m point orbits, m line orbits).
// Independent implementation (2026-12-29): orbit matrix first, then lift to a "difference family"
//   points (k,x), k<m, x in Z_q;  line orbit j represented by cells D_jk subset Z_q, |D_jk| = a_jk.
// Plane  <=>  for each k: the ordered differences inside D_jk (over all j) are Z_q\{0} exactly once;
//             for each k<l: the differences D_jl - D_jk (over all j) are Z_q exactly once.
// Orbit matrix A: row/col sums n+1, A^T A = A A^T = nI + qJ (necessary).
// Normalisation: support graph spanning tree cells contain 0 (row/column translations).
// Usage: orbit-matrices n q [outfile] [onlyA]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <set>
#include <string>
#include <ctime>
#include <cstring>
#include <climits>
#include <array>
using namespace std;
typedef uint32_t u32;
int n, q, m;
u32 FULL;
static inline u32 rotl(u32 x, int s){ s%=q; if(s<0) s+=q; if(!s) return x; return ((x<<s)|(x>>(q-s)))&FULL; }

// ---------- orbit matrices ----------
vector<vector<int>> vecs;
vector<vector<int>> rowsel;
set<vector<int>> canonset;
vector<vector<int>> canonlist;
vector<int> colsum, colsq; vector<vector<int>> colx;
vector<int> canonical(const vector<vector<int>>& A){
  vector<int> perm(m); for(int i=0;i<m;i++) perm[i]=i;
  vector<int> best;
  do{
    vector<vector<int>> cols(m, vector<int>(m));
    for(int c=0;c<m;c++) for(int r=0;r<m;r++) cols[c][r]=A[perm[r]][c];
    sort(cols.begin(), cols.end());
    vector<int> f; f.reserve(m*m);
    for(int r=0;r<m;r++) for(int c=0;c<m;c++) f.push_back(cols[c][r]);
    if(best.empty()||f<best) best=f;
  }while(next_permutation(perm.begin(),perm.end()));
  return best;
}
long rawcount=0;
void recA(int r, int start){
  if(r==m){
    for(int k=0;k<m;k++){ if(colsum[k]!=n+1||colsq[k]!=n+q) return; for(int l=k+1;l<m;l++) if(colx[k][l]!=q) return; }
    rawcount++;
    vector<int> c=canonical(rowsel);
    if(canonset.insert(c).second) canonlist.push_back(c);
    return;
  }
  for(int i=start;i<(int)vecs.size();i++){
    const vector<int>& v=vecs[i];
    bool ok=true;
    for(int s=0;s<r&&ok;s++){ int ip=0; for(int k=0;k<m;k++) ip+=v[k]*rowsel[s][k]; if(ip!=q) ok=false; }
    if(!ok) continue;
    for(int k=0;k<m&&ok;k++){ if(colsum[k]+v[k]>n+1||colsq[k]+v[k]*v[k]>n+q) ok=false; for(int l=k+1;l<m&&ok;l++) if(colx[k][l]+v[k]*v[l]>q) ok=false; }
    if(!ok) continue;
    for(int k=0;k<m;k++){ colsum[k]+=v[k]; colsq[k]+=v[k]*v[k]; for(int l=k+1;l<m;l++) colx[k][l]+=v[k]*v[l]; }
    rowsel.push_back(v);
    recA(r+1, i); // rows non-decreasing in index (multiset of rows) -- valid: any matrix has its rows sortable
    rowsel.pop_back();
    for(int k=0;k<m;k++){ colsum[k]-=v[k]; colsq[k]-=v[k]*v[k]; for(int l=k+1;l<m;l++) colx[k][l]-=v[k]*v[l]; }
  }
}
void genvecs(vector<int>& cur, int k, int sum, int sq){
  if(k==m){ if(sum==n+1&&sq==n+q) vecs.push_back(cur); return; }
  for(int a=0;a<=q && a*(a-1)<=q-1;a++){
    if(sum+a>n+1||sq+a*a>n+q) break;
    cur[k]=a; genvecs(cur,k+1,sum+a,sq+a*a);
  }
}

// ---------- lifting ----------
struct Sub{ u32 mask, dm; };
vector<Sub> subs[40][2]; // [size][contains0 required]
int A[40][40];
struct Cell{ int j,k,a; bool tree; };
vector<Cell> cells;
u32 D[40][40]; bool asg[40][40];
u32 usedW[40]; u32 usedC[40][40]; u32 usedRW[40]; u32 usedRC[40][40]; int DUAL=1;
long long nodes=0, sols=0; int KN=0; double kest=0, kprod=1; double klevel[200]; int kdepth=0;
FILE* fout=nullptr;
int Aidx;
static inline bool crossOK(u32 X, int ax, u32 Y, int ay, u32 used, u32& out){ // diffs y-x
  u32 r=0; int cnt=0;
  for(int x=0;x<q;x++) if(X>>x&1){ u32 t=rotl(Y,-x); if(r&t) return false; r|=t; cnt+=ay; }
  if(r&used) return false; out=r; return true;
}
bool candOK(const Cell& c, const Sub& s){
  if(s.dm & usedW[c.k]) return false;
  if(DUAL){ if(s.dm & usedRW[c.j]) return false;
    for(int i=0;i<m;i++){ if(i==c.j||!asg[i][c.k]) continue; u32 o;
      if(c.j<i){ if(!crossOK(D[i][c.k],A[i][c.k],s.mask,c.a,usedRC[c.j][i],o)) return false; }
      else { if(!crossOK(s.mask,c.a,D[i][c.k],A[i][c.k],usedRC[i][c.j],o)) return false; } } }
  for(int l=0;l<m;l++){ if(l==c.k||!asg[c.j][l]) continue;
    u32 o;
    if(c.k<l){ if(!crossOK(s.mask,c.a,D[c.j][l],A[c.j][l],usedC[c.k][l],o)) return false; }
    else { if(!crossOK(D[c.j][l],A[c.j][l],s.mask,c.a,usedC[l][c.k],o)) return false; }
  }
  return true;
}
void writeSol(){
  sols++;
  if(!fout) return;
  fprintf(fout,"A%d", Aidx);
  for(int j=0;j<m;j++){ fprintf(fout," |"); for(int k=0;k<m;k++){ fprintf(fout," "); if(!A[j][k]) fprintf(fout,"-"); else { bool first=true; for(int x=0;x<q;x++) if(D[j][k]>>x&1){ fprintf(fout,"%s%d",first?"":",",x); first=false; } } } }
  fprintf(fout,"\n"); fflush(fout);
}
// evaluate candidate s for cell c; if consistent, fill masks: crossC[l] (row partners), crossR[i] (column partners)
static u32 bufC[40], bufR[40];
bool evalCand(const Cell& c, const Sub& s){
  if(s.dm & (usedW[c.k]|usedRW[c.j])) return false;
  for(int l=0;l<m;l++){ bufC[l]=0; if(l==c.k||!asg[c.j][l]) continue;
    if(c.k<l){ if(!crossOK(s.mask,c.a,D[c.j][l],A[c.j][l],usedC[c.k][l],bufC[l])) return false; }
    else { if(!crossOK(D[c.j][l],A[c.j][l],s.mask,c.a,usedC[l][c.k],bufC[l])) return false; } }
  for(int i=0;i<m;i++){ bufR[i]=0; if(i==c.j||!asg[i][c.k]) continue;
    if(c.j<i){ if(!crossOK(D[i][c.k],A[i][c.k],s.mask,c.a,usedRC[c.j][i],bufR[i])) return false; }
    else { if(!crossOK(s.mask,c.a,D[i][c.k],A[i][c.k],usedRC[i][c.j],bufR[i])) return false; } }
  return true;
}
static inline void addbits(int* cnt, u32 x){ while(x){ int b=__builtin_ctz(x); cnt[b]++; x&=x-1; } }
int cntW[40][32], cntRW[40][32], cntC[40][40][32], cntRC[40][40][32];
void applyCand(const Cell& c, const Sub& s){
  evalCand(c,s);
  usedW[c.k]|=s.dm; usedRW[c.j]|=s.dm;
  for(int l=0;l<m;l++) if(bufC[l]){ if(c.k<l) usedC[c.k][l]|=bufC[l]; else usedC[l][c.k]|=bufC[l]; }
  for(int i=0;i<m;i++) if(bufR[i]){ if(c.j<i) usedRC[c.j][i]|=bufR[i]; else usedRC[i][c.j]|=bufR[i]; }
  D[c.j][c.k]=s.mask; asg[c.j][c.k]=true;
}
// item covered by candidate?  type 0:W(k,d) 1:RW(j,d) 2:C(k,l,z) 3:RC(j,i,z)
int itT,itA,itB,itZ;
bool covers(const Cell& c, const Sub& s){
  if(itT==0) return c.k==itA && (s.dm>>itZ&1);
  if(itT==1) return c.j==itA && (s.dm>>itZ&1);
  if(itT==2){ if(c.k==itA && asg[c.j][itB]) return bufC[itB]>>itZ&1; if(c.k==itB && asg[c.j][itA]) return bufC[itA]>>itZ&1; return false; }
  if(c.j==itA && asg[itB][c.k]) return bufR[itB]>>itZ&1; if(c.j==itB && asg[itA][c.k]) return bufR[itA]>>itZ&1; return false;
}
void dfs(vector<vector<int>>& lists, vector<int>& unass){
  nodes++;
  if(unass.empty()){ writeSol(); return; }
  int nu=unass.size();
  vector<vector<int>> nl(nu);
  for(int k=0;k<m;k++){ for(int z=0;z<q;z++){ cntW[k][z]=0; cntRW[k][z]=0; } for(int l=0;l<m;l++) for(int z=0;z<q;z++){ cntC[k][l][z]=0; cntRC[k][l][z]=0; } }
  int best=-1; long bsz=LONG_MAX;
  for(int u=0;u<nu;u++){
    const Cell& c=cells[unass[u]];
    const vector<Sub>& S=subs[c.a][c.tree];
    for(int id: lists[u]) if(evalCand(c,S[id])){
      nl[u].push_back(id);
      addbits(cntW[c.k],S[id].dm); addbits(cntRW[c.j],S[id].dm);
      for(int l=0;l<m;l++) if(bufC[l]){ if(c.k<l) addbits(cntC[c.k][l],bufC[l]); else addbits(cntC[l][c.k],bufC[l]); }
      for(int i=0;i<m;i++) if(bufR[i]){ if(c.j<i) addbits(cntRC[c.j][i],bufR[i]); else addbits(cntRC[i][c.j],bufR[i]); }
    }
    if(nl[u].empty()) return;
    if((long)nl[u].size()<bsz){ bsz=nl[u].size(); best=u; }
  }
  // exactness lookahead + item choice
  int bT=-1,bA=0,bB=0,bZ=0;
  for(int k=0;k<m;k++){
    u32 fw=(FULL&~1u)&~usedW[k]; for(int z=1;z<q;z++) if(fw>>z&1){ int c0=cntW[k][z]; if(c0==0) return; if(c0<bsz){bsz=c0;bT=0;bA=k;bZ=z;} }
    u32 fr=(FULL&~1u)&~usedRW[k]; for(int z=1;z<q;z++) if(fr>>z&1){ int c0=cntRW[k][z]; if(c0==0) return; if(c0<bsz){bsz=c0;bT=1;bA=k;bZ=z;} }
  }
  for(int k=0;k<m;k++) for(int l=k+1;l<m;l++){
    bool open=false; for(int j=0;j<m;j++) if(A[j][k]&&A[j][l]&&!asg[j][k]&&!asg[j][l]) { open=true; break; }
    if(!open){ u32 f=FULL&~usedC[k][l]; for(int z=0;z<q;z++) if(f>>z&1){ int c0=cntC[k][l][z]; if(c0==0) return; if(c0<bsz){bsz=c0;bT=2;bA=k;bB=l;bZ=z;} } }
    bool openR=false; for(int x=0;x<m;x++) if(A[k][x]&&A[l][x]&&!asg[k][x]&&!asg[l][x]) { openR=true; break; }
    if(!openR){ u32 f=FULL&~usedRC[k][l]; for(int z=0;z<q;z++) if(f>>z&1){ int c0=cntRC[k][l][z]; if(c0==0) return; if(c0<bsz){bsz=c0;bT=3;bA=k;bB=l;bZ=z;} } }
  }
  // build branch options (u, id)
  vector<pair<int,int>> opts;
  if(bT<0){ for(int id: nl[best]) opts.push_back({best,id}); }
  else { itT=bT; itA=bA; itB=bB; itZ=bZ;
    for(int u=0;u<nu;u++){ const Cell& c=cells[unass[u]]; const vector<Sub>& S=subs[c.a][c.tree];
      for(int id: nl[u]){ evalCand(c,S[id]); if(covers(c,S[id])) opts.push_back({u,id}); } } }
  if(KN){ kprod*=opts.size(); klevel[kdepth++]+=kprod; int r=rand()%opts.size(); opts={opts[r]}; }
  // save state
  u32 sW[40],sRW[40],sC[40][40],sRC[40][40];
  memcpy(sW,usedW,sizeof sW); memcpy(sRW,usedRW,sizeof sRW); memcpy(sC,usedC,sizeof sC); memcpy(sRC,usedRC,sizeof sRC);
  for(auto& o: opts){
    int u=o.first; const Cell c=cells[unass[u]]; const Sub& s=subs[c.a][c.tree][o.second];
    applyCand(c,s);
    vector<int> rest; vector<vector<int>> rl;
    for(int v2=0;v2<nu;v2++) if(v2!=u){ rest.push_back(unass[v2]); rl.push_back(nl[v2]); }
    dfs(rl, rest);
    asg[c.j][c.k]=false; D[c.j][c.k]=0;
    memcpy(usedW,sW,sizeof sW); memcpy(usedRW,sRW,sizeof sRW); memcpy(usedC,sC,sizeof sC); memcpy(usedRC,sRC,sizeof sRC);
  }
}
void genSubs(){
  for(int a=1;a<=q && a*(a-1)<=q-1;a++){
    for(u32 mask=0; mask<=FULL; mask++){
      if(__builtin_popcount(mask)!=a) continue;
      u32 dm=0; bool ok=true;
      for(int x=0;x<q&&ok;x++) if(mask>>x&1) for(int y=0;y<q&&ok;y++) if(y!=x && (mask>>y&1)){ int d=((y-x)%q+q)%q; if(dm>>d&1) ok=false; dm|=1u<<d; }
      if(!ok) continue;
      subs[a][0].push_back({mask,dm});
      if(mask&1) subs[a][1].push_back({mask,dm});
    }
  }
}
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: orbit-matrices n q [out] [onlyA]\n"); return 1; }
  n=atoi(argv[1]); q=atoi(argv[2]); int v=n*n+n+1; if(v%q){ fprintf(stderr,"q does not divide v\n"); return 1; }
  m=v/q; FULL=(q==32)?0xffffffffu:((1u<<q)-1);
  if(argc>3) fout=fopen(argv[3],"a");
  int onlyA = (argc>4)?atoi(argv[4]):-1;
  int KNT = (argc>5)?atoi(argv[5]):0;
  vector<int> cur(m); genvecs(cur,0,0,0);
  sort(vecs.begin(),vecs.end());
  colsum.assign(m,0); colsq.assign(m,0); colx.assign(m,vector<int>(m,0));
  recA(0,0);
  printf("n=%d q=%d m=%d rowvectors=%zu rawA=%ld canonicalA=%zu\n",n,q,m,vecs.size(),rawcount,canonlist.size()); fflush(stdout);
  genSubs();
  for(size_t i=0;i<canonlist.size();i++){
    if(onlyA>=0 && (int)i!=onlyA) continue;
    Aidx=i;
    for(int r=0;r<m;r++) for(int c=0;c<m;c++) A[r][c]=canonlist[i][r*m+c];
    printf("A%zu:",i); for(int r=0;r<m;r++){ printf(" "); for(int c=0;c<m;c++) printf("%d",A[r][c]); } printf("\n");
    // check A A^T too (dual condition)
    bool dual=true; for(int r=0;r<m;r++) for(int s=0;s<m;s++){ int ip=0; for(int c=0;c<m;c++) ip+=A[r][c]*A[s][c]; if(ip!=(r==s?n+q:q)) dual=false; }
    if(!dual){ printf("  dual condition fails (should not happen)\n"); continue; }
    // spanning tree: Kruskal on support graph with weight a_jk (prefer a=1 cells); tree cells contain 0
    bool tree[40][40]={}; { vector<int> par(2*m); for(int i=0;i<2*m;i++) par[i]=i;
      auto fd=[&](int x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; };
      vector<array<int,3>> E; for(int r=0;r<m;r++) for(int c=0;c<m;c++) if(A[r][c]) E.push_back({A[r][c],r,c});
      sort(E.begin(),E.end()); int ne=0;
      for(auto& e:E){ int x=fd(e[1]), y=fd(m+e[2]); if(x!=y){ par[x]=y; tree[e[1]][e[2]]=1; ne++; } }
      if(ne!=2*m-1){ printf("  support not connected\n"); continue; } }
    cells.clear();
    for(int r=0;r<m;r++) for(int c=0;c<m;c++) if(A[r][c]) cells.push_back({r,c,A[r][c],tree[r][c]});
    for(int r=0;r<m;r++){ usedW[r]=0; usedRW[r]=0; for(int c=0;c<m;c++){ usedC[r][c]=0; usedRC[r][c]=0; asg[r][c]=false; D[r][c]=0; } }
    vector<vector<int>> lists; vector<int> unass;
    for(size_t ci=0;ci<cells.size();ci++){ unass.push_back(ci); vector<int> L; for(size_t t=0;t<subs[cells[ci].a][cells[ci].tree].size();t++) L.push_back(t); lists.push_back(L); }
    long long n0=nodes, s0=sols; clock_t t0=clock();
    if(KNT){ KN=1; for(int z=0;z<200;z++) klevel[z]=0; srand(12345);
      for(int t=0;t<KNT;t++){ kprod=1; kdepth=0; dfs(lists,unass); }
      double tot=0; printf("  knuth levels:"); for(int z=0;z<60;z++){ if(klevel[z]==0) break; printf(" %.2g",klevel[z]/KNT); tot+=klevel[z]/KNT; } printf("\n  knuth total nodes ~ %.3g\n",tot);
      KN=0; continue; }
    dfs(lists,unass);
    printf("  nodes=%lld sols=%lld time=%.1fs\n", nodes-n0, sols-s0, double(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);
  }
  printf("TOTAL nodes=%lld sols=%lld\n",nodes,sols);
  if(fout) fclose(fout);
}
