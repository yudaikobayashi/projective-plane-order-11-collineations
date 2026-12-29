// Affine planes / nets of order n with a (O, l_inf)-homology group H = Z_m, m | n-1, d = (n-1)/m orbits per ray.
// Rays r = 0..n (line through O towards class r). Sub-ray rho = r*d+e (an H-orbit of 5 points). Point (rho,h), h in Z_m.
// Class x has its line through O = ray x. Column x: for rho in ray x -> -1 (zero line); else code b*m+a:
//   point (rho,h) lies on line (b, h+a) of class x.  Within a ray the d sub-rays have distinct b.
// Two columns are compatible iff over the sub-rays outside both zero rays, the keys (b_x, b_y, a_y-a_x) are all distinct.
// Search: normal form for classes 0,1 (2-net representatives up to isomorphism), then all columns compatible with both
// (line labels normalised on ray 0), then all cliques (one column per ray, rays ascending).
#include "rc.h"
#include <chrono>
#include <random>
#include <cmath>
int n, m, d, R, S, NK; bool verbose = getenv("HOMV") != 0; int MINK = getenv("HOMMINK") ? atoi(getenv("HOMMINK")) : 5; bool NOCANON = getenv("HOMNOCANON") != 0;
struct Col { int z; int mk; signed char v[64]; };
static inline int B(int c) { return c / m; }
static inline int A(int c) { return c % m; }
static unsigned long long KT[16][16];
static void initKT() { for (int x = 0; x < n - 1; x++) for (int y = 0; y < n - 1; y++) KT[x][y] = 1ULL << ((B(x) * d + B(y)) * m + (A(y) - A(x) + m) % m); }
static inline bool compat(const Col& X, const Col& Y) {
  if (X.z == Y.z) return false;
  if (d == 2) { int valid = ((1 << R) - 1) & ~(1 << X.z) & ~(1 << Y.z); if (__builtin_popcount(~(X.mk ^ Y.mk) & valid) != m) return false; }
  unsigned long long used = 0;
  for (int r = 0; r < R; r++) { if (r == X.z || r == Y.z) continue;
    for (int e = 0; e < d; e++) { int rho = r * d + e; unsigned long long t = KT[X.v[rho]][Y.v[rho]];
      if (used & t) return false; used |= t; } }
  return true; }
static void mkset(Col& c) { c.mk = 0; if (d != 2) return; for (int r = 0; r < R; r++) if (r != c.z && B(c.v[r * 2]) == 1) c.mk |= 1 << r; }
// all columns with zero at ray z, compatible with base, normalised on ray r0 (sub-ray (r0,e) -> b=e, a=0). MRV order.
// stop1: stop after the first solution. Returns number found.
static long long gen(const vector<Col>& base, int z, int r0, vector<Col>* out, long long& nodes, bool stop1 = false) {
  Col c; c.z = z; int nb = base.size(); unsigned long long used[16] = {0}; long long found = 0; bool halt = false;
  for (int e = 0; e < d; e++) c.v[z * d + e] = -1;
  int left = 0; char done[64] = {0}; for (int rho = 0; rho < S; rho++) if (rho / d != z) left++; else done[rho] = 1;
  int bmask[16] = {0};
  function<void()> rec = [&]() {
    nodes++;
    if (!left) { found++; if (out) out->push_back(c); if (stop1) halt = true; return; }
    int best = -1, bc = 99; unsigned bm = 0;
    for (int rho = 0; rho < S; rho++) { if (done[rho]) continue; int r = rho / d, e = rho % d; unsigned msk = 0;
      for (int code = 0; code < n - 1; code++) { int b = code / m, a = code % m; if (bmask[r] >> b & 1) continue; if (r == r0 && (b != e || a != 0)) continue;
        bool ok = true; for (int j = 0; j < nb && ok; j++) { const Col& X = base[j]; if (X.z == r) continue; int cx = X.v[rho];
          int k = ((B(cx) * d + b) * m + (a - A(cx) + m) % m); if (used[j] >> k & 1) ok = false; }
        if (ok) msk |= 1u << code; }
      int t = __builtin_popcount(msk); if (t < bc) { bc = t; best = rho; bm = msk; if (!t) return; } }
    int rho = best, r = rho / d; done[rho] = 1; left--;
    for (unsigned x = bm; x && !halt; x &= x - 1) { int code = __builtin_ctz(x), b = code / m, a = code % m; c.v[rho] = code; bmask[r] |= 1 << b;
      for (int j = 0; j < nb; j++) { const Col& X = base[j]; if (X.z == r) continue; int cx = X.v[rho]; used[j] |= 1ULL << ((B(cx) * d + b) * m + (a - A(cx) + m) % m); }
      rec();
      for (int j = 0; j < nb; j++) { const Col& X = base[j]; if (X.z == r) continue; int cx = X.v[rho]; used[j] &= ~(1ULL << ((B(cx) * d + b) * m + (a - A(cx) + m) % m)); }
      bmask[r] &= ~(1 << b); }
    done[rho] = 0; left++; };
  rec(); return found; }
// same as gen, with forward checking (domains as bitmasks)
static long long GENCAP = (long long)4e18;
static long long gen2(const vector<Col>& base, int z, int r0, vector<Col>* out, long long& nodes, bool stop1 = false) {
  int nb = base.size(); int NC = n - 1; long long found = 0; bool halt = false;
  static vector<vector<pair<int, int>>> inv; inv.assign(nb * NK, {});
  static vector<int> keyof; keyof.assign(nb * S * NC, -1);
  unsigned m0[64]; int nleft = 0;
  for (int rho = 0; rho < S; rho++) { int r = rho / d, e = rho % d; if (r == z) { m0[rho] = 0; continue; } nleft++;
    unsigned mm = 0; for (int code = 0; code < NC; code++) { if (r == r0 && code != e * m) continue; mm |= 1u << code; } m0[rho] = mm;
    for (int j = 0; j < nb; j++) { const Col& X = base[j]; if (X.z == r) continue; int cx = X.v[rho];
      for (int code = 0; code < NC; code++) { int k = ((B(cx) * d + B(code)) * m + (A(code) - A(cx) + m) % m); keyof[(j * S + rho) * NC + code] = k; inv[j * NK + k].push_back({rho, code}); } } }
  unsigned bcodes[8] = {0}; for (int code = 0; code < NC; code++) bcodes[B(code)] |= 1u << code;
  Col c; c.z = z; c.mk = 0; for (int e = 0; e < d; e++) c.v[z * d + e] = -1;
  bool done[64] = {0}; for (int rho = 0; rho < S; rho++) if (rho / d == z) done[rho] = 1;
  long long n0 = nodes;
  function<void(const unsigned*, int)> rec = [&](const unsigned* msk, int left) {
    nodes++; if (nodes - n0 > GENCAP) { halt = true; return; }
    if (!left) { found++; if (out) out->push_back(c); if (stop1) halt = true; return; }
    int best = -1, bc = 99; for (int rho = 0; rho < S; rho++) if (!done[rho]) { int t = __builtin_popcount(msk[rho]); if (t < bc) { bc = t; best = rho; if (!t) return; } }
    int rho = best, r = rho / d; done[rho] = 1; unsigned nm[64];
    for (unsigned x = msk[rho]; x && !halt; x &= x - 1) { int code = __builtin_ctz(x); c.v[rho] = code;
      memcpy(nm, msk, sizeof(unsigned) * S);
      for (int e = 0; e < d; e++) nm[r * d + e] &= ~bcodes[B(code)];
      for (int j = 0; j < nb; j++) { int k = keyof[(j * S + rho) * NC + code]; if (k < 0) continue; for (auto& pc : inv[j * NK + k]) nm[pc.first] &= ~(1u << pc.second); }
      rec(nm, left - 1); }
    done[rho] = 0; };
  rec(m0, nleft); return found; }
// Knuth's estimator of the gen2 search tree: returns mean estimated nodes and mean estimated solutions over probes
static pair<long double, long double> gen2knuth(const vector<Col>& base, int z, int r0, int probes, mt19937_64& rng) {
  int nb = base.size(); int NC = n - 1;
  vector<vector<pair<int, int>>> inv(nb * NK); vector<int> keyof(nb * S * NC, -1);
  unsigned m0[64]; int nleft = 0;
  for (int rho = 0; rho < S; rho++) { int r = rho / d, e = rho % d; if (r == z) { m0[rho] = 0; continue; } nleft++;
    unsigned mm = 0; for (int code = 0; code < NC; code++) { if (r == r0 && code != e * m) continue; mm |= 1u << code; } m0[rho] = mm;
    for (int j = 0; j < nb; j++) { const Col& X = base[j]; if (X.z == r) continue; int cx = X.v[rho];
      for (int code = 0; code < NC; code++) { int k = ((B(cx) * d + B(code)) * m + (A(code) - A(cx) + m) % m); keyof[(j * S + rho) * NC + code] = k; inv[j * NK + k].push_back({rho, code}); } } }
  unsigned bcodes[8] = {0}; for (int code = 0; code < NC; code++) bcodes[B(code)] |= 1u << code;
  long double sn = 0, ss = 0;
  for (int pr = 0; pr < probes; pr++) { unsigned msk[64]; memcpy(msk, m0, sizeof msk); bool done[64] = {0}; for (int rho = 0; rho < S; rho++) if (rho / d == z) done[rho] = 1;
    long double w = 1, est = 1; int left = nleft;
    while (true) { if (!left) { ss += w; break; }
      int best = -1, bc = 99; for (int rho = 0; rho < S; rho++) if (!done[rho]) { int t = __builtin_popcount(msk[rho]); if (t < bc) { bc = t; best = rho; } }
      if (bc == 0) break; int rho = best, r = rho / d; done[rho] = 1; w *= bc; est += w;
      int pick = rng() % bc; unsigned x = msk[rho]; for (int q = 0; q < pick; q++) x &= x - 1; int code = __builtin_ctz(x);
      for (int e = 0; e < d; e++) msk[r * d + e] &= ~bcodes[B(code)];
      for (int j = 0; j < nb; j++) { int k = keyof[(j * S + rho) * NC + code]; if (k < 0) continue; for (auto& pc : inv[j * NK + k]) msk[pc.first] &= ~(1u << pc.second); }
      left--; }
    sn += est; }
  return {sn / probes, ss / probes}; }
// ---------- canonical form of a k-net (set of columns) under all H-equivariant relabellings and Aut(Z_m)
static vector<vector<int>> perms(int k) { vector<int> p(k); for (int i = 0; i < k; i++) p[i] = i; vector<vector<int>> P; do P.push_back(p); while (next_permutation(p.begin(), p.end())); return P; }
static vector<signed char> canon(const vector<Col>& K) {
  static vector<vector<int>> PD = perms(d); vector<int> units; for (int u = 1; u < m; u++) if (__gcd(u, m) == 1) units.push_back(u);
  int k = K.size(); int mp = 1; for (int q = 0; q < d; q++) mp *= m;
  int present[16]; for (int r = 0; r < R; r++) present[r] = -1; for (int x = 0; x < k; x++) present[K[x].z] = x;
  int L = R + k * S; vector<signed char> best(L, 127); bool have = false;
  int newsub[64], baseA[64], cr[64], inv[16], rr[16][8], gam[8], tj[8], sig[8], tt[8];
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { if (i == j) continue; int zi = K[i].z, zj = K[j].z;
    for (int u : units) for (auto& si : PD) for (auto& sj : PD) {
      for (int rho = 0; rho < S; rho++) { int r = rho / d; int c = (r != zi) ? K[i].v[rho] : K[j].v[rho]; int ep = (r != zi) ? si[B(c)] : sj[B(c)];
        newsub[rho] = ep; baseA[rho] = u * A(c) % m; rr[r][ep] = rho; }
      for (int g = 0; g < mp; g++) { { int x = g; for (int q = 0; q < d; q++) { gam[q] = x % m; x /= m; } }
       for (int t = 0; t < mp; t++) { { int x = t; for (int q = 0; q < d; q++) { tj[q] = x % m; x /= m; } }
        for (int rho = 0; rho < S; rho++) cr[rho] = (baseA[rho] + ((rho / d != zi) ? gam[newsub[rho]] : tj[newsub[rho]])) % m;
        inv[0] = zi; inv[1] = zj;
        for (int r = 0; r < R; r++) { if (r == zi || r == zj) continue; int rho0 = rr[r][0]; int c = K[j].v[rho0]; int bp = sj[B(c)];
          int a = ((u * A(c) - cr[rho0] + tj[bp]) % m + m) % m; inv[2 + bp * m + a] = r; }
        int pos = 0, st = have ? 0 : -1; // 0 equal so far, -1 better, 1 worse
        auto emit = [&](int v) { if (st == 0) { if (v < best[pos]) st = -1; else if (v > best[pos]) st = 1; } if (st == -1) best[pos] = v; pos++; };
        for (int nr = 0; nr < R && st != 1; nr++) emit(present[inv[nr]] >= 0);
        for (int nr = 0; nr < R && st != 1; nr++) { int x = present[inv[nr]]; if (x < 0) continue;
          if (x == i) { for (int q = 0; q < d; q++) { sig[q] = si[q]; tt[q] = gam[q]; } }
          else if (x == j) { for (int q = 0; q < d; q++) { sig[q] = sj[q]; tt[q] = tj[q]; } }
          else { for (int e = 0; e < d; e++) { int rho = rr[zi][e]; int c = K[x].v[rho]; sig[B(c)] = e; tt[e] = ((cr[rho] - u * A(c)) % m + m) % m; } }
          for (int nr2 = 0; nr2 < R && st != 1; nr2++) { int r = inv[nr2];
            for (int e = 0; e < d && st != 1; e++) { int rho = rr[r][e]; int c = K[x].v[rho]; int v;
              if (c < 0) v = -1; else { int bp = sig[B(c)]; v = bp * m + ((u * A(c) - cr[rho] + tt[bp]) % m + m) % m; } emit(v); } } }
        if (st == -1) have = true; } } } }
  return best; }
// apply one frame (ordered pair i,j; unit u; sigma_i, gamma, sigma_j, t) and return the normalised net, columns sorted by new ray
static vector<Col> applyframe(const vector<Col>& K, int i, int j, int u, const vector<int>& si, const vector<int>& sj, const int* gam, const int* tj) {
  int k = K.size(); int zi = K[i].z, zj = K[j].z; int newsub[64], cr[64], inv[16], rayof[16], rr[16][8], sig[8], tt[8];
  for (int rho = 0; rho < S; rho++) { int r = rho / d; int c = (r != zi) ? K[i].v[rho] : K[j].v[rho]; int ep = (r != zi) ? si[B(c)] : sj[B(c)];
    newsub[rho] = ep; rr[r][ep] = rho; cr[rho] = (u * A(c) + ((r != zi) ? gam[ep] : tj[ep])) % m; }
  inv[0] = zi; inv[1] = zj;
  for (int r = 0; r < R; r++) { if (r == zi || r == zj) continue; int rho0 = rr[r][0]; int c = K[j].v[rho0]; int bp = sj[B(c)];
    int a = ((u * A(c) - cr[rho0] + tj[bp]) % m + m) % m; inv[2 + bp * m + a] = r; }
  for (int nr = 0; nr < R; nr++) rayof[inv[nr]] = nr;
  vector<Col> out;
  for (int x = 0; x < k; x++) { Col Y; Y.mk = 0; Y.z = rayof[K[x].z];
    if (x == i) { for (int q = 0; q < d; q++) { sig[q] = si[q]; tt[q] = gam[q]; } }
    else if (x == j) { for (int q = 0; q < d; q++) { sig[q] = sj[q]; tt[q] = tj[q]; } }
    else { for (int e = 0; e < d; e++) { int rho = rr[zi][e]; int c = K[x].v[rho]; sig[B(c)] = e; tt[e] = ((cr[rho] - u * A(c)) % m + m) % m; } }
    for (int nr = 0; nr < R; nr++) for (int e = 0; e < d; e++) { int rho = rr[inv[nr]][e]; int c = K[x].v[rho];
      Y.v[nr * d + e] = c < 0 ? -1 : sig[B(c)] * m + ((u * A(c) - cr[rho] + tt[sig[B(c)]]) % m + m) % m; }
    out.push_back(Y); }
  sort(out.begin(), out.end(), [](const Col& a, const Col& b) { return a.z < b.z; }); return out; }
static vector<signed char> flat(const vector<Col>& K) { vector<signed char> s(R, 0); for (auto& c : K) s[c.z] = 1; for (auto& c : K) for (int rho = 0; rho < S; rho++) s.push_back(c.v[rho]); return s; }
static vector<Col> uncanon(const vector<signed char>& c) { vector<Col> K; int p = R; for (int r = 0; r < R; r++) if (c[r]) { Col X; X.z = r; X.mk = 0; for (int rho = 0; rho < S; rho++) X.v[rho] = c[p++]; K.push_back(X); } return K; }
static VV points(const vector<Col>& K) { VV P; int k = K.size(); P.push_back(vector<int>(k, n - 1));
  for (int rho = 0; rho < S; rho++) for (int h = 0; h < m; h++) { vector<int> q(k); for (int x = 0; x < k; x++) { int c = K[x].v[rho]; q[x] = c < 0 ? n - 1 : B(c) * m + (h + A(c)) % m; } P.push_back(q); }
  return P; }
static string cstr(const vector<signed char>& c) { string s; for (auto v : c) { s += (char)('A' + v + 1); } return s; }
// ---------- 2-net representatives
static Col col0() { Col c; c.z = 0; for (int rho = 0; rho < S; rho++) c.v[rho] = rho / d == 0 ? -1 : (rho % d) * m; return c; }
static vector<Col> twonets() { // all normal-form column 1
  vector<Col> out; Col c; c.z = 1; for (int rho = 0; rho < S; rho++) c.v[rho] = -1; for (int e = 0; e < d; e++) c.v[e] = e * m;
  for (int r = 2; r < R; r++) c.v[r * d] = r - 2;
  // for e = 1..d-1: bijection rays 2..R-1 -> codes, b distinct within ray
  vector<vector<char>> usedc(d, vector<char>(n - 1, 0));
  function<void(int, int)> rec = [&](int e, int r) { if (e == d) { out.push_back(c); return; } if (r == R) { rec(e + 1, 2); return; }
    for (int code = 0; code < n - 1; code++) { if (usedc[e][code]) continue; bool ok = true; for (int f = 0; f < e; f++) if (B(c.v[r * d + f]) == B(code)) ok = false; if (!ok) continue;
      usedc[e][code] = 1; c.v[r * d + e] = code; rec(e, r + 1); usedc[e][code] = 0; } };
  rec(1, 2); return out; }
// projective plane invariants for a complete net: axioms, p-rank, Fano subplanes per point / line
string planeinv(const VV&P,int k,int p){int N=n*n+n+1;vector<vector<int>>L(N,vector<int>());auto inc=vector<vector<char>>(N,vector<char>(N,0));
 for(size_t i=0;i<P.size();i++)for(int j=0;j<k;j++)inc[i][j*n+P[i][j]]=1;for(int j=0;j<k;j++){for(int a=0;a<n;a++)inc[n*n+j][j*n+a]=1;inc[n*n+j][N-1]=1;}
 vector<vector<int>>J(N,vector<int>(N,-1)),M(N,vector<int>(N,-1));for(int l=0;l<N;l++){vector<int>q;for(int x=0;x<N;x++)if(inc[x][l])q.push_back(x);if((int)q.size()!=n+1)return"BAD";for(int a:q)for(int b:q)if(a!=b){if(J[a][b]>=0)return"BAD";J[a][b]=l;}}
 for(int x=0;x<N;x++){vector<int>q;for(int l=0;l<N;l++)if(inc[x][l])q.push_back(l);for(int a:q)for(int b:q)if(a!=b)M[a][b]=x;}
 VV Q;/*rank*/int rk=0;{vector<vector<int>>B(N);for(int x=0;x<N;x++){vector<int>v(inc[x].begin(),inc[x].end());for(int c=0;c<N;c++)if(v[c]){if(B[c].empty()){int t=1;while(t*v[c]%p!=1)t++;for(int&y:v)y=y*t%p;B[c]=v;rk++;break;}int t=p-v[c];for(int d=c;d<N;d++)v[d]=(v[d]+t*B[c][d])%p;}}}
 vector<long>fp(N,0),fl(N,0);long F=0;if(n<=9)for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){int ab=J[a][b],ac=J[a][c],bc=J[b][c];if(ab==ac)continue;for(int d=c+1;d<N;d++){if(inc[d][ab]||inc[d][ac]||inc[d][bc])continue;int x=M[ab][J[c][d]],y=M[ac][J[b][d]],z=M[bc][J[a][d]];int l=J[x][y];if(!inc[z][l])continue;F++;for(int q:{a,b,c,d,x,y,z})fp[q]++;for(int q:{ab,ac,bc,J[c][d],J[b][d],J[a][d],l})fl[q]++;}}
 map<long,int>hp,hl;for(int i=0;i<N;i++)hp[fp[i]/7]++,hl[fl[i]/7]++;char b[99];sprintf(b,"rank=%d Fano=%ld points:",rk,F/7);string s=b;for(auto&x:hp){sprintf(b," %ldx%d",x.first,x.second);s+=b;}s+=" lines:";for(auto&x:hl){sprintf(b," %ldx%d",x.first,x.second);s+=b;}return s;}
static int prime_n() { for (int q = 2; q < n; q++) if (n % q == 0) return q; return n; }
int main(int ac, char** av) {
  n = atoi(av[1]); m = atoi(av[2]); string mode = av[3]; d = (n - 1) / m; R = n + 1; S = R * d; NK = d * d * m; setvbuf(stdout, 0, _IONBF, 0);
  if (NK > 64 || S > 64) { puts("too big"); return 1; } initKT();
  int p = prime_n(); auto T0 = chrono::steady_clock::now(); auto secs = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); };
  Col c0 = col0();
  map<vector<signed char>, int> reps; vector<vector<signed char>> repl; vector<long long> repmult;
  char tfn[64]; sprintf(tfn, "types-%d-%d.txt", n, m); FILE* tf = (mode == "types" || mode == "uftypes") ? 0 : fopen(tfn, "r");
  vector<Col> C1; if (tf) { char line[4096]; while (fgets(line, sizeof line, tf)) { int ti; long long mu; char cs[4000];
      if (sscanf(line, "type %d mult %lld %s", &ti, &mu, cs) == 3) { vector<signed char> cf; for (char* q = cs; *q; q++) cf.push_back(*q - 'A' - 1); reps[cf] = repl.size(); repl.push_back(cf); repmult.push_back(mu); } }
    fclose(tf); printf("n=%d H=Z%d d=%d: loaded %zu 2-net types from %s\n", n, m, d, repl.size(), tfn); }
  else if (mode == "uftypes") {
    // enumerate normal-form column 1 as keys; per ray the tuple (codes e=1..d-1) is indexed
    vector<map<vector<int>, int>> tidx(R); vector<vector<vector<int>>> tlist(R);
    for (int r = 2; r < R; r++) { int c0 = r - 2; vector<int> tu(d - 1); function<void(int)> f = [&](int e) { if (e == d) { tidx[r][tu] = tlist[r].size(); tlist[r].push_back(tu); return; }
        for (int code = 0; code < n - 1; code++) { bool ok = B(code) != B(c0); for (int q = 1; q < e; q++) if (B(tu[q - 1]) == B(code)) ok = false; if (ok) { tu[e - 1] = code; f(e + 1); } } }; f(1); }
    auto enc = [&](const Col& c) { unsigned long long key = 0; for (int r = 2; r < R; r++) { vector<int> tu(d - 1); for (int e = 1; e < d; e++) tu[e - 1] = c.v[r * d + e]; key = key * tlist[r].size() + tidx[r].at(tu); } return key; };
    auto dec = [&](unsigned long long key) { Col c; c.z = 1; c.mk = 0; for (int rho = 0; rho < S; rho++) c.v[rho] = -1; for (int e = 0; e < d; e++) c.v[e] = e * m;
      for (int r = R - 1; r >= 2; r--) { int sz = tlist[r].size(); auto& tu = tlist[r][key % sz]; key /= sz; c.v[r * d] = r - 2; for (int e = 1; e < d; e++) c.v[r * d + e] = tu[e - 1]; } return c; };
    vector<unsigned long long> keys; { Col c; c.z = 1; for (int rho = 0; rho < S; rho++) c.v[rho] = -1; for (int e = 0; e < d; e++) c.v[e] = e * m; for (int r = 2; r < R; r++) c.v[r * d] = r - 2;
      vector<vector<char>> usedc(d, vector<char>(n - 1, 0)); function<void(int, int)> rec = [&](int e, int r) { if (e == d) { keys.push_back(enc(c)); return; } if (r == R) { rec(e + 1, 2); return; }
        for (int code = 0; code < n - 1; code++) { if (usedc[e][code]) continue; bool ok = true; for (int f = 0; f < e; f++) if (B(c.v[r * d + f]) == B(code)) ok = false; if (!ok) continue;
          usedc[e][code] = 1; c.v[r * d + e] = code; rec(e, r + 1); usedc[e][code] = 0; } }; rec(1, 2); }
    sort(keys.begin(), keys.end()); printf("normal-form 2-nets %zu (%.1fs)\n", keys.size(), secs());
    vector<int> par(keys.size()); for (size_t q = 0; q < par.size(); q++) par[q] = q;
    function<int(int)> fd = [&](int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; };
    // generators
    vector<int> idp(d); for (int q = 0; q < d; q++) idp[q] = q; int zero[8] = {0};
    struct Gn { int i, j, u; vector<int> si, sj; int g[8], t[8]; }; vector<Gn> gens;
    auto mk = [&](int i, int j, int u, vector<int> si, vector<int> sj, int gq, int tq) { Gn G; G.i = i; G.j = j; G.u = u; G.si = si; G.sj = sj; for (int q = 0; q < 8; q++) { G.g[q] = q == gq; G.t[q] = q == tq; } gens.push_back(G); };
    mk(1, 0, 1, idp, idp, -1, -1); for (int u = 2; u < m; u++) if (__gcd(u, m) == 1) mk(0, 1, u, idp, idp, -1, -1);
    for (int q = 0; q + 1 < d; q++) { vector<int> tp = idp; swap(tp[q], tp[q + 1]); mk(0, 1, 1, tp, idp, -1, -1); mk(0, 1, 1, idp, tp, -1, -1); }
    for (int q = 0; q < d; q++) { mk(0, 1, 1, idp, idp, q, -1); mk(0, 1, 1, idp, idp, -1, q); }
    Col c0x = col0(); (void)zero;
    for (size_t q = 0; q < keys.size(); q++) { Col X = dec(keys[q]); for (auto& G : gens) { auto Y = applyframe({c0x, X}, G.i, G.j, G.u, G.si, G.sj, G.g, G.t);
        if (Y[0].z != 0 || Y[1].z != 1) { puts("frame error"); exit(1); }
        for (int rho = 0; rho < S; rho++) if (Y[0].v[rho] != c0x.v[rho]) { puts("col0 not normal"); exit(1); }
        unsigned long long kk = enc(Y[1]); auto it = lower_bound(keys.begin(), keys.end(), kk); if (it == keys.end() || *it != kk) { puts("image not normal"); exit(1); }
        int a = fd(q), b = fd(it - keys.begin()); if (a != b) par[a] = b; } }
    map<int, long long> cnt; map<int, size_t> first; for (size_t q = 0; q < keys.size(); q++) { int rt = fd(q); if (!cnt[rt]++) first[rt] = q; }
    printf("2-net types (union-find): %zu (%.1fs)\n", cnt.size(), secs()); int ti = 0;
    for (auto& x : cnt) { Col X = dec(keys[first[x.first]]); printf("type %d mult %lld %s\n", ti++, x.second, cstr(flat({c0x, X})).c_str()); }
    return 0; }
  else if (mode != "est") { C1 = twonets(); printf("n=%d H=Z%d d=%d: normal-form 2-nets %zu\n", n, m, d, C1.size()); }
  for (auto& c1 : C1) { auto cf = canon({c0, c1}); auto it = reps.find(cf); if (it == reps.end()) { reps[cf] = repl.size(); repl.push_back(cf); repmult.push_back(1); } else repmult[it->second]++; }
  printf("2-net types: %zu (%.1fs)\n", repl.size(), secs());
  if (mode == "types") { for (size_t i = 0; i < repl.size(); i++) printf("type %zu mult %lld %s\n", i, repmult[i], cstr(repl[i]).c_str()); return 0; }
  if (mode == "zcheck") { // av[4] = dump of conegrp.exe (Z10 or D5 cone 4-nets), av[5] = Z10|D5 ; Z5-reach of every 4-net
    string G = av[5]; FILE* f = fopen(av[4], "r"); char line[4096]; vector<pair<int, vector<Col>>> nets;
    auto conv = [&](int lab, int e, int& code) { // label of G, coset rep t_e; returns my code
      int b, idx; if (G == "Z10") { int v = (e + lab) % 10; b = v % 2; idx = ((v - b) / 2) % 5; }
      else { int i = lab % 5, ee = lab / 5; int vi, ve; if (e == 0) { vi = i; ve = ee; } else { vi = (0 - i + 5) % 5; ve = 1 ^ ee; } b = ve; idx = vi; }
      code = b * m + idx; };
    while (fgets(line, sizeof line, f)) { if (strncmp(line, "N4 ", 3)) continue; int best; char* q = line + 3; int off; sscanf(q, "%d%n", &best, &off); q += off;
      vector<Col> K(4); for (int j = 0; j < 4; j++) { K[j].mk = 0; for (int r = 0; r < R; r++) { int x; sscanf(q, "%d%n", &x, &off); q += off;
          for (int e = 0; e < d; e++) { if (x == 10) { K[j].v[r * d + e] = -1; K[j].z = r; } else { int code; conv(x, e, code); K[j].v[r * d + e] = code; } } } mkset(K[j]); }
      nets.push_back({best, K}); }
    fclose(f); printf("read %zu 4-nets of %s\n", nets.size(), G.c_str());
    auto PD = perms(d); int mp = 1; for (int q = 0; q < d; q++) mp *= m;
    vector<vector<int>> bytype(repl.size()); vector<vector<Col>> tnet(nets.size()); int bad = 0;
    for (size_t a = 0; a < nets.size(); a++) { auto& K = nets[a].second; VV P = points(K); if (!isnet(P, n, 4)) { bad++; continue; }
      bool hit = false; for (int i = 0; i < 4 && !hit; i++) for (int j = 0; j < 4 && !hit; j++) { if (i == j) continue;
        for (int u = 1; u < m && !hit; u++) for (auto& si : PD) { if (hit) break; for (auto& sj : PD) { if (hit) break; for (int g = 0; g < mp && !hit; g++) for (int t = 0; t < mp && !hit; t++) {
          int gam[8], tj[8]; { int x = g; for (int q = 0; q < d; q++) { gam[q] = x % m; x /= m; } x = t; for (int q = 0; q < d; q++) { tj[q] = x % m; x /= m; } }
          auto Y = applyframe(K, i, j, u, si, sj, gam, tj); auto it = reps.find(flat({Y[0], Y[1]})); if (it == reps.end()) continue;
          hit = true; for (auto& c : Y) mkset(c); tnet[a] = Y; bytype[it->second].push_back(a); } } } }
      if (!hit) bad++; }
    printf("not a net or no frame: %d (%.1fs)\n", bad, secs());
    map<pair<int, int>, long long> hist; long long notin = 0, des12 = 0, non12 = 0;
    for (size_t ty = 0; ty < repl.size(); ty++) { if (bytype[ty].empty()) continue; vector<Col> base = uncanon(repl[ty]); vector<vector<Col>> L(R); long long gn = 0;
      set<string> keys; for (int z = 2; z < R; z++) { gen2(base, z, 0, &L[z], gn); for (auto& c : L[z]) { mkset(c); keys.insert(to_string(z) + string((const char*)c.v, S)); } }
      for (int a : bytype[ty]) { auto& Y = tnet[a]; bool in = keys.count(to_string(Y[2].z) + string((const char*)Y[2].v, S)) && keys.count(to_string(Y[3].z) + string((const char*)Y[3].v, S));
        if (!in) { notin++; continue; }
        vector<vector<int>> Ls(R); for (int z = 2; z < R; z++) { if (z == Y[2].z || z == Y[3].z) continue; for (size_t q = 0; q < L[z].size(); q++) if (compat(Y[2], L[z][q]) && compat(Y[3], L[z][q])) Ls[z].push_back(q); }
        int best = 4; vector<Col> ch = Y; long long cnt12 = 0;
        function<void(vector<vector<int>>&, int)> rc = [&](vector<vector<int>>& S2, int last) { best = max(best, (int)ch.size());
          if ((int)ch.size() == R) { cnt12++; VV P = points(ch); int cy = 0; subsets(R, 3, [&](const vector<int>& Kx) { cy += V0(P, n, Kx, p) > 0; }); if (cy == 220) des12++; else non12++; }
          for (int z = last + 1; z < R; z++) for (int xi : S2[z]) { vector<vector<int>> N(R); for (int z2 = 2; z2 < R; z2++) if (z2 != z) for (int yi : S2[z2]) if (compat(L[z][xi], L[z2][yi])) N[z2].push_back(yi);
              ch.push_back(L[z][xi]); rc(N, z); ch.pop_back(); } };
        rc(Ls, 1); hist[{nets[a].first, best}]++; }
      printf("type %zu done (%zu nets) %.1fs\n", ty, bytype[ty].size(), secs()); }
    printf("columns not in the Z5 candidate lists: %lld\n", notin); for (auto& x : hist) printf("%s-reach %d  Z5-reach %d : %lld\n", G.c_str(), x.first.first, x.first.second, x.second);
    printf("12-class completions met: Desarguesian %lld, other %lld\n", des12, non12); return 0; }
  if (mode == "contain") { // av[4] = file: k lines "z v0 v1 ... v_{S-1}"
    vector<Col> K; FILE* f = fopen(av[4], "r"); int z; while (fscanf(f, "%d", &z) == 1) { Col c; c.z = z; c.mk = 0; for (int rho = 0; rho < S; rho++) { int x; fscanf(f, "%d", &x); c.v[rho] = x; } mkset(c); K.push_back(c); } fclose(f);
    int k = K.size(); VV P = points(K); printf("read %d columns; net axioms %s\n", k, isnet(P, n, k) ? "ok" : "FAIL");
    for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) if (!compat(K[a], K[b])) printf("pair %d %d not compatible\n", a, b);
    { int cyc = 0; subsets(k, 3, [&](const vector<int>& Kx) { cyc += V0(P, n, Kx, p) > 0; }); printf("cyclic 3-subnets %d\n", cyc); }
    auto PD = perms(d); int mp = 1; for (int q = 0; q < d; q++) mp *= m; bool hit = false; set<int> typesSeen;
    for (int i = 0; i < k && !hit; i++) for (int j = 0; j < k && !hit; j++) { if (i == j) continue;
      for (int u = 1; u < m && !hit; u++) { if (__gcd(u, m) != 1) continue; for (auto& si : PD) for (auto& sj : PD) for (int g = 0; g < mp && !hit; g++) for (int t = 0; t < mp && !hit; t++) {
        int gam[8], tj[8]; { int x = g; for (int q = 0; q < d; q++) { gam[q] = x % m; x /= m; } x = t; for (int q = 0; q < d; q++) { tj[q] = x % m; x /= m; } }
        auto Y = applyframe(K, i, j, u, si, sj, gam, tj); auto two = flat({Y[0], Y[1]}); auto it = reps.find(two); if (it == reps.end()) continue;
        int ty = it->second; typesSeen.insert(ty); hit = true;
        vector<Col> base = {Y[0], Y[1]}; long long gn = 0; bool all = true;
        for (size_t x = 2; x < Y.size(); x++) { vector<Col> Lz; gen(base, Y[x].z, 0, &Lz, gn); bool in = false; for (auto& c : Lz) { bool eq = true; for (int rho = 0; rho < S; rho++) if (c.v[rho] != Y[x].v[rho]) eq = false; if (eq) in = true; }
          printf("  class at ray %d: in candidate list of type %d (size %zu): %s\n", Y[x].z, ty, Lz.size(), in ? "yes" : "NO"); all &= in; }
        printf("frame (%d,%d) maps the net onto type %d: all columns are candidates: %s\n", i, j, ty, all ? "yes" : "NO");
        // extendable?
        vector<char> used(R, 0); for (auto& c : Y) used[c.z] = 1; long long ext = 0; for (int r = 0; r < R; r++) if (!used[r]) { long long nn = 0; ext += gen(Y, r, 0, nullptr, nn); }
        printf("columns extending the net (all free rays): %lld\n", ext); } } }
    if (!hit) puts("no frame reaches a type representative (ERROR)"); return 0; }
  int lo = ac > 4 ? atoi(av[4]) : 0, hi = ac > 5 ? atoi(av[5]) : (int)repl.size(); hi = min(hi, (int)repl.size());
  string outf = ac > 6 ? av[6] : ""; string netf = outf.empty() ? "" : "nets-" + outf; set<int> doneT;
  if (!outf.empty()) { FILE* f = fopen(outf.c_str(), "r"); if (f) { int tt; char line[2048]; while (fgets(line, sizeof line, f)) if (sscanf(line, "%d", &tt) == 1) doneT.insert(tt); fclose(f); } }
  // global stats
  bool est = mode == "est"; double cap = 1e30; mt19937_64 rng(12345); long double sumW = 0, sumWT = 0, sumWG = 0; long long nsamp = 0, ncapped = 0;
  if (est) { lo = 0; hi = atoi(av[4]); cap = atof(av[5]); rng.seed(atoll(av[6])); doneT.clear(); if (ac > 7) GENCAP = atoll(av[7]); }
  for (int t = lo; t < hi; t++) { if (doneT.count(t)) { printf("type %d already done\n", t); continue; }
    vector<Col> base; long double W = 1;
    if (!est) base = uncanon(repl[t]);
    else { Col c1; c1.z = 1; c1.mk = 0; for (int rho = 0; rho < S; rho++) c1.v[rho] = -1; for (int e = 0; e < d; e++) c1.v[e] = e * m; for (int r = 2; r < R; r++) c1.v[r * d] = r - 2;
      for (int e = 1; e < d && W > 0; e++) { vector<char> usedc(n - 1, 0); for (int r = 2; r < R && W > 0; r++) { vector<int> opt; for (int code = 0; code < n - 1; code++) { if (usedc[code]) continue; bool ok = true; for (int f = 0; f < e; f++) if (B(c1.v[r * d + f]) == B(code)) ok = false; if (ok) opt.push_back(code); }
          if (opt.empty()) { W = 0; break; } W *= opt.size(); int code = opt[rng() % opt.size()]; usedc[code] = 1; c1.v[r * d + e] = code; } }
      nsamp++; if (W == 0) { continue; } base = {c0, c1};
      if (mode == "est" && ac > 8) { int probes = atoi(av[8]); long double tn = 0, tsol = 0; for (int z = 2; z < R; z++) { auto pr = gen2knuth(base, z, 0, probes, rng); tn += pr.first; tsol += pr.second; }
        printf("sample %d W=%.3Le: gen tree nodes ~ %.3Le, candidate columns ~ %.3Le (all 10 rays)\n", t, W, tn, tsol); sumW += W; sumWT += W * tn; sumWG += W * tsol * tsol; continue; }
      if (GENCAP < (long long)4e18) { for (int z = 2; z < R; z++) { long long gn2 = 0; vector<Col> Lz; double t1 = secs(); gen2(base, z, 0, &Lz, gn2); printf("sample %d ray %d: %zu columns in %lld nodes (cap %lld) %.1fs\n", t, z, Lz.size(), gn2, GENCAP, secs() - t1); } continue; } }
    for (auto& c : base) mkset(c); // classes at rays 0 and 1 in normal form
    double tstart = secs(); bool capped = false;
    if (base.size() != 2 || base[0].z != 0 || base[1].z != 1) { puts("bad rep"); return 1; }
    long long gn = 0; vector<vector<Col>> L(R); size_t tot = 0;
    for (int z = 2; z < R; z++) { gen2(base, z, 0, &L[z], gn); tot += L[z].size(); for (auto& c : L[z]) mkset(c);
      stable_sort(L[z].begin(), L[z].end(), [](const Col& a, const Col& b) { return a.mk < b.mk; }); }
    vector<vector<array<int, 3>>> bk(R); for (int z = 2; z < R; z++) { for (size_t i = 0; i < L[z].size(); i++) { if (bk[z].empty() || bk[z].back()[0] != L[z][i].mk) bk[z].push_back({L[z][i].mk, (int)i, (int)i}); bk[z].back()[2] = i + 1; } }
    vector<long long> nodes(R + 1, 0), maxl(R + 1, 0); long long planes = 0; set<vector<signed char>> big; long long tests = 0;
    vector<Col> chosen = base;
    // clique search; lists for all unchosen rays
    function<void(vector<vector<int>>&, int)> rec = [&](vector<vector<int>>& Ls, int last) {
      int k = chosen.size(); nodes[k]++;
      bool maximal = true; for (int z = 2; z < R; z++) if (!Ls[z].empty()) maximal = false;
      if (maximal) maxl[k]++;
      if (secs() - tstart > cap) { capped = true; return; }
      if (!est && (k >= MINK && maximal || k == R)) { vector<signed char> cf;
        if (NOCANON) { VV P0 = points(chosen); int cy0 = 0; subsets(k, 3, [&](const vector<int>& Kx) { cy0 += V0(P0, n, Kx, p) > 0; }); string key = to_string(k) + " " + to_string(cy0) + (k == R && n <= 9 ? planeinv(P0, k, p) : string("")); cf.assign(key.begin(), key.end()); }
        else cf = canon(chosen);
        if (!big.count(cf)) { big.insert(cf); if (NOCANON) cf = flat(chosen);
          VV P = points(chosen); if (!isnet(P, n, k)) { puts("NOT A NET"); exit(1); }
          int cyc = 0; subsets(k, 3, [&](const vector<int>& Kx) { cyc += V0(P, n, Kx, p) > 0; });
          string extra = (k == R && n <= 9) ? " " + planeinv(P, k, p) : "";
          if (k >= 7) printf("NET k=%d maximal=%d cyclic3=%d/%d%s canon=%s\n", k, (int)maximal, cyc, k * (k - 1) * (k - 2) / 6, extra.c_str(), cstr(cf).c_str());
          if (!netf.empty()) { FILE* f = fopen(netf.c_str(), "a"); fprintf(f, "%d %d %d %d%s %s\n", t, k, (int)maximal, cyc, extra.c_str(), cstr(cf).c_str()); fclose(f); } }
        if (k == R) planes++; }
      for (int z = last + 1; z < R; z++) for (int xi : Ls[z]) { const Col& X = L[z][xi];
        vector<vector<int>> N(R); bool dead = false;
        for (int z2 = 2; z2 < R; z2++) { if (z2 == z || Ls[z2].empty()) continue;
          if (k == 2 && d == 2) { int valid = ((1 << R) - 1) & ~(1 << z) & ~(1 << z2);
            for (auto& bb : bk[z2]) { if (__builtin_popcount(~(X.mk ^ bb[0]) & valid) != m) continue; for (int yi = bb[1]; yi < bb[2]; yi++) { tests++; if (compat(X, L[z2][yi])) N[z2].push_back(yi); } } }
          else for (int yi : Ls[z2]) { tests++; if (compat(X, L[z2][yi])) N[z2].push_back(yi); } }
        (void)dead; chosen.push_back(X); rec(N, z); chosen.pop_back();
        if (k == 2 && verbose) { static long long cnt = 0; if (++cnt % 5000 == 0) { printf("  progress %lld/%zu tests %lld nodes3 %lld nodes4 %lld nodes5 %lld  %.1fs\n", cnt, tot, tests, nodes[3], nodes[4], nodes[5], secs()); } } } };
    vector<vector<int>> L0(R); for (int z = 2; z < R; z++) for (size_t i = 0; i < L[z].size(); i++) L0[z].push_back(i);
    if (mode == "gentest") { double t1 = secs(); long long g2 = 0; bool same = true; size_t tot2 = 0;
      for (int z = 2; z < R; z++) { vector<Col> L2; gen2(base, z, 0, &L2, g2); tot2 += L2.size();
        auto key = [&](const Col& c) { return string((const char*)c.v, S); }; vector<string> a, b; for (auto& c : L[z]) a.push_back(key(c)); for (auto& c : L2) b.push_back(key(c)); sort(a.begin(), a.end()); sort(b.begin(), b.end()); if (a != b) same = false; }
      printf("type %d: gen %zu (nodes %lld)  gen2 %zu (nodes %lld, %.2fs)  same=%d\n", t, tot, gn, tot2, g2, secs() - t1, (int)same); continue; }
    if (mode == "count") { printf("type %d: candidates %zu (gen nodes %lld) per ray:", t, tot, gn); for (int z = 2; z < R; z++) printf(" %zu", L[z].size()); printf("  %.1fs\n", secs()); continue; }
    double tg = secs() - tstart; rec(L0, 1);
    if (est) { double tt = secs() - tstart; ncapped += capped; sumW += W; sumWT += W * tt; sumWG += W * tg;
      printf("sample %d W=%.3Le gen %.2fs total %.2fs%s candidates %zu tests %lld nodes by k:", t, W, tg, tt, capped ? " CAPPED" : "", tot, tests); for (int k = 2; k <= R; k++) printf(" %lld", nodes[k]); printf(" planes %lld\n", planes); continue; }
    printf("type %d mult %lld: candidates %zu tests %lld | nodes by k:", t, repmult[t], tot, tests); for (int k = 2; k <= R; k++) printf(" %lld", nodes[k]);
    printf(" | maximal by k:"); for (int k = 2; k <= R; k++) printf(" %lld", maxl[k]); printf(" | planes %lld | %.1fs\n", planes, secs());
    if (!outf.empty()) { FILE* f = fopen(outf.c_str(), "a"); fprintf(f, "%d", t); for (int k = 2; k <= R; k++) fprintf(f, " %lld", nodes[k]); fprintf(f, " |"); for (int k = 2; k <= R; k++) fprintf(f, " %lld", maxl[k]); fprintf(f, " | %lld\n", planes); fclose(f); }
  }
  if (est) { long double G = 2; for (int u = 1; u < m; u++) if (__gcd(u, m) == 1) G *= 1; G *= (m == 2 ? 1 : 0) + 0; // placeholder
    long double fr = 2.0L * 1; int nu = 0; for (int u = 1; u < m; u++) if (__gcd(u, m) == 1) nu++; long double fact = 1; for (int q = 2; q <= d; q++) fact *= q; long double mp = powl(m, d);
    fr = 2.0L * nu * fact * fact * mp * mp;
    printf("EST samples %lld (capped %lld): normal-form 2-nets ~ %.4Le ; frame group %.4Le ; types ~ %.4Le ; total CPU ~ %.4Le s (gen part %.4Le s)\n", nsamp, ncapped, sumW / nsamp, fr, sumW / nsamp / fr, sumWT / nsamp / fr, sumWG / nsamp / fr); (void)G; }
  puts("DONE"); }
