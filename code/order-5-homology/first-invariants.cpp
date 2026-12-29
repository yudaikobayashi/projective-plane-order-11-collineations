// Invariants of saved nets (canonical strings from first-search.cpp): V0 of all subnets by size, cyclic 3-subnets, common transversals, t.
// usage: first-invariants n m file   (file lines: "... canon" with the canonical string as the last field)
#include "rc.h"
#include <sstream>
#include <fstream>
int n, m, d, R, S;
static long long transv128(const VV& P, int k) {
  vector<vector<int>> on(n); for (int i = 0; i < (int)P.size(); i++) on[P[i][0]].push_back(i);
  typedef unsigned __int128 W; vector<W> mk(P.size(), 0); for (size_t i = 0; i < P.size(); i++) for (int c = 1; c < k; c++) mk[i] |= (W)1 << ((c - 1) * n + P[i][c]);
  long long cnt = 0;
  function<void(int, W)> rec = [&](int left, W used) { if (!left) { cnt++; return; }
    int best = -1, bc = 99; for (int i = 0; i < n; i++) if (left >> i & 1) { int c = 0; for (int q : on[i]) if (!(mk[q] & used)) c++; if (c < bc) { bc = c; best = i; if (!c) return; } }
    for (int q : on[best]) if (!(mk[q] & used)) rec(left & ~(1 << best), used | mk[q]); };
  rec((1 << n) - 1, 0); return cnt; }
int main(int ac, char** av) {
  n = atoi(av[1]); m = atoi(av[2]); d = (n - 1) / m; R = n + 1; S = R * d; int p = n; for (int q = 2; q < n; q++) if (n % q == 0) { p = q; break; }
  ifstream f(av[3]); string line;
  while (getline(f, line)) { if (line.empty()) continue; istringstream is(line); vector<string> tok; string w; while (is >> w) tok.push_back(w); string cs = tok.back();
    vector<int> c; for (char ch : cs) c.push_back(ch - 'A' - 1);
    int k = 0; for (int r = 0; r < R; r++) k += c[r];
    VV P; P.push_back(vector<int>(k, n - 1));
    for (int rho = 0; rho < S; rho++) for (int h = 0; h < m; h++) { vector<int> q(k); for (int x = 0; x < k; x++) { int v = c[R + x * S + rho]; q[x] = v < 0 ? n - 1 : (v / m) * m + (v % m + h) % m; } P.push_back(q); }
    if (!isnet(P, n, k)) { puts("NOT A NET"); continue; }
    printf("k=%d", k); int t = 0;
    for (int s = 3; s <= k; s++) { map<int, int> h; subsets(k, s, [&](const vector<int>& K) { h[V0(P, n, K, p)]++; }); printf(" |%d:", s); for (auto& x : h) printf(" V0=%dx%d", x.first, x.second); if (!t) for (auto& x : h) if (x.first > 0) t = s; }
    long long T = transv128(P, k); printf(" | t=%d transversals=%lld\n", t ? t : 0, T); }
}
