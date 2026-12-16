// Any 17 words in Z9^3 have a triangle or a 5-cycle of near pairs.
// This program rejects all counterexamples by decomposing their two-column
// near graph.  Use g++ -std=c++17 -O3 -march=native Threshold17.cpp -o
// threshold. Arguments [lo hi] split the 35 possible first-column profile
// indices into half-open intervals. No arguments = the whole interval.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace {
using W = uint64_t;
using B = __uint128_t;
// A nibble represents a count. The high bit of a nibble detects 5 or
// more after adding 3; it detects nonnegative difference when subtracting
// a row from the remaining column capacity after adding 8.
constexpr W high = (~0ULL / 15) * 8 & ((1ULL << 48) - 1), more = high / 8 * 3;
// Sorted by the number of contacts, then in decreasing lexical order.
// These strings are regenerated and checked in verify.py.
const string profiles[] = {
    "111111353", "111111254", "111111155", "111112442", "111112343",
    "111112244", "111123332", "111122342", "111113333", "111122243",
    "112211243", "111223322", "111222332", "111221342", "111221243",
    "111221144", "111123233", "111122144", "112212332", "111232232",
    "111222233", "112321232", "112321133", "112223222", "112222232",
    "112213322", "112212233", "111331133", "111232133", "111133133",
    "122222222", "122221232", "122122232", "112222133", "122122133"};
struct Row {
  W f, m;
};
vector<Row> R[6], P[6];
int Wset[9][5];
W Sw[9];
int cnt[9], A[9], C[9], O[9];
W M[9], mask[12];
int MA[18][9], MB[18][9], na, nb;
int get(W w, int j) { return (w >> (4 * j)) & 15; }
void fillr(int k, int a) {
  if (k == 9) {
    W f = 0, m = 0;
    for (int i = 0; i < 9; i++) {
      f += W(cnt[i]) << (4 * i);
      m += Sw[i] * cnt[i];
    }
    if (!((m + more) & high))
      R[a].push_back({f, m});
    return;
  }
  for (int j = 0; j <= min(5 - a, 4); j++) {
    cnt[k] = j;
    fillr(k + 1, a + j);
  }
}
int sym(int *a, int m[][9]) {
  int n = 0;
  for (int j = 0; j < 9; j++)
    for (int r : {1, -1}) {
      bool ok = true;
      for (int i = 0; i < 9; i++)
        ok &= a[i] == a[m[n][i] = (j + r * i + 9) % 9];
      if (ok)
        n++;
    }
  return n;
}
bool canonical() {
  for (int i = 0; i < na; i++)
    for (int j = 0; j < nb; j++)
      if (i || j) {
        for (int k = 0; k < 9; k++) {
          int a = O[k];
          W f = M[a], g = M[MA[i][a]];
          if (!f || !g)
            break;
          bool end = false;
          for (int l = 0; l < 9; l++) {
            int x = get(f, l), y = get(g, MB[j][l]);
            if (x > y)
              return false;
            if (x < y) {
              end = true;
              break;
            }
          }
          if (end)
            break;
        }
      }
  return true;
}
long long nodes[10], total, used, ok1, ok2;

B L[81];
int X[17], Y[17], G[17], H[17];
int pc(int x) { return __builtin_popcount(x); }
int bit(int x) { return __builtin_ctz(x); }
int low(B t) {
  return (uint64_t)t ? __builtin_ctzll(t) : 64 + __builtin_ctzll(t >> 64);
}
bool touch(int a, int b) { return abs(a - b) == 1 || abs(a - b) == 8; }
// U records occupied plane sites, doub those of multiplicity at least two.
// Move a single row to a site contacting all its former neighbors. If it
// gains a contact, the chosen plane cannot maximize the number of contacts.
bool maximal(int *q, B U, B doub) {
  for (int i = 0; i < 17; i++) {
    int k = q[i];
    B V = U & L[k], W0 = (B(1) << 81) - 1;
    for (B p = V; p; p &= p - 1)
      W0 &= L[low(p)];
    B A = U ^ V;
    if (!(doub >> k & 1))
      A ^= B(1) << k;
    W0 ^= B(1) << k;
    for (B p = W0; p; p &= p - 1)
      if (A & L[low(p)])
        return false;
  }
  return true;
}
using GG = array<int, 17>;
int full = (1 << 17) - 1;
uint64_t a2[1 << 17], epoch;
int q8[1 << 17], np;
long long c8[2], vis, vis8;
int reach(int t) {
  int h = 0;
  while (t) {
    h |= H[bit(t)];
    t &= t - 1;
  }
  return h;
}
// Inserting j into panel t cannot create an odd cycle of length 3 or 5.
// Such a cycle is detected by an edge inside its first or second neighborhood.
bool goododd(int t, int j) {
  int p = H[j] & t;
  if (!p)
    return true;
  if (p & reach(p))
    return false;
  int u = t & reach(p);
  return !(reach(u) & u);
}
void p8(int rest, int t, int need) {
  vis++;
  if (!need) {
    vis8++;
    a2[t] = epoch;
    q8[np++] = t;
    return;
  }
  while (pc(rest) >= need) {
    int j = bit(rest);
    rest &= rest - 1;
    if (!goododd(t, j))
      continue;
    int r = rest;
    for (int s = H[j] & t; s; s &= s - 1)
      r &= ~(H[j] & H[bit(s)]);
    p8(r, t | (1 << j), need - 1);
  }
}
long long cutc;

// Every still-uncovered pair (rem) must be covered either by contact in
// column z (z), or by the remaining near graph (h).
struct State {
  GG rem, z, h;
};
int wu, wa, wb, L1[8], L2[8];
long long branches, attempt;
int reach(int t, const GG &N) {
  int q = 0;
  for (; t; t &= t - 1)
    q |= N[bit(t)];
  return q;
}
inline void move0(State &s, int i, int p, bool Z) {
  GG &v = Z ? s.z : s.h;
  s.rem[i] ^= p;
  v[i] |= p;
  for (; p; p &= p - 1) {
    int j = bit(p);
    s.rem[j] ^= 1 << i;
    v[j] |= 1 << i;
  }
}
// Paths from the exceptional row through opposite sides of the cut.
// A forced length-seven closed walk is impossible in C9. Shorter odd
// walks are included by backtracking. A possible last edge is sent to h.
inline int checkZ(State &s) {
  auto &z = s.z;
  for (int p : {wa, wb})
    if (!(p & z[wu])) {
      int x = p & s.rem[wu];
      if (!x)
        return -1;
      if (!(x & (x - 1)))
        move0(s, wu, x, true);
    }
  L1[0] = L2[0] = 1 << wu;
  L1[1] = z[wu] & wa;
  L2[1] = z[wu] & wb;
  L1[2] = reach(L1[1], z) & wb;
  L2[2] = reach(L2[1], z) & wa;
  L1[3] = L1[1] | (reach(L1[2], z) & wa);
  L2[3] = L2[1] | (reach(L2[2], z) & wb);
  if (reach(L1[3], z) & L2[3])
    return -1;
  L1[4] = reach(L1[3], z) & wb;
  L2[4] = reach(L2[3], z) & wa;
  L1[5] = L1[3] | (reach(L1[4], z) & wa);
  L2[5] = L2[3] | (reach(L2[4], z) & wb);
  L1[6] = reach(L1[5], z) & wb;
  L2[6] = reach(L2[5], z) & wa;
  int r = 0;
  for (int a = 0; a <= 6; a++) {
    int t = L1[a], w = L2[6 - a];
    if (!t || !w)
      continue;
    if (pc(t) > pc(w))
      swap(t, w);
    for (; t; t &= t - 1) {
      int j = bit(t), p = s.rem[j] & w;
      if (p)
        move0(s, j, p, false), r = 1;
    }
  }
  return r;
}
// No forced odd walk of length 3 or 5 in h. A last edge completing
// such a walk cannot belong to h and is sent to z.
inline int checkR(State &s) {
  auto &r = s.h;
  bool more = false;
  for (int i = 0; i < 17; i++) {
    int t = reach(r[i], r);
    if (t & r[i])
      return -1;
    int f = reach(t, r);
    if (f & t)
      return -1;
    int p = s.rem[i];
    if (!p)
      continue;
    int q = p & (t | reach(f, r));
    if (q) {
      move0(s, i, q, true);
      more = true;
    }
  }
  return more;
}
void solve(State &s) {
  branches++;
  for (;;) {
    int a = checkZ(s);
    if (a < 0)
      return;
    int b = checkR(s);
    if (b < 0)
      return;
    if (!b)
      break;
  }
  int to = s.rem[wu], i = wu;
  if (!to) {
    int mx = 0;
    for (int k = 0; k < 17; k++)
      if (s.rem[k]) {
        int v = pc(s.h[k]) * 2 + pc(s.z[k]) - pc(s.rem[k]);
        if (v + 100 > mx)
          i = k, to = s.rem[k], mx = v + 100;
      }
  }
  if (!to)
    throw runtime_error("an edge assignment survived");
  int j = to & -to;
  State v = s;
  move0(v, i, j, true);
  solve(v);
  move0(s, i, j, false);
  solve(s);
}
void trial(int a, int b) {
  wu = bit(full ^ a ^ b);
  wa = a;
  wb = b;
  if (!(H[wu] & wa) || !(H[wu] & wb))
    return;
  State s;
  for (int i = 0; i < 17; i++) {
    int p = (a >> i & 1) ? a : (b >> i & 1) ? b : 0;
    s.h[i] = H[i] & p;
    s.z[i] = 0;
    s.rem[i] = H[i] ^ s.h[i];
  }
  attempt++;
  solve(s);
}
// The third column has a singleton label, and the other labels split
// by parity into two disjoint eight-row panels. Swapping the two panels
// does not change coverage.  a2 records panel membership for this epoch.
bool cuts() {
  np = 0;
  epoch++;
  p8(full, 0, 8);
  if (np)
    c8[0]++;
  int m = 0;
  for (int i = 0; i < np; i++) {
    int a = q8[i];
    for (int p = full ^ a; p; p &= p - 1) {
      int b = full ^ a ^ (p & -p);
      if (a < b && a2[b] == epoch) {
        m++;
        cutc++;
        trial(a, b);
      }
    }
  }
  if (m)
    c8[1]++;
  return m;
}
void step() {
  total++;
  int n = 0, r[17];
  B U = 0, doub = 0;
  for (int i = 0; i < 9; i++)
    for (int y = 0; y < 9; y++)
      for (int t = get(M[i], y); t; t--) {
        int k = i * 9 + y;
        doub |= U & (B(1) << k);
        U |= B(1) << k;
        X[n] = i;
        Y[n] = y;
        r[n++] = k;
      }
  if (!maximal(r, U, doub))
    return;
  ok1++;
  for (int i = 0; i < 17; i++) {
    int u = 0;
    for (int j = 0; j < 17; j++)
      if (L[r[i]] >> r[j] & 1)
        u |= 1 << j;
    G[i] = u;
    H[i] = u ^ ((1 << 17) - 1) ^ (1 << i);
  }
  if (cuts())
    ok2++;
}
void dfs(int d, W av) {
  nodes[d]++;
  if (d == 9) {
    if (!canonical())
      return;
    used++;
    step();
    return;
  }
  int i = O[d];
  int *q = Wset[i];
  auto &a = mask[q[0]], &b = mask[q[1]], &c = mask[q[2]], &e = mask[q[3]],
       &f = mask[q[4]];
  W g = a + more, h = b + more, j = c + more, k = e + more, l = f + more;
  for (auto [r, m] : P[A[i]]) {
    if (((av + high - r) & high) != high)
      continue;
    if (((g + m) | (h + m) | (j + m) | (k + m) | (l + m)) & high)
      continue;
    M[i] = r;
    if (d < 2 && !canonical()) {
      M[i] = 0;
      continue;
    }
    a += m;
    b += m;
    c += m;
    e += m;
    f += m;
    dfs(d + 1, av - r);
    a -= m;
    b -= m;
    c -= m;
    e -= m;
    f -= m;
    M[i] = 0;
  }
}
void run(int v, int w) {
  W start = 0;
  for (int i = 0; i < 9; i++)
    A[i] = profiles[v][i] - 48, C[i] = profiles[w][i] - 48,
    start |= W(C[i]) << (4 * i);
  na = sym(A, MA);
  nb = sym(C, MB);
  for (int i = 1; i <= 5; i++) {
    P[i].clear();
    for (auto a : R[i])
      if (((start + high - a.f) & high) == high)
        P[i].push_back(a);
  }
  int best = 0;
  for (int i = 0; i < 9; i++)
    for (int z : {2, 7}) {
      int n = 0;
      for (int j = 0; j < 9; j++)
        n = 8 * n + A[(i + z * j) % 9];
      if (n > best) {
        best = n;
        for (int j = 0; j < 9; j++)
          O[j] = (i + z * j) % 9;
      }
    }
  dfs(0, start);
}
void stats() {
  cerr << "attempt " << attempt << " branch " << branches << " vis " << vis
       << " V8 " << vis8 << " good " << c8[0] << "," << c8[1] << " cuts "
       << cutc << " mats " << used << " step " << total << " ok " << ok1 << ","
       << ok2 << " time " << clock() * .000001 << endl;
}
} // namespace
int main(int argc, char **argv) {
  try {
    for (int i = 0; i < 9; i++) {
      for (int j = 0; j < 4; j++)
        Wset[i][j] = (i + 2 * j) % 9;
      Wset[i][4] = 9 + i % 3;
      for (int a : Wset[i])
        Sw[i] |= W(1) << (4 * a);
    }
    for (int i = 0; i < 81; i++)
      for (int j = 0; j < 81; j++)
        if (touch(i / 9, j / 9) || touch(i % 9, j % 9))
          L[i] |= B(1) << j;
    fillr(0, 0);
    int lo = 0, hi = 35;
    if (argc == 3) {
      lo = stoi(argv[1]);
      hi = stoi(argv[2]);
    }
    if ((argc != 1 && argc != 3) || lo < 0 || hi > 35 || lo >= hi)
      throw runtime_error("usage: threshold [lo hi]");
    for (int i = lo; i < hi; i++) {
      for (int j = i; j < 35; j++)
        run(i, j);
      cerr << i << " " << profiles[i] << " ";
      stats();
    }
    cout << "rows " << lo << " " << hi << " planes " << used << " maximal-pass "
         << ok1 << " panels " << vis8 << " cuts " << cutc << " assignments "
         << branches << " survivors 0\n";
    return 0;
  } catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
  }
}
