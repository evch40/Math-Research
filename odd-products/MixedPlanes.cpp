// Mixed-plane classification for two 7- and two 9-letter coordinates.
// Build with g++ -std=c++17 -O3. No input. The 26 complete witnesses
// go to standard output; progress and counts go to standard error.
// Bit i in a row mask denotes the i-th of the 17 words.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

// Rows of the 7 by 7 multiplicity matrix use seven 4-bit counters.
// Adding 3 exposes a count at least 5 in the high bit. All tested sums
// are at most 11 after the bias; there is no carry to another field.
constexpr uint32_t hi = 0x8888888, gap = 0x3333333;
using W = uint32_t;

// Canonical marginal profiles. verify.py regenerates these from window deficits.
const string profiles[] = {
    "1111166", "1111265", "1111364", "1112552", "1112453", "1112354", "1112255", "1113443",
    "1122452", "1123442", "1113344", "1122353", "1122254", "1123343", "1122155", "1124333",
    "1221254", "1221353", "1222442", "1223432", "1224422", "1123244", "1222343", "1233332",
    "1133243", "1222244", "1223333", "1232342", "2222234", "2222333", "1232243", "1233233",
    "2223233", "2232233", "1133144", "1232144", "1243133", "1332233"};
struct Row {
    W f, a;
    int n;
};
vector<Row> R[7];
int cnt[7], A[7], B[7], O[7], mapA[14][7], mapB[14][7], nA, nB;
W T[7], M[7];
long long tot, local, mats;

// Precompute row vectors and their seven cyclic window sums.
void gen(int p, int s) {
    if (p < 7) {
        for (int i = 0; i + s <= 6 && i <= 4; i++) {
            cnt[p] = i;
            gen(p + 1, s + i);
        }
        return;
    }
    W f = 0, a = 0;
    for (int i = 0; i < 7; i++)
        f |= cnt[i] << (4 * i), a |= (cnt[i] + cnt[(i + 2) % 7] + cnt[(i + 4) % 7]) << (4 * i);
    if (!((a + gap) & hi))
        R[s].push_back({f, a, s});
}
int get(W r, int i) { return r >> (i * 4) & 15; }
using A17 = array<int, 17>;
A17 X, Y, adj, near;
long long possible, triPass, steps;

// Enumerate a triangle-free subset of size nine in the separation graph.
// Upon including i, delete vertices adjacent to both i and a chosen neighbor.
bool tri(int c, int v, int need) {
    steps++;
    if (!need)
        return true;
    while (__builtin_popcount(c) >= need) {
        int i = __builtin_ctz(c);
        c &= c - 1;
        int t = c;
        for (int p = v & adj[i]; p; p &= p - 1)
            t &= ~(adj[i] & adj[__builtin_ctz(p)]);
        if (tri(t, v | (1 << i), need - 1))
            return true;
    }
    return false;
}
int f(int v, int w) { return abs(v - w) == 1 || abs(v - w) == 6; }

// The residual graph P joins pairs not yet separated. Its edges must be
// assigned to the two remaining coordinates; edge masks need at most 82 bits.
namespace test {
constexpr int full = (1 << 17) - 1;
inline int bit(int t) { return __builtin_ctz(t); }
inline int pop(int t) { return __builtin_popcount(t); }
inline bool adj(int a, int b) { return abs(a - b) == 1 || abs(a - b) == 8; }
int P[17], N[17], f[17][700], m[17], Parts[4];
using G = array<int, 17>;
struct Cut {
    int u, a, b;
    __uint128_t non;
    G same;
    int size;
};
vector<Cut> cuts;
int E[17][17], ne;
long long nn, nnok, pairs, compatible, nodes, colorings, ccount;
int stm[1 << 17], seen[1 << 17], stamp;

// The four independent sets give three unordered bipartitions of 8+8.
// 'seen' removes duplicate cuts. Each side must meet the singleton's neighbors.
void record(int t) {
    colorings++;
    int u = bit(t);
    for (int i = 1; i < 4; i++) {
        int a = Parts[0] | Parts[i], b = full ^ t ^ a;
        if (stm[a] != stamp)
            stm[a] = stamp, seen[a] = 0;
        if (seen[a] & t)
            continue;
        seen[a] |= t;
        if ((a & P[u]) == 0 || (b & P[u]) == 0)
            continue;
        cuts.push_back({u, a, b, 0, {}, 0});
    }
}

// Choose the lowest remaining index, either as singleton, or as the least
// member of a 4-set. If there is no skip, the final unassigned row is single.
void go(int t, int d, int skipped) {
    if (d == 4) {
        record(t | skipped);
        return;
    }
    if (!skipped)
        go(t & (t - 1), d, t & -t);
    int x = bit(t);
    for (int i = 0; i < m[x]; i++)
        if (!(f[x][i] & ~t))
            Parts[d] = f[x][i], go(t ^ f[x][i], d + 1, skipped);
}
struct State {
    G g[2];
    G rem;
    int cap[2];
    int left;
};
const Cut *C[2];
inline int reach(int m, const G &g) {
    int out = 0;
    while (m) {
        out |= g[bit(m)];
        m &= m - 1;
    }
    return out;
}
inline void force(State &s, int x, int v, int c) {
    int ct = pop(v);
    s.cap[c] -= ct;
    s.left -= ct;
    s.g[c][x] |= v;
    s.rem[x] ^= v;
    for (int w = v; w; w &= w - 1) {
        int y = bit(w);
        s.g[c][y] |= 1 << x;
        s.rem[y] ^= 1 << x;
    }
}
struct Layers {
    int l[7], r[7];
};

// The assigned graph of either coordinate is bipartite away from its
// singleton u. Start on each side at the assigned neighbors of u. Every
// vertex in layer h can be reached by a walk of length at most h with
// the indicated parity. A short odd closed walk is impossible in C9.
// A still unassigned edge closing one must go to the other coordinate.
inline bool propagate(State &s, int c, Layers &L) {
    const G &g = s.g[c];
    auto &d = *C[c];
    int a = d.a, b = d.b, u = d.u;
    if (s.cap[c] < 0)
        return false;
    for (int m : {a, b})
        if (!(g[u] & m)) {
            int t = s.rem[u] & m;
            if (!t)
                return false;
            if (!(t & (t - 1)))
                force(s, u, t, c);
        }
    if (s.cap[c] < 0)
        return false;
    int *l = L.l, *r = L.r;
    int root = 1 << u;
    l[0] = r[0] = root;
    l[1] = g[u] & a;
    r[1] = g[u] & b;
    l[2] = reach(l[1], g) & b;
    r[2] = reach(r[1], g) & a;
    l[3] = l[1] | (reach(l[2], g) & a);
    r[3] = r[1] | (reach(r[2], g) & b);
    if (reach(l[3], g) & r[3])
        return false;
    l[4] = reach(l[3], g) & b;
    r[4] = reach(r[3], g) & a;
    l[5] = l[3] | (reach(l[4], g) & a);
    r[5] = r[3] | (reach(r[4], g) & b);
    l[6] = reach(l[5], g) & b;
    r[6] = reach(r[5], g) & a;
    int t = s.rem[u] & (l[6] | r[6]);
    if (t)
        force(s, u, t, 1 - c);
    for (int i = 1; i <= 5; i++) {
        int x = l[i], y = r[6 - i];
        if (!y || !x)
            continue;
        if (pop(x) > pop(y))
            swap(x, y);
        while (x) {
            int j = bit(x);
            int t = s.rem[j] & y;
            if (t)
                force(s, j, t, 1 - c);
            x &= x - 1;
        }
    }
    return s.cap[1 - c] >= 0;
}

// Enumerate actual C9 labels on both assigned graphs. This checks all
// remaining requirements and produces complete witnesses, not just colors.
namespace cert {
using Dom = array<int, 17>;
int Y[17], Z[17], line[9], imgs[81][8][81];
long long reached, labels, done, used;
using Key = array<unsigned char, 17>;
set<Key> seen, prior;
void init() {
    for (int i = 0; i < 9; i++)
        line[i] = (1 << ((i + 8) % 9)) | (1 << ((i + 1) % 9));
    for (int x = 0; x < 81; x++)
        for (int f = 0; f < 8; f++)
            for (int y = 0; y < 81; y++) {
                int a = (y / 9 - x / 9 + 9) % 9, b = (y % 9 - x % 9 + 9) % 9;
                if (f & 1)
                    a = (9 - a) % 9;
                if (f & 2)
                    b = (9 - b) % 9;
                if (f & 4)
                    swap(a, b);
                imgs[x][f][y] = 9 * a + b;
            }
}

// Canonicalize the two 9-symbol columns, preserving repeated rows.
// A least image has a row at 00. Anchor a translation there, then use
// the 8 sign and interchange symmetries. 'prior' is only a bounded cache.
void extend() {
    ++labels;
    Key w;
    for (int a = 0; a < 17; a++) {
        w[a] = 9 * Y[a] + Z[a];
        for (int b = 0; b < a; b++)
            if ((P[a] >> b & 1) && !adj(Y[a], Y[b]) && !adj(Z[a], Z[b]))
                throw runtime_error("bad labeling");
    }
    Key raw = w;
    sort(raw.begin(), raw.end());
    if (prior.size() > 600000)
        prior.clear();
    if (!prior.insert(raw).second)
        return;
    ++used;
    Key best{};
    best.fill(99);
    int base = -1, ff = -1;
    for (int k = 0; k < 17; k++)
        if (!k || raw[k] != raw[k - 1])
            for (int f = 0; f < 8; f++) {
                Key y;
                for (int i = 0; i < 17; i++)
                    y[i] = imgs[raw[k]][f][w[i]];
                sort(y.begin(), y.end());
                if (y < best)
                    best = y, base = raw[k], ff = f;
            }
    if (!seen.insert(best).second)
        return;
    vector<array<int, 3>> V;
    for (int i = 0; i < 17; i++)
        V.push_back({imgs[base][ff][w[i]], ::X[i], ::Y[i]});
    sort(V.begin(), V.end());
    for (auto [v, x, y] : V)
        cout << x << y << v / 9 << v % 9 << " ";
    cout << endl;
}
Dom D[2];
void label(int t, int z, const Dom &d, const State &s) {
    ++done;
    if (!t) {
        if (z == 0)
            label(full, 1, D[1], s);
        else
            extend();
        return;
    }
    int best = INT_MAX, a = -1;
    for (int p = t; p; p &= p - 1) {
        int i = bit(p);
        if (!d[i])
            return;
        int v = pop(d[i]) * 32 - pop(s.g[z][i] & t);
        if (v < best)
            best = v, a = i;
    }
    t ^= 1 << a;
    for (int p = d[a]; p; p &= p - 1) {
        int v = bit(p);
        Dom r = d;
        for (int w = t & s.g[z][a]; w; w &= w - 1)
            r[bit(w)] &= line[v];
        (z ? Z : Y)[a] = v;
        label(t, z, r, s);
    }
}

// Translate each singleton to zero. 170 and 340 select odd/even
// nonzero labels. Reflection exchanges these sides on the 9-cycle.
void visit(const State &s) {
    ++reached;
    for (int c = 0; c < 2; c++)
        for (int i = 0; i < 17; i++)
            D[c][i] = i == C[c]->u ? 1 : ((C[c]->a >> i & 1) ? 170 : 340);
    label(full, 0, D[0], s);
}
} // namespace cert

// Search both choices of coordinate on a residual edge, after forced moves.
void dfs(State &s) {
    nodes++;
    Layers a, b;
    int old;
    do {
        old = s.left;
        if (!propagate(s, 0, a) || !propagate(s, 1, b))
            return;
        if (s.left && (!s.cap[0] || !s.cap[1])) {
            int c = !s.cap[0];
            for (int i = 0; i < 17; i++)
                if (s.rem[i])
                    force(s, i, s.rem[i], c);
        }
    } while (old != s.left);
    if (!s.left)
        return cert::visit(s);
    int i, j;
    if (s.rem[C[0]->u])
        i = C[0]->u, j = s.rem[i] & -s.rem[i];
    else if (s.rem[C[1]->u])
        i = C[1]->u, j = s.rem[i] & -s.rem[i];
    else {
        int best = 100;
        for (int t = 0; t < 17; t++)
            if (s.rem[t]) {
                int k = pop(s.rem[t]);
                if (k < best)
                    i = t, best = k;
            }
        j = s.rem[i] & -s.rem[i];
    }
    State r = s;
    force(r, i, j, 0);
    dfs(r);
    force(s, i, j, 1);
    return dfs(s);
}

void run(int R) {
    ne = 0;
    nn++;
    for (int i = 0; i < 17; i++) {
        N[i] = ::adj[i];
        P[i] = ::near[i];
        for (int j = i + 1; j < 17; j++)
            if (P[i] >> j & 1)
                E[i][j] = ne++;
    }

    // List P-independent quartets by their first vertex. There are at most
    // binom(16,3)=560 choices for any given least vertex.
    for (int x = 0; x < 17; x++) {
        m[x] = 0;
        for (int r = N[x] & -(2 << x); r; r &= r - 1) {
            int y = bit(r);
            for (int s = (r & (r - 1)) & N[y]; s; s &= s - 1) {
                int z = bit(s);
                for (int t = (s & (s - 1)) & N[z]; t; t &= t - 1)
                    f[x][m[x]++] = (1 << x) | (1 << y) | (1 << z) | (t & -t);
            }
        }
    }
    cuts.clear();
    ++stamp;
    go(full, 0, false);
    if (cuts.empty())
        return;
    nnok++;

    // An edge internal to one side cannot use that coordinate. Record it
    // as forced to the other, and reject directly conflicting pairs of cuts.

    ccount += cuts.size();
    for (auto &c : cuts)
        for (int b : {c.a, c.b})
            for (int t = b; t; t &= t - 1) {
                int i = bit(t);
                c.same[i] = P[i] & b;
                for (int s = P[i] & (t & (t - 1)); s; s &= s - 1) {
                    int j = bit(s), q = E[i][j];
                    c.non |= __uint128_t(1) << q;
                    c.size++;
                }
            }
    for (int i = 0; i < int(cuts.size()); i++)
        for (int j = 0; j < i; j++) {
            pairs++;
            if (cuts[i].non & cuts[j].non)
                continue;
            compatible++;
            C[0] = &cuts[i];
            C[1] = &cuts[j];
            State s;
            s.g[0] = C[1]->same;
            s.g[1] = C[0]->same;
            s.cap[0] = R - C[1]->size;
            s.cap[1] = R - C[0]->size;
            s.left = ne - C[0]->size - C[1]->size;
            for (int a = 0; a < 17; a++)
                s.rem[a] = P[a] ^ s.g[0][a] ^ s.g[1][a];
            dfs(s);
        }
}
void print() {
    cerr << "test " << nn << " good " << nnok << " colors " << colorings << " cuts " << ccount
         << " pairs " << pairs << " compatible " << compatible << " nodes " << nodes << " found "
         << cert::seen.size() << " terminal " << cert::reached << " labels " << cert::labels
         << " raw " << cert::used << " time " << clock() * 1e-6 << endl;
}
} // namespace test
uint64_t N7[49];

// For a fixed 9 by 9 projection choose a 7 by 7 projection maximizing
// the number of unordered pairs separated there (count each pair once).
// No one- or two-row change may preserve all old contacts and add one.
bool locally_maximal() {
    int cells[17];
    uint64_t multi = 0, occ = 0;
    for (int i = 0; i < 17; i++) {
        cells[i] = 7 * X[i] + Y[i];
        uint64_t x = 1ull << cells[i];
        multi |= x & occ;
        occ |= x;
    }
    for (int i = 0; i < 17; i++) {
        int v = cells[i];
        uint64_t bucket = (1ull << 49) - 1;
        for (auto t = occ & N7[v]; t; t &= t - 1)
            bucket &= N7[__builtin_ctzll(t)];
        bucket ^= 1ull << v;
        for (auto t = bucket; t; t &= t - 1) {
            int a = __builtin_ctzll(t);
            if ((N7[a] & ~N7[v] & occ) & (multi >> v & 1 ? ~0ull : ~(1ull << v)))
                return false;
        }
    }

    for (int i = 0; i < 17; i++)
        for (int j = 0; j < i; j++) {
            uint64_t bu = (1ull << 49) - 1, bv = bu;
            for (int p = adj[i] & ~(1 << j); p; p &= p - 1)
                bu &= N7[cells[__builtin_ctz(p)]];
            for (int p = adj[j] & ~(1 << i); p; p &= p - 1)
                bv &= N7[cells[__builtin_ctz(p)]];
            if (adj[i] >> j & 1) {
                bu ^= 1ull << cells[i];
                bv ^= 1ull << cells[j];
            }
            for (auto a = bu; a; a &= a - 1) {
                int u = __builtin_ctzll(a);
                for (auto b = bv & N7[u]; b; b &= b - 1) {
                    if (!(adj[i] >> j & 1))
                        return false;
                    int v = __builtin_ctzll(b);
                    for (int t = near[i]; t; t &= t - 1)
                        if (N7[u] >> cells[__builtin_ctz(t)] & 1)
                            return false;
                    for (int t = near[j]; t; t &= t - 1)
                        if (N7[v] >> cells[__builtin_ctz(t)] & 1)
                            return false;
                }
            }
        }
    return true;
}

// Expand the multiplicity matrix to 17 rows. Each 9-symbol coordinate
// supplies at most 41 contacts by the profile computation.
void step() {
    possible++;
    int s = 0;
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++)
            for (int t = 0; t < get(M[i], j); t++)
                X[s] = i, Y[s++] = j;
    int e = 0;
    for (int i = 0; i < 17; i++) {
        int x = 0;
        for (int j = 0; j < 17; j++)
            if (f(X[i], X[j]) || f(Y[i], Y[j]))
                x |= 1 << j;
        adj[i] = x;
        near[i] = ((1 << 17) - 1) ^ x ^ (1 << i);
        e += __builtin_popcount(near[i]);
    }
    e /= 2;
    if (e > 82)
        return;
    if (!locally_maximal() || tri((1 << 17) - 1, 0, 9))
        return;
    triPass++;
    test::run(41);
}

// Test lexicographic minimality in the chosen row order among profile
// stabilizers. An unknown row terminates that comparison without pruning.
bool good() {
    for (int i = 0; i < nA; i++)
        for (int j = 0; j < nB; j++)
            if (i || j) {
                for (int t = 0; t < 7; t++) {
                    int r = O[t];
                    if (M[r] == 0xffffffff || M[mapA[i][r]] == 0xffffffff)
                        break;
                    bool stop = false;
                    for (int x = 0; x < 7; x++) {
                        int u = get(M[r], x), v = get(M[mapA[i][r]], mapB[j][x]);
                        if (u > v)
                            return false;
                        if (u < v) {
                            stop = true;
                            break;
                        }
                    }
                    if (stop)
                        break;
                }
            }
    return true;
}

// T[i] holds seven product-window counts for the first-axis window i.
// Use the three windows containing this row. The high-bit subtraction
// test compares availability coordinatewise, with no borrow.
void dfs(int d, W avail) {
    if (d == 7) {
        mats++;
        if (!good())
            return;
        local++;
        step();
        return;
    }
    int i = O[d];
    W a = T[i], b = T[(i + 5) % 7], c = T[(i + 3) % 7], u = a + gap, v = b + gap, w = c + gap;
    for (auto [f, t, n] : R[A[i]]) {
        if (((u + t) | (v + t) | (w + t)) & hi || ((avail + hi - f) & hi) != hi)
            continue;
        M[i] = f;
        if (d < 2 && !good()) {
            M[i] = 0xffffffff;
            continue;
        }
        T[i] = a + t;
        T[(i + 5) % 7] = b + t;
        T[(i + 3) % 7] = c + t;
        dfs(d + 1, avail - f);
        M[i] = 0xffffffff;
        T[i] = a;
        T[(i + 5) % 7] = b;
        T[(i + 3) % 7] = c;
    }
}
int mk(int *c, int p[14][7]) {
    int n = 0;
    for (int s : {1, -1})
        for (int r = 0; r < 7; r++) {
            bool ok = true;
            for (int i = 0; i < 7; i++)
                if (c[i] != c[p[n][i] = (s * i + r + 7) % 7])
                    ok = false;
            n += ok;
        }
    return n;
}

// Sort the two profile indices. Traverse first-axis positions in steps
// of two or minus two; the order affects speed, not the answer.
void run(int a, int b) {
    W start = 0;
    for (int j = 0; j < 7; j++) {
        A[j] = profiles[a][j] - 48;
        B[j] = profiles[b][j] - 48;
        M[j] = 0xffffffff;
        start |= B[j] << (4 * j);
    }
    nA = mk(A, mapA);
    nB = mk(B, mapB);
    int score = -1;
    for (int i = 0; i < 7; i++)
        for (int t : {2, 5}) {
            int v = 0;
            for (int j = 0; j < 7; j++) {
                int u = (i + j * t) % 7;
                v = 8 * v + (j == 0 ? 7 - A[u] : A[u]);
            }
            if (v > score) {
                score = v;
                for (int j = 0; j < 7; j++)
                    O[j] = (i + j * t) % 7;
            }
        }
    local = 0;
    dfs(0, start);
    tot += local;
}
int main() {
    test::cert::init();
    for (int x = 0; x < 49; x++)
        for (int y = 0; y < 49; y++)
            if (f(x / 7, y / 7) || f(x % 7, y % 7))
                N7[x] |= 1ull << y;
    gen(0, 0);
    for (int a = 0; a < 38; a++) {
        for (int b = a; b < 38; b++)
            run(a, b);
        cerr << "profile " << a << " (" << profiles[a] << ") cumulative matrices " << tot
             << " retained " << triPass << "\n";
    }
    test::print();
    if (test::cert::seen.size() != 26)
        throw runtime_error("unexpected number of projections");
}
