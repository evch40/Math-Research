// Exhaustive check: C7,C7,C7,C15 admit no 17 words.
// g++ -O3 -std=c++17 Anchors.cpp -o anchors && ./anchors
// Triples are base-7 integers. Sets of triples occupy six 64-bit limbs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
namespace anchor {
vector<array<int, 8>> anchors;
constexpr int m = 343, k = 6;
using M = array<uint64_t, k>;
M h[m], u[m];
int t[8];

short F[48][m], D[m][m], low[m];
vector<int> perms[m];
// Signed coordinate permutations, minimum signed images, modular differences.
void init() {
    array<int, 3> p = {0, 1, 2};
    int r = 0;
    do {
        for (int f = 0; f < 8; f++, r++)
            for (int i = 0; i < m; i++) {
                int x[] = {i % 7, i / 7 % 7, i / 49};
                int v = 0;
                for (int j = 0; j < 3; j++)
                    v = v * 7 + ((f >> j & 1) ? (7 - x[p[j]]) % 7 : x[p[j]]);
                F[r][i] = v;
            }
    } while (next_permutation(p.begin(), p.end()));
    for (int i = 0; i < m; i++) {
        low[i] = m;
        for (int s = 0; s < 48; s++)
            low[i] = min(low[i], F[s][i]);
        for (int s = 0; s < 48; s++)
            if (low[i] == F[s][i])
                perms[i].push_back(s);
        for (int j = 0; j < m; j++)
            D[i][j] = (i % 7 - j % 7 + 7) % 7 + 7 * ((i / 7 % 7 - j / 7 % 7 + 7) % 7) +
                      49 * ((i / 49 - j / 49 + 7) % 7);
    }
}
// A smaller equivalent anchor must start at one of the eight rows,
// then attain the same minimum second row. Test precisely these maps.
void canon() {
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if (low[D[t[j]][t[i]]] == t[1]) {
                for (int s : perms[D[t[j]][t[i]]]) {
                    int w[8];
                    for (int r = 0; r < 8; r++)
                        w[r] = F[s][D[t[r]][t[i]]];
                    sort(w, w + 8);
                    for (int r = 2; r < 8; r++) {
                        if (w[r] < t[r])
                            return;
                        if (w[r] > t[r])
                            break;
                    }
                }
            }
    array<int, 8> row;
    copy(t, t + 8, row.begin());
    anchors.push_back(row);
}
// Increasing 8-cliques containing zero. The second member is no larger
// than any signed permutation of a difference within the clique.
void dfs(int d, const M &L) {
    if (d == 8) {
        canon();
        return;
    }
    M T;
    for (int i = 0; i < k; i++)
        for (auto w = L[i]; w; w &= w - 1) {
            int a = i * 64 + __builtin_ctzll(w);
            t[d] = a;
            if (d == 1 && a != low[a])
                continue;
            bool ok = true;
            for (int r = 0; r < d; r++)
                if (low[D[a][t[r]]] < t[1])
                    ok = false;
            if (!ok)
                continue;
            for (int j = 0; j < k; j++)
                T[j] = L[j] & u[a][j];
            dfs(d + 1, T);
        }
}
bool adj(int a, int b) {
    for (int i = 0; i < 3; i++, a /= 7, b /= 7) {
        int f = abs(a % 7 - b % 7);
        if (f == 1 || f == 6)
            return true;
    }
    return false;
}
void generate() {
    ios::sync_with_stdio(false);
    init();
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            if (adj(i, j)) {
                h[i][j >> 6] |= 1ull << (j & 63);
                if (j > i)
                    u[i][j >> 6] |= 1ull << (j & 63);
            }
    dfs(1, h[0]);
    if (anchors.size() != 100269)
        throw runtime_error("unexpected orbit count");
}

} // namespace anchor

constexpr int m = 343, k = 6;
using M = array<uint64_t, k>;
M N[m], Near[m], All, pool[256];
int A[8], miss[m];
long long cnt[7], passed;
bool adj(int a, int b) {
    for (int i = 0; i < 3; i++, a /= 7, b /= 7) {
        int d = abs(a % 7 - b % 7);
        if (d == 1 || d == 6)
            return true;
    }
    return false;
}
inline M meet(const M &a, const M &b) {
    M r;
    for (int i = 0; i < k; i++)
        r[i] = a[i] & b[i];
    return r;
}
bool nonempty(const M &a) {
    for (auto v : a)
        if (v)
            return true;
    return false;
}
int bit(int t) { return __builtin_ctz(t); }
// Two unused anchor indices b,c occupy layer 13. B is the domain of
// the row at 12; D contains the candidates for two rows at 14.
// Both rows at 14 must be matched by nonseparation to layer 13.
void pair15(int last, int s, const M &all, const M &mid) {
    int b = bit(s), c = bit(s & (s - 1)), v = 1 << last;

    M B, D;
    for (int i = 0; i < k; i++) {
        B[i] = all[i] & (pool[v | (1 << b)][i] | pool[v | (1 << c)][i] | pool[v | s][i]);
        D[i] = mid[i] & (pool[1 << b][i] | pool[1 << c][i] | pool[s][i]);
    }
    if (!nonempty(B) || !nonempty(D))
        return;
    passed++;
    for (int i = 0; i < k; i++)
        for (auto r = B[i]; r; r &= r - 1) {
            int z = 64 * i + __builtin_ctzll(r);
            M u = meet(D, N[z]);
            for (int j = 0; j < k; j++)
                for (auto h = u[j]; h; h &= h - 1) {
                    int x = 64 * j + __builtin_ctzll(h);
                    if (!(miss[x] >> b & 1))
                        continue;
                    for (int l = 0; l < k; l++)
                        if (u[l] & N[x][l] & (pool[1 << c][l] | pool[s][l]))
                            throw runtime_error("Extension found");
                }
        }
}
// Select successively 1,3,...,11 from the anchor and insert
// the row at the preceding even label 0,2,...,10.
// all tracks separation from all even rows to date;
// mid omits the constraint from 0 (which is adjacent to 14).
void search(int d, int last, int unused, const M &all, const M &mid) {
    cnt[d]++;
    if (d == 6) {
        pair15(last, unused, all, mid);
        return;
    }

    for (int r = unused; r; r &= r - 1) {
        int v = bit(r);
        int sig = (1 << v) | (d ? (1 << last) : 0);
        if (!nonempty(pool[sig]))
            continue;
        for (int i = 0; i < k; i++)
            for (auto t = pool[sig][i] & all[i]; t; t &= t - 1) {
                int w = 64 * i + __builtin_ctzll(t);
                M next = meet(all, N[w]);
                if (!nonempty(next))
                    continue;
                M remain = d ? meet(mid, N[w]) : mid;
                search(d + 1, v, unused ^ (1 << v), next, remain);
            }
    }
}
// Bucket triples by which anchor rows they fail to separate from.
// In particular the empty bucket must be void: no 9-clique.
void test() {
    memset(pool, 0, sizeof(pool));
    for (int i = 0; i < m; i++) {
        int z = 0;
        for (int j = 0; j < 8; j++)
            if (Near[A[j]][i >> 6] >> (i & 63) & 1)
                z |= 1 << j;
        if (!z)
            throw runtime_error("9-clique");
        miss[i] = z;
        pool[z][i >> 6] |= 1ull << (i & 63);
    }
    search(0, 0, 255, All, All);
}
int main() {
    for (int i = 0; i < m; i++) {
        All[i >> 6] |= 1ull << (i & 63);
        for (int j = 0; j < m; j++)
            (adj(i, j) ? N : Near)[i][j >> 6] |= 1ull << (j & 63);
    }
    anchor::generate();
    for (const auto &x : anchor::anchors) {
        copy(x.begin(), x.end(), A);
        test();
    }
    cout << "Anchor classes: " << anchor::anchors.size() << "\nPrefix counts:";
    for (auto x : cnt)
        cout << " " << x;
    cout << "\nNonempty terminal domain pairs: " << passed << "\nExtensions: 0\n";
}
