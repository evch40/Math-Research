// Recover every 7,7,9,9 code up to isometry from its last-two-axis shadow.
// g++ -O3 -std=c++17 MixedOrbits.cpp -o orbits && ./orbits < planes.txt > orbits.txt
// For the canonicalization and the optional lifting tests see lifts.py.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
constexpr int n = 17;
using M = uint64_t;
using Dom = array<M, n>;
int currentID;
int H[n], X[n];
long long nodes, sol, total;
string w[n];
M adj[49];
inline int bit(int t) { return __builtin_ctz(t); }
inline int pop(int t) { return __builtin_popcount(t); }
inline bool sep(int x, int y) { return abs(x - y) == 1 || abs(x - y) == 6; }
void record() {
    sol++;
    for (int i = 0; i < n; i++)
        cout << X[i] / 7 << X[i] % 7 << w[i].substr(2) << (i + 1 < n ? " " : "\n");
}
// Minimum remaining domain; ties broken toward high residual degree.
void dfs(int t, const Dom &d) {
    nodes++;
    if (!t) {
        record();
        return;
    }
    int i = -1, b = 1e9;
    for (int v = t; v; v &= v - 1) {
        int a = bit(v), z = 32 * __builtin_popcountll(d[a]) - pop(H[a] & t);
        if (z < b)
            b = z, i = a;
    }
    t ^= 1 << i;
    for (M a = d[i]; a; a &= a - 1) {
        int u = __builtin_ctzll(a);
        Dom p = d;
        bool ok = true;
        for (int v = H[i] & t; v; v &= v - 1) {
            int j = bit(v);
            p[j] &= adj[u];
            if (!p[j]) {
                ok = false;
                break;
            }
        }
        if (ok) {
            X[i] = u;
            dfs(t, p);
        }
    }
}
int main() {
    for (int i = 0; i < 49; i++)
        for (int j = 0; j < 49; j++)
            if (sep(i / 7, j / 7) || sep(i % 7, j % 7))
                adj[i] |= 1ull << j;
    while (cin >> w[0]) {
        for (int i = 1; i < n; i++)
            if (!(cin >> w[i]))
                throw runtime_error("Truncated input");
        for (const auto &s : w)
            if (s.size() != 4 || s.find_first_not_of("012345678") != string::npos)
                throw runtime_error("Expected four base-9 digits");
        // H is the near graph of this last pair of columns.
        for (int i = 0; i < n; i++) {
            H[i] = 0;
            for (int j = 0; j < n; j++)
                if (i != j) {
                    int u = abs(w[i][2] - w[j][2]), v = abs(w[i][3] - w[j][3]);
                    if (u != 1 && u != 8 && v != 1 && v != 8)
                        H[i] |= 1 << j;
                }
        }
        // Pick any edge ab (here one with a large shared neighborhood).
        // Normalize a to 00, b to 10, 11, 12 or 13.

        int a = -1, b = -1, s = -1;
        for (int i = 0; i < n; i++)
            for (int p = H[i]; p; p &= p - 1) {
                int j = bit(p), x = pop(H[i]) + pop(H[j]) + 2 * pop(H[i] & H[j]);
                if (x > s)
                    s = x, a = i, b = j;
            }
        if (a < 0)
            throw runtime_error("Unexpected empty graph");
        Dom d;
        d.fill((1ull << 49) - 1);
        d[a] = 1;
        d[b] = 15ull << 7;
        nodes = sol = 0;
        dfs((1 << 17) - 1, d);
        currentID++;
        total += sol;
    }
    if (currentID != 26 || total != 90)
        throw runtime_error("Unexpected counts");
    cerr << currentID << " planes; " << total << " normalized completions\n";
}
