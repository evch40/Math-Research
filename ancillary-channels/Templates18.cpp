// Exhaust the 18-row triangle-free near graphs in three nine-letter positions.
// Compile with g++ -std=c++17 -O3 Templates18.cpp -o templates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int n = 18, q = 9, all = (1 << n) - 1;
using Row = std::array<int, n>;
using Digraph = std::array<int, n>; // 18-bit neighbor masks
int first(int mask) { return __builtin_ctz(static_cast<unsigned>(mask)); }
int count(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
bool adjacent(int a, int b) {
  int d = std::abs(a - b);
  return d == 1 || d == 8;
}
std::uint64_t matrices, sets8, cycles, triples;
Row x, y, z;

using Key = std::array<int, n>;
std::set<Key> reps;
// Rigid motions preserving each cycle and coordinate permutations.  Translating
// a row to the origin loses nothing in taking the least sorted image.
Key canonical() {
  Key best{};
  best.fill(q * q * q);
  std::array<const Row *, 3> w = {{&x, &y, &z}};
  std::array<int, 3> p = {{0, 1, 2}};
  do {
    for (int i = 0; i < n; i++)
      for (int b = 0; b < 8; b++) {
        Key t{};
        for (int k = 0; k < 3; k++) {
          const Row &a = *w[p[k]];
          for (int j = 0; j < n; j++)
            t[j] =
                q * t[j] + (q + ((b >> k & 1) ? a[i] - a[j] : a[j] - a[i])) % q;
        }
        std::sort(t.begin(), t.end());
        if (t < best)
          best = t;
      }
  } while (std::next_permutation(p.begin(), p.end()));
  return best;
}
void test_triple() {
  Digraph h{};
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      if (!adjacent(x[i], x[j]) && !adjacent(y[i], y[j]) &&
          !adjacent(z[i], z[j])) {
        if (h[i] & h[j])
          return;
        h[i] |= 1 << j;
        h[j] |= 1 << i;
      }
  ++triples;
  reps.insert(canonical());
}

Digraph pair_conflict;
std::vector<int> panels;
std::vector<std::vector<int>> links;
std::vector<int> distance_to_root;
std::array<int, 1 << n> seen{}, number{};
int epoch = 0;
std::array<int, 9> path;

// Every independent window in coordinate 3 consists of eight rows whose
// first two columns have no three mutually nonseparated rows.
void enumerate_panels(int candidates, int need, int chosen) {
  if (!need) {
    seen[chosen] = epoch;
    number[chosen] = static_cast<int>(panels.size());
    panels.push_back(chosen);
    return;
  }
  while (count(candidates) >= need) {
    int i = first(candidates);
    candidates &= candidates - 1;
    int rest = candidates;
    for (int r = chosen & pair_conflict[i]; r; r &= r - 1)
      rest &= ~(pair_conflict[i] & pair_conflict[first(r)]);
    enumerate_panels(rest, need - 1, chosen | (1 << i));
  }
}

void walks(int root, int step) {
  if (step == q) {
    ++cycles;
    int covered = 0;
    for (int t = 0; t < q; ++t) {
      int left = all ^ (panels[path[(t + 1) % q]] | panels[path[(t + 2) % q]]);
      if (count(left) != 2 || (covered & left))
        return;
      covered |= left;
      for (int r = left; r; r &= r - 1)
        z[first(r)] = t;
    }
    if (covered == all)
      test_triple();
    return;
  }
  for (int v : links[path[step - 1]]) {
    if (v <= root || distance_to_root[v] != std::min(step, q - step))
      continue;
    if (step == q - 1 && (v <= path[1] || (panels[v] & panels[root])))
      continue;
    path[step] = v;
    walks(root, step + 1);
  }
}

void test_plane() {
  ++matrices;
  ++epoch;
  pair_conflict.fill(0);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < i; ++j)
      if (!adjacent(x[i], x[j]) && !adjacent(y[i], y[j])) {
        pair_conflict[i] |= 1 << j;
        pair_conflict[j] |= 1 << i;
      }
  panels.clear();
  enumerate_panels(all, 8, 0);
  sets8 += panels.size();
  int m = static_cast<int>(panels.size());
  links.clear();
  links.resize(m);
  for (int i = 0; i < m; ++i) {
    // A disjoint panel omits exactly two of the complement's ten rows.
    for (int p = all ^ panels[i]; p; p &= p - 1)
      for (int r = p & (p - 1); r; r &= r - 1) {
        int candidate = all ^ panels[i] ^ (p & -p) ^ (r & -r);
        if (seen[candidate] == epoch)
          links[i].push_back(number[candidate]);
      }
  }
  // No odd cycle shorter than 9: in a cycle of length 2k+1 each row
  // occurs at most k times, giving 8(2k+1) <= 18k, hence k >= 4.
  // A 9-cycle is consequently geodesic up to distance 4.
  distance_to_root.assign(m, -1);
  for (int root = 0; root < m; ++root)
    if (links[root].size() >= 2) {
      std::vector<int> queue{root};
      distance_to_root[root] = 0;
      bool possible = false;
      for (std::size_t i = 0; i < queue.size(); ++i) {
        int u = queue[i];
        for (int v : links[u])
          if (v > root) {
            if (distance_to_root[v] < 0 && distance_to_root[u] < 4) {
              distance_to_root[v] = distance_to_root[u] + 1;
              queue.push_back(v);
            } else if (distance_to_root[v] == 4 && distance_to_root[u] == 4)
              possible = true;
          }
      }
      if (possible) {
        path[0] = root;
        walks(root, 1);
      }
      for (int v : queue)
        distance_to_root[v] = -1;
    }
}

// All row and column sums are two. Fix the first row to (0,delta), where
// delta is the smallest within-row circular distance. No transpose is used.
std::array<int, 9> used{};
std::array<int, 12> sets{};
std::array<std::array<int, 12>, 12> boxes{};
int minimum_gap;
void enumerate_plane(int step) {
  if (step == q) {
    test_plane();
    return;
  }
  int a = (2 * step) % q;
  for (int b = 0; b < q; ++b)
    for (int c = b; c < q; ++c) {
      if (step == 0 && (b || c != minimum_gap))
        continue;
      if (std::min(c - b, q + b - c) < minimum_gap)
        continue;
      if (used[b] >= 2 || used[c] + (b == c) >= 2)
        continue;
      bool valid = true;
      for (int i = 0; i < 12; ++i)
        if (sets[i] & (1 << a))
          for (int j = 0; j < 12; ++j) {
            int inc = ((sets[j] >> b) & 1) + ((sets[j] >> c) & 1);
            if (boxes[i][j] + inc > 4)
              valid = false;
          }
      if (!valid)
        continue;
      y[2 * a] = b;
      y[2 * a + 1] = c;
      ++used[b];
      ++used[c];
      for (int i = 0; i < 12; ++i)
        if (sets[i] & (1 << a))
          for (int j = 0; j < 12; ++j)
            boxes[i][j] += ((sets[j] >> b) & 1) + ((sets[j] >> c) & 1);
      enumerate_plane(step + 1);
      for (int i = 0; i < 12; ++i)
        if (sets[i] & (1 << a))
          for (int j = 0; j < 12; ++j)
            boxes[i][j] -= ((sets[j] >> b) & 1) + ((sets[j] >> c) & 1);
      --used[b];
      --used[c];
    }
}
} // namespace

int main() {
  try {
    for (int i = 0; i < n; ++i)
      x[i] = i / 2;
    for (int i = 0; i < q; ++i)
      for (int j = 0; j < 4; ++j)
        sets[i] |= 1 << ((i + 2 * j) % q);
    for (int i = 0; i < 3; ++i)
      for (int j = 0; j < 3; ++j)
        sets[9 + i] |= 1 << (i + 3 * j);
    for (minimum_gap = 0; minimum_gap <= 4; ++minimum_gap)
      enumerate_plane(0);
    std::cerr << "planes " << matrices << "; panels " << sets8 << "; cycles "
              << cycles << "; candidates " << triples << "; templates "
              << reps.size() << "\n";
    for (const auto &t : reps) {
      for (int k : t)
        std::cout << k / 81 << k / 9 % 9 << k % 9;
      std::cout << "\n";
    }
    return 0;
  } catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}
