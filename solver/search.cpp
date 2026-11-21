#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <queue>
#include <random>
#include <regex>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace std;

using Clock = chrono::steady_clock;

static inline bool time_up(Clock::time_point deadline) {
    return Clock::now() >= deadline;
}

static inline bool is_acute_triple(uint32_t x, uint32_t y, uint32_t z) {
    uint32_t xy = x ^ y;
    uint32_t yz = y ^ z;
    uint32_t xz = x ^ z;
    return ((xy & xz) != 0) && ((xy & yz) != 0) && ((xz & yz) != 0);
}

static bool verify_acute(int n, const vector<uint32_t>& pts) {
    uint32_t lim = (n >= 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    unordered_set<uint32_t> seen;
    seen.reserve(pts.size() * 2 + 16);
    for (uint32_t p : pts) {
        if (n < 32 && p > lim) return false;
        if (!seen.insert(p).second) return false;
    }
    int m = (int)pts.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            uint32_t ij = pts[i] ^ pts[j];
            for (int k = j + 1; k < m; ++k) {
                uint32_t ik = pts[i] ^ pts[k];
                uint32_t jk = pts[j] ^ pts[k];
                if ((ij & ik) == 0 || (ij & jk) == 0 || (ik & jk) == 0) return false;
            }
        }
    }
    return true;
}

static vector<pair<int, vector<uint32_t>>> load_lean_witnesses(const string& path) {
    ifstream in(path);
    vector<pair<int, vector<uint32_t>>> out;
    if (!in) return out;
    string content((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
    regex def_re(R"(def \w*Masks(\d+)\s*:\s*List Nat\s*:=\s*\[([\s\S]*?)\])");
    for (auto it = sregex_iterator(content.begin(), content.end(), def_re);
         it != sregex_iterator(); ++it) {
        int n = stoi((*it)[1]);
        string body = (*it)[2];
        vector<uint32_t> masks;
        regex num_re(R"(\d+)");
        for (auto nit = sregex_iterator(body.begin(), body.end(), num_re);
             nit != sregex_iterator(); ++nit) {
            masks.push_back((uint32_t)stoul((*nit)[0]));
        }
        if (!masks.empty() && verify_acute(n, masks)) {
            out.push_back({n, masks});
        }
    }
    return out;
}

struct BipartiteState {
    int n = 0;
    vector<uint32_t> base;
    vector<vector<int>> adj;
    vector<int> comp;
    vector<int> parity;
    int num_comps = 0;

    static void build_graph_edges(const vector<uint32_t>& pts, vector<vector<int>>& out_adj) {
        int m = (int)pts.size();
        out_adj.assign(m, {});
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                uint32_t ij = pts[i] ^ pts[j];
                if ((ij & (ij - 1)) == 0) {
                    out_adj[i].push_back(j);
                    out_adj[j].push_back(i);
                }
                for (int k = j + 1; k < m; ++k) {
                    uint32_t ik = pts[i] ^ pts[k];
                    uint32_t jk = pts[j] ^ pts[k];
                    if ((ij & ik) == 0) {
                        out_adj[i].push_back(j); out_adj[j].push_back(i);
                        out_adj[i].push_back(k); out_adj[k].push_back(i);
                    }
                    if ((ij & jk) == 0) {
                        out_adj[j].push_back(i); out_adj[i].push_back(j);
                        out_adj[j].push_back(k); out_adj[k].push_back(j);
                    }
                    if ((ik & jk) == 0) {
                        out_adj[k].push_back(i); out_adj[i].push_back(k);
                        out_adj[k].push_back(j); out_adj[j].push_back(k);
                    }
                }
            }
        }
        for (int i = 0; i < m; ++i) {
            auto& v = out_adj[i];
            sort(v.begin(), v.end());
            v.erase(unique(v.begin(), v.end()), v.end());
        }
    }

    bool rebuild(int dim, vector<uint32_t> pts) {
        n = dim;
        base = move(pts);
        int m = (int)base.size();
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                if (base[i] == base[j]) return false;
            }
        }
        build_graph_edges(base, adj);
        return color_components();
    }

    bool color_components() {
        int m = (int)base.size();
        comp.assign(m, -1);
        parity.assign(m, 0);
        num_comps = 0;
        for (int s = 0; s < m; ++s) {
            if (comp[s] != -1) continue;
            int cid = num_comps++;
            comp[s] = cid;
            parity[s] = 0;
            queue<int> q;
            q.push(s);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int v : adj[u]) {
                    if (comp[v] == -1) {
                        comp[v] = cid;
                        parity[v] = parity[u] ^ 1;
                        q.push(v);
                    } else if (parity[v] == parity[u]) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    // Returns how many vertices in `base` participate in odd cycles when `z` is added,
    // accumulating per-vertex cycle-participation counts in `odd_hits`.
    // Returns 0 if `z` can be added while keeping G(base U {z}) bipartite.
    int accumulate_odd_cycle_hits(uint32_t z, vector<int>& odd_hits) const {
        int m = (int)base.size();
        for (int i = 0; i < m; ++i) {
            if (base[i] == z) return -1;
        }
        vector<vector<int>> g = adj;
        g.resize(m + 1);
        int znode = m;
        for (int i = 0; i < m; ++i) {
            uint32_t zi = z ^ base[i];
            if ((zi & (zi - 1)) == 0) {
                g[i].push_back(znode);
                g[znode].push_back(i);
            }
            for (int j = i + 1; j < m; ++j) {
                uint32_t zj = z ^ base[j];
                uint32_t ij = base[i] ^ base[j];
                if ((zi & zj) == 0) {
                    g[i].push_back(znode); g[znode].push_back(i);
                    g[j].push_back(znode); g[znode].push_back(j);
                }
                if ((zi & ij) == 0) {
                    g[i].push_back(znode); g[znode].push_back(i);
                    g[i].push_back(j); g[j].push_back(i);
                }
                if ((zj & ij) == 0) {
                    g[j].push_back(znode); g[znode].push_back(j);
                    g[i].push_back(j); g[j].push_back(i);
                }
            }
        }
        for (int i = 0; i <= m; ++i) {
            sort(g[i].begin(), g[i].end());
            g[i].erase(unique(g[i].begin(), g[i].end()), g[i].end());
        }
        vector<int> vis(m + 1, 0), par(m + 1, -1), depth(m + 1, 0), pcol(m + 1, 0);
        int conflicts = 0;
        queue<int> q;
        // Start BFS from znode so short odd cycles through z are discovered immediately.
        vis[znode] = 1;
        q.push(znode);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : g[u]) {
                if (!vis[v]) {
                    vis[v] = 1;
                    par[v] = u;
                    depth[v] = depth[u] + 1;
                    pcol[v] = pcol[u] ^ 1;
                    q.push(v);
                } else if (pcol[v] == pcol[u] && u < v) {
                    conflicts++;
                    int a = u, b = v;
                    while (depth[a] > depth[b]) {
                        if (a >= 0 && (size_t)a < odd_hits.size()) odd_hits[a]++;
                        a = par[a];
                    }
                    while (depth[b] > depth[a]) {
                        if (b >= 0 && (size_t)b < odd_hits.size()) odd_hits[b]++;
                        b = par[b];
                    }
                    while (a != b) {
                        if (a >= 0 && (size_t)a < odd_hits.size()) odd_hits[a]++;
                        if (b >= 0 && (size_t)b < odd_hits.size()) odd_hits[b]++;
                        a = par[a];
                        b = par[b];
                    }
                    if (a >= 0 && (size_t)a < odd_hits.size()) odd_hits[a]++;
                }
            }
        }
        return conflicts;
    }

    // Peel vertices participating in odd cycles from `pts` until G(pts) becomes 2-colorable.
    static vector<uint32_t> peel_odd_cycles(int dim, vector<uint32_t> pts, int protect_tail,
                                            mt19937_64& rng) {
        unordered_set<uint32_t> keep_set;
        for (int i = max(0, (int)pts.size() - protect_tail); i < (int)pts.size(); ++i) {
            keep_set.insert(pts[i]);
        }
        sort(pts.begin(), pts.end());
        pts.erase(unique(pts.begin(), pts.end()), pts.end());
        while (pts.size() >= 3) {
            int m = (int)pts.size();
            vector<vector<int>> g;
            build_graph_edges(pts, g);
            vector<int> vis(m, 0), par(m, -1), depth(m, 0), pcol(m, 0), hits(m, 0);
            int conflicts = 0;
            for (int s = 0; s < m; ++s) {
                if (vis[s]) continue;
                vis[s] = 1;
                queue<int> q;
                q.push(s);
                while (!q.empty()) {
                    int u = q.front(); q.pop();
                    for (int v : g[u]) {
                        if (!vis[v]) {
                            vis[v] = 1;
                            par[v] = u;
                            depth[v] = depth[u] + 1;
                            pcol[v] = pcol[u] ^ 1;
                            q.push(v);
                        } else if (pcol[v] == pcol[u] && u < v) {
                            conflicts++;
                            int a = u, b = v;
                            while (depth[a] > depth[b]) { hits[a]++; a = par[a]; }
                            while (depth[b] > depth[a]) { hits[b]++; b = par[b]; }
                            while (a != b) { hits[a]++; hits[b]++; a = par[a]; b = par[b]; }
                            if (a >= 0) hits[a]++;
                        }
                    }
                }
            }
            if (conflicts == 0) {
                BipartiteState bs;
                if (bs.rebuild(dim, pts)) return pts;
            }
            int drop_idx = -1;
            double best_score = -1e18;
            for (int i = 0; i < m; ++i) {
                if (hits[i] == 0 && g[i].empty()) continue;
                double sc = hits[i] * 16.0 + (double)g[i].size() * 0.25 + (keep_set.count(pts[i]) ? -4.0 : 0.0);
                if (hits[i] > 0) sc += (rng() % 100) * 0.005;
                if (hits[i] > 0 && sc > best_score) {
                    best_score = sc;
                    drop_idx = i;
                }
            }
            if (drop_idx == -1) {
                // Fallback if residual non-bipartite cycle was not flagged via u < v
                for (int i = 0; i < m; ++i) {
                    if (!g[i].empty() && (drop_idx == -1 || g[i].size() > g[drop_idx].size())) {
                        drop_idx = i;
                    }
                }
            }
            if (drop_idx == -1) break;
            pts.erase(pts.begin() + drop_idx);
        }
        return pts;
    }

    bool try_add(uint32_t z, bool commit = true) {
        int m = (int)base.size();
        for (int i = 0; i < m; ++i) if (base[i] == z) return false;

        int N = num_comps + 1;
        vector<int> uf(N), dist(N, 0);
        iota(uf.begin(), uf.end(), 0);
        auto find_p = [&](int x) {
            int p = 0, r = x;
            while (uf[r] != r) { p ^= dist[r]; r = uf[r]; }
            int p0 = p;
            while (uf[x] != r) {
                int nxt = uf[x];
                int d = dist[x];
                uf[x] = r;
                dist[x] = p;
                p ^= d;
                x = nxt;
            }
            return make_pair(r, p0);
        };
        auto add_eq = [&](int u, int v, int want_diff) -> bool {
            auto [ru, pu] = find_p(u);
            auto [rv, pv] = find_p(v);
            if (ru == rv) return ((pu ^ pv) == want_diff);
            uf[ru] = rv;
            dist[ru] = pu ^ pv ^ want_diff;
            return true;
        };

        vector<pair<int, int>> new_edges_to_z;
        vector<pair<int, int>> new_edges_ij;
        int znode = num_comps;
        for (int i = 0; i < m; ++i) {
            uint32_t zi = z ^ base[i];
            if ((zi & (zi - 1)) == 0) {
                if (!add_eq(comp[i], znode, parity[i] ^ 1)) return false;
                if (commit) new_edges_to_z.push_back({i, 1});
            }
            for (int j = i + 1; j < m; ++j) {
                uint32_t zj = z ^ base[j];
                uint32_t ij = base[i] ^ base[j];
                if ((zi & zj) == 0) {
                    if (!add_eq(comp[i], znode, parity[i] ^ 1)) return false;
                    if (!add_eq(comp[j], znode, parity[j] ^ 1)) return false;
                    if (commit) {
                        new_edges_to_z.push_back({i, 1});
                        new_edges_to_z.push_back({j, 1});
                    }
                }
                if ((zi & ij) == 0) {
                    if (!add_eq(comp[i], znode, parity[i] ^ 1)) return false;
                    if (!add_eq(comp[i], comp[j], parity[i] ^ parity[j] ^ 1)) return false;
                    if (commit) {
                        new_edges_to_z.push_back({i, 1});
                        new_edges_ij.push_back({i, j});
                    }
                }
                if ((zj & ij) == 0) {
                    if (!add_eq(comp[j], znode, parity[j] ^ 1)) return false;
                    if (!add_eq(comp[i], comp[j], parity[i] ^ parity[j] ^ 1)) return false;
                    if (commit) {
                        new_edges_to_z.push_back({j, 1});
                        new_edges_ij.push_back({i, j});
                    }
                }
            }
        }
        if (!commit) return true;
        auto saved_base = base;
        auto saved_adj = adj;
        auto saved_comp = comp;
        auto saved_parity = parity;
        int saved_comps = num_comps;

        int z_idx = (int)base.size();
        base.push_back(z);
        adj.emplace_back();
        for (auto [u, _] : new_edges_to_z) {
            adj[u].push_back(z_idx);
            adj[z_idx].push_back(u);
        }
        for (auto [u, v] : new_edges_ij) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
        if (!color_components()) {
            base = move(saved_base);
            adj = move(saved_adj);
            comp = move(saved_comp);
            parity = move(saved_parity);
            num_comps = saved_comps;
            return false;
        }
        return true;
    }

    vector<uint32_t> extract_lifted() const {
        vector<uint32_t> out(base.size());
        for (size_t i = 0; i < base.size(); ++i) {
            out[i] = base[i] | ((uint32_t)parity[i] << n);
        }
        return out;
    }
};

static inline uint32_t drop_coord(uint32_t x, int coord) {
    uint32_t low = x & ((1u << coord) - 1u);
    uint32_t high = (x >> (coord + 1)) << coord;
    return low | high;
}

static inline uint32_t insert_coord(uint32_t x, int coord, int bit) {
    uint32_t low = x & ((1u << coord) - 1u);
    uint32_t high = (x >> coord) << (coord + 1);
    return low | ((uint32_t)bit << coord) | high;
}

static inline bool can_append(const vector<uint32_t>& S, uint32_t cand) {
    int m = (int)S.size();
    for (int i = 0; i < m; ++i) {
        if (S[i] == cand) return false;
        uint32_t ci = cand ^ S[i];
        if ((ci & (ci - 1)) == 0 && m >= 2) return false;
        for (int j = i + 1; j < m; ++j) {
            uint32_t cj = cand ^ S[j];
            uint32_t ij = S[i] ^ S[j];
            if ((ci & cj) == 0 || (ci & ij) == 0 || (cj & ij) == 0) return false;
        }
    }
    return true;
}

static vector<uint32_t> build_candidate_pool(int base_n, const vector<uint32_t>& init_proj,
                                             mt19937_64& rng, int sample_limit,
                                             bool exhaustive_small, bool all_w2) {
    unordered_set<uint32_t> in_cur(init_proj.begin(), init_proj.end());
    vector<uint32_t> cands;
    uint32_t mask_all = (base_n >= 32) ? 0xFFFFFFFFu : ((1u << base_n) - 1u);
    if (base_n <= 15 && (exhaustive_small || sample_limit >= (1 << base_n) / 2)) {
        cands.reserve(1u << base_n);
        for (uint32_t x = 0; x < (1u << base_n); ++x) {
            if (!in_cur.count(x)) cands.push_back(x);
        }
    } else {
        unordered_set<uint32_t> seen = in_cur;
        seen.reserve(sample_limit * 2 + 4096);
        cands.reserve(sample_limit + 4096);
        for (uint32_t x : init_proj) {
            for (int b = 0; b < base_n; ++b) {
                uint32_t y = x ^ (1u << b);
                if (seen.insert(y).second) cands.push_back(y);
            }
            if (all_w2) {
                for (int b1 = 0; b1 < base_n; ++b1) {
                    for (int b2 = b1 + 1; b2 < base_n; ++b2) {
                        uint32_t y = x ^ (1u << b1) ^ (1u << b2);
                        if (seen.insert(y).second) cands.push_back(y);
                    }
                }
            }
        }
        // Parallelogram XOR recombinations x ^ y ^ z and local weight-2/3 perturbations
        int recomb_budget = min(sample_limit / 3, 6000);
        for (int s = 0; s < recomb_budget && init_proj.size() >= 3; ++s) {
            uint32_t a = init_proj[rng() % init_proj.size()];
            uint32_t b = init_proj[rng() % init_proj.size()];
            uint32_t c = init_proj[rng() % init_proj.size()];
            uint32_t y = a ^ b ^ c;
            if (seen.insert(y).second) cands.push_back(y);
        }
        if (!all_w2) {
            int local_budget = sample_limit / 2;
            for (int s = 0; s < local_budget && !init_proj.empty(); ++s) {
                uint32_t x = init_proj[rng() % init_proj.size()];
                int b1 = (int)(rng() % base_n);
                int b2 = (int)(rng() % base_n);
                uint32_t y = x ^ (1u << b1) ^ (1u << b2);
                if (rng() % 3 == 0) y ^= (1u << (rng() % base_n));
                if (rng() % 5 == 0) y ^= (1u << (rng() % base_n));
                if (seen.insert(y).second) cands.push_back(y);
            }
        }
        uint64_t space = (base_n >= 32) ? (1ULL << 32) : (1ULL << base_n);
        uint64_t rem_avail = (space > seen.size()) ? (space - seen.size()) : 0ULL;
        int target = (int)min<uint64_t>((uint64_t)sample_limit, (uint64_t)cands.size() + rem_avail);
        while ((int)cands.size() < target) {
            uint32_t y = (uint32_t)(rng() & mask_all);
            if (seen.insert(y).second) cands.push_back(y);
        }
    }
    shuffle(cands.begin(), cands.end(), rng);
    if ((int)cands.size() > sample_limit && !(exhaustive_small && base_n <= 15)) {
        cands.resize(sample_limit);
    }
    return cands;
}

static vector<uint32_t> lns_extend(int n, vector<uint32_t> S, mt19937_64& rng,
                                   int iters, int pool_samples,
                                   Clock::time_point deadline) {
    uint32_t mask_all = (n >= 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    vector<uint32_t> best = S;
    vector<uint32_t> all_pts;
    if (n <= 15) {
        all_pts.resize(1u << n);
        iota(all_pts.begin(), all_pts.end(), 0u);
    }
    for (int it = 0; it < iters; ++it) {
        if (time_up(deadline)) break;
        vector<uint32_t> cur = best;
        if (it > 0 && cur.size() > 6) {
            int rem_k = 1 + (int)(rng() % min(4, max(1, (int)cur.size() / 6)));
            for (int r = 0; r < rem_k; ++r) {
                int pos = (int)(rng() % cur.size());
                cur[pos] = cur.back();
                cur.pop_back();
            }
        }
        vector<uint32_t> cands;
        if (n <= 15) {
            cands = all_pts;
            shuffle(cands.begin(), cands.end(), rng);
            if ((int)cands.size() > pool_samples) cands.resize(pool_samples);
        } else {
            unordered_set<uint32_t> seen(cur.begin(), cur.end());
            cands.reserve(pool_samples + 1024);
            for (int s = 0; s < pool_samples / 2; ++s) {
                uint32_t base = cur[rng() % cur.size()];
                int b1 = (int)(rng() % n);
                int b2 = (int)(rng() % n);
                uint32_t y = (b1 == b2) ? (base ^ (1u << b1)) : (base ^ (1u << b1) ^ (1u << b2));
                if (seen.insert(y).second) cands.push_back(y);
            }
            uint64_t space = (n >= 32) ? (1ULL << 32) : (1ULL << n);
            uint64_t rem_avail = (space > seen.size()) ? (space - seen.size()) : 0ULL;
            int target = (int)min<uint64_t>((uint64_t)pool_samples, (uint64_t)cands.size() + rem_avail);
            while ((int)cands.size() < target) {
                uint32_t y = (uint32_t)(rng() & mask_all);
                if (seen.insert(y).second) cands.push_back(y);
            }
            shuffle(cands.begin(), cands.end(), rng);
        }
        for (uint32_t z : cands) {
            if (can_append(cur, z)) cur.push_back(z);
        }
        if (cur.size() > best.size() && verify_acute(n, cur)) {
            best = move(cur);
        } else if (cur.size() == best.size() && (rng() % 3 == 0) && verify_acute(n, cur)) {
            best = move(cur);
        }
    }
    return best;
}

static vector<uint32_t> bipartite_fill(int base_n, const vector<uint32_t>& init_proj,
                                       mt19937_64& rng, int sample_limit, bool exhaustive_small,
                                       bool all_w2, Clock::time_point deadline) {
    BipartiteState bs;
    if (!bs.rebuild(base_n, init_proj)) return {};
    vector<uint32_t> cands = build_candidate_pool(base_n, init_proj, rng, sample_limit,
                                                  exhaustive_small, all_w2);
    int limit = min((int)cands.size(), max(sample_limit, (exhaustive_small && base_n <= 15) ? (1 << base_n) : sample_limit));
    for (int i = 0; i < limit; ++i) {
        if ((i & 127) == 0 && time_up(deadline)) break;
        bs.try_add(cands[i], true);
    }
    return bs.extract_lifted();
}

// Conflict-guided destroy-and-repair in base dimension `base_n`:
// 1. Sample candidate points and score how many odd cycles they induce against `init_proj`.
// 2. Accumulate vertex-level odd-cycle participation hits from near-miss candidates.
// 3. Drop 1..k highest-conflict vertices (with small random tie-break), force-insert top
//    near-miss candidates, peel any remaining odd cycles, and fill greedily via BipartiteState.
static vector<uint32_t> conflict_guided_repair(int base_n, const vector<uint32_t>& init_proj,
                                               mt19937_64& rng, int probe_budget,
                                               int fill_limit, int drop_k,
                                               Clock::time_point deadline) {
    BipartiteState bs;
    if (!bs.rebuild(base_n, init_proj)) return {};

    vector<uint32_t> probes = build_candidate_pool(base_n, init_proj, rng, probe_budget,
                                                   false, base_n <= 20);
    int m = (int)init_proj.size();
    vector<int> odd_hits(m, 0);
    vector<pair<int, uint32_t>> near_misses;
    near_misses.reserve(probes.size());

    int max_probes = min((int)probes.size(), probe_budget);
    for (int i = 0; i < max_probes; ++i) {
        if ((i & 63) == 0 && time_up(deadline)) break;
        int c = bs.accumulate_odd_cycle_hits(probes[i], odd_hits);
        if (c == 0) {
            bs.try_add(probes[i], true);
        } else if (c > 0 && c <= 12) {
            near_misses.push_back({c, probes[i]});
        }
    }

    if (bs.base.size() > init_proj.size() && bs.base.size() > (size_t)m) {
        return bs.extract_lifted();
    }

    // Rank current vertices by odd-cycle conflict participation (+ graph degree tie-break)
    vector<int> order(m);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) {
        int sa = odd_hits[a] * 8 + (int)bs.adj[a].size();
        int sb = odd_hits[b] * 8 + (int)bs.adj[b].size();
        return sa > sb;
    });

    vector<bool> drop(m, false);
    int actual_drop = min(drop_k, max(1, m - 4));
    int top_pool = min(m, max(actual_drop * 3, 6));
    for (int r = 0; r < actual_drop; ++r) {
        int pick = order[rng() % top_pool];
        drop[pick] = true;
    }

    vector<uint32_t> pruned;
    pruned.reserve(m + 8);
    for (int i = 0; i < m; ++i) {
        if (!drop[i]) pruned.push_back(init_proj[i]);
    }

    // Add a couple of near-miss points and peel any remaining odd cycles
    if (!near_misses.empty()) {
        sort(near_misses.begin(), near_misses.end(),
             [](const auto& a, const auto& b) { return a.first < b.first; });
        int inject_cap = min((int)near_misses.size(), actual_drop + 2);
        int extra = min(2, inject_cap);
        for (int e = 0; e < extra; ++e) {
            int idx = (int)(rng() % inject_cap);
            pruned.push_back(near_misses[idx].second);
        }
        pruned = BipartiteState::peel_odd_cycles(base_n, move(pruned), extra, rng);
    }

    return bipartite_fill(base_n, pruned, rng, fill_limit, (base_n <= 15), false, deadline);
}

struct SharedState {
    mutex mtx;
    vector<vector<vector<uint32_t>>> pools;
    vector<vector<uint32_t>> best;
    string out_json;
    int max_n;
    static constexpr size_t MAX_POOL = 8;

    explicit SharedState(int maxN, const string& jsonPath)
        : pools(32), best(32), out_json(jsonPath), max_n(maxN) {}

    bool register_candidate(int dim, const vector<uint32_t>& cand, const string& tag = "") {
        if (dim < 0 || dim >= 32 || cand.empty()) return false;
        if (!verify_acute(dim, cand)) return false;

        vector<uint32_t> sorted_cand = cand;
        sort(sorted_cand.begin(), sorted_cand.end());

        lock_guard<mutex> lk(mtx);
        auto& pool = pools[dim];
        bool duplicate = false;
        for (const auto& existing : pool) {
            if (existing == sorted_cand) {
                duplicate = true;
                break;
            }
        }
        if (!duplicate) {
            pool.push_back(sorted_cand);
            sort(pool.begin(), pool.end(), [](const auto& a, const auto& b) {
                if (a.size() != b.size()) return a.size() > b.size();
                return a < b;
            });
            if (pool.size() > MAX_POOL) pool.resize(MAX_POOL);
        }

        if (sorted_cand.size() > best[dim].size()) {
            best[dim] = sorted_cand;
            if (!tag.empty()) {
                cerr << "  [" << tag << " n=" << dim << "] new size "
                     << best[dim].size() << "\n";
            }
            save_json_unlocked();
            return true;
        }
        return false;
    }

    vector<vector<uint32_t>> get_pool(int dim) {
        lock_guard<mutex> lk(mtx);
        return pools[dim];
    }

    vector<uint32_t> get_best(int dim) {
        lock_guard<mutex> lk(mtx);
        return best[dim];
    }

    void save_json_unlocked() const {
        if (out_json.empty()) return;
        vector<pair<int, vector<uint32_t>>> recs;
        for (int n = 11; n <= max_n; ++n) {
            if (!best[n].empty()) recs.push_back({n, best[n]});
        }
        ofstream out(out_json);
        out << "[\n";
        for (size_t i = 0; i < recs.size(); ++i) {
            const auto& [n, masks] = recs[i];
            out << "  {\"n\": " << n << ", \"size\": " << masks.size() << ", \"masks\": [";
            for (size_t j = 0; j < masks.size(); ++j) {
                if (j) out << ", ";
                out << masks[j];
            }
            out << "]}";
            if (i + 1 < recs.size()) out << ",";
            out << "\n";
        }
        out << "]\n";
    }
};

static void optimize_dim_worker(int dim, int worker_id, int pass, SharedState& shared,
                                Clock::time_point deadline) {
    mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (uint64_t)(dim * 131 + pass * 997 + worker_id * 7919));
    int base_n = dim - 1;
    int fill_samples = (dim <= 16) ? 32768 : (dim <= 19 ? 20000 : (dim <= 23 ? 16000 : 12000));
    int iters = (dim <= 18) ? 20 : (dim <= 22 ? 14 : 10);

    // 1. Lift directly from multi-seed pool of base_n -> dim
    auto prev_pool = shared.get_pool(base_n);
    if (!prev_pool.empty()) {
        for (int it = 0; it < iters; ++it) {
            if (time_up(deadline)) break;
            const auto& seed_prev = prev_pool[(it + worker_id) % prev_pool.size()];
            vector<uint32_t> sub = seed_prev;
            if (it == 0 && worker_id == 0) {
                auto lifted = bipartite_fill(base_n, sub, rng,
                                             max(fill_samples, 40000),
                                             (base_n <= 15), (base_n <= 19), deadline);
                shared.register_candidate(dim, lifted, "lift base=" + to_string(base_n));
            } else if (it % 3 == 1 && sub.size() > 8) {
                // Conflict-guided pruning of base seed before lifting
                int drop_k = 1 + (int)(rng() % 3);
                int probe_cap = (dim <= 19) ? 1400 : 900;
                auto lifted = conflict_guided_repair(base_n, sub, rng, probe_cap, fill_samples,
                                                     drop_k, deadline);
                shared.register_candidate(dim, lifted, "cg-lift base=" + to_string(base_n));
            } else {
                int dels = (it % 4 == 0) ? 0 : (1 + (int)(rng() % 4));
                for (int r = 0; r < dels && sub.size() > 6; ++r) {
                    int pos = (int)(rng() % sub.size());
                    sub[pos] = sub.back();
                    sub.pop_back();
                }
                auto lifted = bipartite_fill(base_n, sub, rng, fill_samples,
                                             (base_n <= 15 && it < 2), false, deadline);
                shared.register_candidate(dim, lifted, "lift base=" + to_string(base_n));
            }
        }
    }

    // 2. Exhaustive + randomized coordinate projection destroy-and-repair in `dim`
    auto cur_pool = shared.get_pool(dim);
    if (!cur_pool.empty()) {
        vector<int> coords(dim);
        iota(coords.begin(), coords.end(), 0);
        shuffle(coords.begin(), coords.end(), rng);

        int proj_passes = max(dim, iters * 2);
        for (int p = 0; p < proj_passes; ++p) {
            if (time_up(deadline)) break;
            cur_pool = shared.get_pool(dim);
            if (cur_pool.empty()) break;
            const auto& seed_cur = cur_pool[(p + worker_id) % cur_pool.size()];
            if (seed_cur.size() <= 6) continue;

            int coord = coords[p % dim];
            vector<uint32_t> proj;
            proj.reserve(seed_cur.size());
            for (uint32_t x : seed_cur) proj.push_back(drop_coord(x, coord));

            vector<uint32_t> cand_raw;
            if (p % 3 == 0) {
                int drop_k = 1 + (int)(rng() % 3);
                int probe_cap = (dim <= 19) ? 1400 : 900;
                cand_raw = conflict_guided_repair(base_n, proj, rng, probe_cap, fill_samples,
                                                  drop_k, deadline);
            } else {
                int dels = (p % 4 == 1) ? 1 : (1 + (int)(rng() % 3));
                for (int r = 0; r < dels && proj.size() > 4; ++r) {
                    int pos = (int)(rng() % proj.size());
                    proj[pos] = proj.back();
                    proj.pop_back();
                }
                cand_raw = bipartite_fill(base_n, proj, rng, fill_samples, false, false, deadline);
            }

            if (cand_raw.empty()) continue;
            vector<uint32_t> rebuilt;
            rebuilt.reserve(cand_raw.size());
            uint32_t base_mask = (1u << base_n) - 1u;
            for (uint32_t y : cand_raw) {
                uint32_t low = y & base_mask;
                int bit = (int)(y >> base_n);
                rebuilt.push_back(insert_coord(low, coord, bit));
            }
            shared.register_candidate(dim, rebuilt, "proj-fill drop=" + to_string(coord));
        }
    }

    auto best_cur = shared.get_best(dim);
    if (!best_cur.empty() && !time_up(deadline)) {
        auto ex = lns_extend(dim, best_cur, rng, 20, 6000, deadline);
        shared.register_candidate(dim, ex, "lns-extend");
    }
}

int main(int argc, char** argv) {
    vector<string> seed_files = {
        "lean/cubic-acute-sets/CubicAcuteSets/Witnesses.lean",
        "lean/cubic-acute-sets/CubicAcuteSets/Records.lean",
        "lean/cubic-acute-sets/CubicAcuteSets/RecordsII.lean"
    };
    bool custom_witness_arg = false;
    string out_json = "/tmp/solver_records.json";
    int seconds = 60;
    int max_n = 26;
    int threads = (int)max(1u, min(4u, thread::hardware_concurrency()));

    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--witnesses" && i + 1 < argc) {
            if (!custom_witness_arg) {
                seed_files.clear();
                custom_witness_arg = true;
            }
            seed_files.push_back(argv[++i]);
        } else if (arg == "--seed-file" && i + 1 < argc) {
            seed_files.push_back(argv[++i]);
        } else if (arg == "--out" && i + 1 < argc) {
            out_json = argv[++i];
        } else if (arg == "--seconds" && i + 1 < argc) {
            seconds = stoi(argv[++i]);
        } else if (arg == "--max-n" && i + 1 < argc) {
            max_n = stoi(argv[++i]);
        } else if (arg == "--threads" && i + 1 < argc) {
            threads = max(1, stoi(argv[++i]));
        }
    }

    SharedState shared(max_n, out_json);
    for (const auto& path : seed_files) {
        auto seeds = load_lean_witnesses(path);
        for (const auto& [n, m] : seeds) {
            shared.register_candidate(n, m);
        }
    }

    {
        lock_guard<mutex> lk(shared.mtx);
        cerr << "Loaded initial best sizes:";
        for (int n = 14; n <= max_n; ++n) {
            if (!shared.best[n].empty()) {
                cerr << " " << n << ":" << shared.best[n].size();
            }
        }
        cerr << " (threads=" << threads << ")\n";
    }

    auto start = Clock::now();
    auto global_deadline = start + chrono::seconds(seconds);

    // Phase 1: Quick local search on n = 11..15 (up to 4s total).
    auto phase1_deadline = min(global_deadline, start + chrono::seconds(min(4, seconds / 8)));
    for (int n = 11; n <= 15; ++n) {
        if (Clock::now() >= phase1_deadline) break;
        auto cur = shared.get_best(n);
        if (cur.empty()) continue;
        mt19937_64 rng(999 + n);
        auto dim_deadline = min(phase1_deadline, Clock::now() + chrono::seconds(1));
        auto ex = lns_extend(n, cur, rng, 80, min(1 << n, 8192), dim_deadline);
        shared.register_candidate(n, ex, "lns-small");
    }

    // Phase 2: Multi-pass iterated bipartite lift + conflict-guided projection refill on n = 16..max_n.
    int total_dims = max(1, max_n - 15);
    for (int pass = 0; pass < 6; ++pass) {
        if (time_up(global_deadline)) break;
        for (int n = 16; n <= max_n; ++n) {
            if (time_up(global_deadline)) break;
            if (shared.get_best(n - 1).empty()) continue;

            // Bevan +2 seed from n - 2 -> n
            auto prev2 = shared.get_best(n - 2);
            if (!prev2.empty()) {
                vector<uint32_t> bev;
                bev.reserve(prev2.size() + 1);
                bev.push_back(prev2[0] | (1u << (n - 2)));
                bev.push_back(prev2[0] | (1u << (n - 1)));
                for (size_t i = 1; i < prev2.size(); ++i) bev.push_back(prev2[i]);
                shared.register_candidate(n, bev, "bevan+2 base=" + to_string(n - 2));
            }

            long long rem_ms = chrono::duration_cast<chrono::milliseconds>(global_deadline - Clock::now()).count();
            if (rem_ms <= 0) break;
            long long base_slice_ms = max(1200LL, (long long)(seconds * 1000LL) / (total_dims * 3));
            long long slice_ms = min(rem_ms, (pass == 0) ? max(2500LL, base_slice_ms) : base_slice_ms);
            auto dim_deadline = Clock::now() + chrono::milliseconds(slice_ms);

            if (threads <= 1) {
                optimize_dim_worker(n, 0, pass, shared, dim_deadline);
            } else {
                vector<thread> workers;
                workers.reserve(threads);
                for (int t = 0; t < threads; ++t) {
                    workers.emplace_back(optimize_dim_worker, n, t, pass, ref(shared), dim_deadline);
                }
                for (auto& w : workers) w.join();
            }
        }
    }

    {
        lock_guard<mutex> lk(shared.mtx);
        shared.save_json_unlocked();
        for (int n = 11; n <= max_n; ++n) {
            if (!shared.best[n].empty()) {
                cout << "Best n=" << n << ": |S|=" << shared.best[n].size()
                     << " verified=" << verify_acute(n, shared.best[n]) << "\n";
            }
        }
    }
    return 0;
}

