/* Fast exact graph6 filter for planar {W3, W4, W5}-free penny-graph research.
 *
 * Reads graph6 lines on stdin (for n <= 32), filters:
 *   1. No W3 (= K4), no W4 (hub + 4-cycle in N(v)), no W5 (hub + 5-cycle in N(v)).
 *      (Note: checks BOTH induced and non-induced Wk subgraphs containing a k-cycle in N(v),
 *       which is exact because ANY k-cycle in N(v) forms k equilateral triangles around v!)
 *   2. Exact 3-colorability backtracking, exact 4-vertex-criticality, exact alpha <= K,
 *      exact vd3 >= K, and Tier-2 check (all <=10-vertex induced subgraphs 3-colorable).
 *
 * Modes (argv[1]):
 *   chi4_crit   : print graphs that are {W3,W4,W5}-free and 4-vertex-critical (chi=4, all v-deletions chi<=3)
 *   chi4_any    : print graphs that are {W3,W4,W5}-free and chi=4
 *   alpha_le K  : print graphs that are {W3,W4,W5}-free, chi=4, and alpha(G) <= K
 *   vd3_ge K    : print graphs that are {W3,W4,W5}-free and vd3(G) >= K (with Tier-2 flag)
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int decode_g6(const char *s, int *n_out, uint32_t adj[32]) {
    int len = (int)strlen(s);
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r')) len--;
    if (len == 0) return 0;
    int n = (unsigned char)s[0] - 63;
    if (n <= 0 || n > 32) return 0;
    *n_out = n;
    for (int i = 0; i < n; i++) adj[i] = 0;
    int pos = 1, bit = 5;
    int cur = (pos < len) ? ((unsigned char)s[pos] - 63) : 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if ((cur >> bit) & 1) {
                adj[i] |= (1u << j);
                adj[j] |= (1u << i);
            }
            if (--bit < 0) {
                bit = 5;
                pos++;
                cur = (pos < len) ? ((unsigned char)s[pos] - 63) : 0;
            }
        }
    }
    return 1;
}

static int has_deg_gt_6(int n, const uint32_t adj[32]) {
    for (int v = 0; v < n; v++) {
        if (__builtin_popcount(adj[v]) > 6) return 1;
    }
    return 0;
}

/* Check if neighborhood mask `nb` of vertex v contains a k-cycle for k in {3, 4, 5}.
 * Any k-cycle in N(v) makes v the hub of a W_k subgraph (k equilateral triangles around v,
 * impossible in R^2 for k in {3, 4, 5}!). Assumes deg(v) <= 6. */
static int has_wheel_345(int n, const uint32_t adj[32]) {
    for (int v = 0; v < n; v++) {
        uint32_t nb = adj[v];
        int deg = __builtin_popcount(nb);
        if (deg < 3) continue;
        int verts[8], nv = 0;
        uint32_t t = nb;
        while (t) {
            int u = __builtin_ctz(t);
            verts[nv++] = u;
            t &= t - 1;
        }
        /* Precompute local adjacency inside N(v) */
        uint32_t ladj[8];
        for (int i = 0; i < nv; i++) {
            ladj[i] = 0;
            for (int j = 0; j < nv; j++) {
                if (i != j && ((adj[verts[i]] >> verts[j]) & 1u)) ladj[i] |= (1u << j);
            }
        }
        /* Check C3 (= K4) */
        for (int i = 0; i < nv; i++) {
            for (int j = i + 1; j < nv; j++) {
                if (!((ladj[i] >> j) & 1u)) continue;
                uint32_t common = ladj[i] & ladj[j];
                if (common >> (j + 1)) return 1;
            }
        }
        if (nv < 4) continue;
        /* Check C4 */
        for (int i = 0; i < nv; i++) {
            for (int j = i + 1; j < nv; j++) {
                uint32_t common = ladj[i] & ladj[j];
                if (__builtin_popcount(common) >= 2) return 1;
            }
        }
        if (nv < 5) continue;
        /* Check C5: walk i - a - b - c - d - i with distinct vertices, i minimal */
        for (int i = 0; i < nv; i++) {
            uint32_t mask_hi = (~0u) << (i + 1);
            uint32_t na = ladj[i] & mask_hi;
            for (uint32_t ta = na; ta; ta &= ta - 1) {
                int a = __builtin_ctz(ta);
                uint32_t nb2 = ladj[a] & mask_hi & ~(1u << a);
                for (uint32_t tb = nb2; tb; tb &= tb - 1) {
                    int b = __builtin_ctz(tb);
                    uint32_t nc = ladj[b] & mask_hi & ~((1u << a) | (1u << b));
                    for (uint32_t tc = nc; tc; tc &= tc - 1) {
                        int c = __builtin_ctz(tc);
                        uint32_t nd = ladj[c] & ladj[i] & mask_hi & ~((1u << a) | (1u << b) | (1u << c));
                        if (nd) return 1;
                    }
                }
            }
        }
    }
    return 0;
}

/* Exact 3-colorability on induced subgraph `active` via MRV backtracking */
static int col3_dfs(int n, const uint32_t adj[32], uint32_t rem, uint32_t c0, uint32_t c1, uint32_t c2) {
    if (!rem) return 1;
    /* Pick uncolored vertex with fewest available colors */
    int best_v = -1, best_avail = 4, best_mask = 0;
    uint32_t t = rem;
    while (t) {
        int v = __builtin_ctz(t);
        t &= t - 1;
        uint32_t a = adj[v];
        int mask = 0;
        if (!(a & c0)) mask |= 1;
        if (!(a & c1)) mask |= 2;
        if (!(a & c2)) mask |= 4;
        int cnt = __builtin_popcount((unsigned)mask);
        if (cnt == 0) return 0;
        if (cnt == 1) {
            best_v = v;
            best_mask = mask;
            break;
        }
        if (cnt < best_avail) {
            best_avail = cnt;
            best_v = v;
            best_mask = mask;
        }
    }
    uint32_t nrem = rem & ~(1u << best_v);
    uint32_t vb = 1u << best_v;
    if ((best_mask & 1) && col3_dfs(n, adj, nrem, c0 | vb, c1, c2)) return 1;
    if ((best_mask & 2) && col3_dfs(n, adj, nrem, c0, c1 | vb, c2)) return 1;
    if ((best_mask & 4) && col3_dfs(n, adj, nrem, c0, c1, c2 | vb)) return 1;
    return 0;
}

static int is_3colorable_mask(int n, const uint32_t adj[32], uint32_t active) {
    if (!active) return 1;
    /* Fix first active vertex to color 0 to break S3 symmetry */
    int v0 = __builtin_ctz(active);
    uint32_t rem = active & ~(1u << v0);
    /* If v0 has an active neighbor, fix it to color 1 */
    uint32_t nb0 = adj[v0] & rem;
    if (nb0) {
        int v1 = __builtin_ctz(nb0);
        return col3_dfs(n, adj, rem & ~(1u << v1), 1u << v0, 1u << v1, 0u);
    }
    return col3_dfs(n, adj, rem, 1u << v0, 0u, 0u);
}

/* Check if alpha(G) > K (returns 1 iff an independent set of size K+1 exists) */
static int has_indep_ge(const uint32_t adj[32], uint32_t avail, int need) {
    if (need <= 0) return 1;
    if (__builtin_popcount(avail) < need) return 0;
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    if (has_indep_ge(adj, rest & ~adj[v], need - 1)) return 1;
    return has_indep_ge(adj, rest, need);
}

/* Check if vd3(G) <= budget (i.e., exists subset D of size <= budget with G - D 3-colorable) */
static int vd3_le_dfs(int n, const uint32_t adj[32], uint32_t active, int start, int budget) {
    if (is_3colorable_mask(n, adj, active)) return 1;
    if (budget == 0) return 0;
    for (int v = start; v < n; v++) {
        if (!((active >> v) & 1u)) continue;
        if (vd3_le_dfs(n, adj, active & ~(1u << v), v + 1, budget - 1)) return 1;
    }
    return 0;
}

/* Tier-2 check for n <= 14: is EVERY induced subgraph of size <= 10 3-colorable?
 * Equivalent to: every deletion of (n - 10) vertices yields a 3-colorable graph! */
static int all_size10_3col_dfs(int n, const uint32_t adj[32], uint32_t active, int start, int to_drop) {
    if (to_drop == 0) return is_3colorable_mask(n, adj, active);
    for (int v = start; v <= n - to_drop; v++) {
        if (!all_size10_3col_dfs(n, adj, active & ~(1u << v), v + 1, to_drop - 1)) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <chi4_crit|chi4_any|alpha_le K|vd3_ge K>\n", argv[0]);
        return 1;
    }
    const char *mode = argv[1];
    int param = (argc >= 3) ? atoi(argv[2]) : 0;

    char line[256];
    uint32_t adj[32];
    long long total_in = 0, passed_wheel = 0, passed_out = 0;

    while (fgets(line, sizeof(line), stdin)) {
        int n = 0;
        if (!decode_g6(line, &n, adj)) continue;
        total_in++;
        if (has_deg_gt_6(n, adj)) continue;
        if (has_wheel_345(n, adj)) continue;
        passed_wheel++;
        uint32_t full = (n == 32) ? ~0u : ((1u << n) - 1u);

        if (strcmp(mode, "chi4_crit") == 0) {
            if (is_3colorable_mask(n, adj, full)) continue;
            int crit = 1;
            for (int v = 0; v < n; v++) {
                if (!is_3colorable_mask(n, adj, full & ~(1u << v))) {
                    crit = 0;
                    break;
                }
            }
            if (!crit) continue;
            /* Compute exact alpha */
            int alpha = 1;
            while (has_indep_ge(adj, full, alpha + 1)) alpha++;
            passed_out++;
            int len = (int)strlen(line);
            while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = '\0';
            printf("%s %d\n", line, alpha);
        } else if (strcmp(mode, "chi4_any") == 0) {
            if (is_3colorable_mask(n, adj, full)) continue;
            passed_out++;
            fputs(line, stdout);
        } else if (strcmp(mode, "alpha_le") == 0) {
            /* Fast alpha filter FIRST before 3-col! */
            if (has_indep_ge(adj, full, param + 1)) continue;
            if (is_3colorable_mask(n, adj, full)) continue;
            passed_out++;
            int len = (int)strlen(line);
            while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = '\0';
            int t2 = (n <= 10) ? 0 : all_size10_3col_dfs(n, adj, full, 0, n - 10);
            printf("%s tier2=%d\n", line, t2);
        } else if (strcmp(mode, "vd3_ge") == 0) {
            if (vd3_le_dfs(n, adj, full, 0, param - 1)) continue;
            passed_out++;
            int len = (int)strlen(line);
            while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = '\0';
            int t2 = (n <= 10) ? 0 : all_size10_3col_dfs(n, adj, full, 0, n - 10);
            printf("%s tier2=%d\n", line, t2);
        } else if (strcmp(mode, "n13_dual") == 0) {
            /* For n >= 13 (specifically n=13): 3-colorable => vd3=0 AND alpha >= ceil(n/3) >= 5! */
            if (is_3colorable_mask(n, adj, full)) continue;
            int is_a4 = !has_indep_ge(adj, full, 5);
            int is_vd2 = 1;
            for (int v = 0; v < n; v++) {
                if (is_3colorable_mask(n, adj, full & ~(1u << v))) {
                    is_vd2 = 0;
                    break;
                }
            }
            if (!is_a4 && !is_vd2) continue;
            passed_out++;
            int m2 = 0;
            for (int v = 0; v < n; v++) m2 += __builtin_popcount(adj[v]);
            int m = m2 / 2;
            int len = (int)strlen(line);
            while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = '\0';
            int t2 = (n <= 10) ? 0 : all_size10_3col_dfs(n, adj, full, 0, n - 10);
            printf("%s m=%d a4=%d vd2=%d tier2=%d\n", line, m, is_a4, is_vd2, t2);
        }
    }
    fprintf(stderr, "STATS mode=%s in=%lld wheel_free=%lld out=%lld\n", mode, total_in, passed_wheel, passed_out);
    return 0;
}
