/* Driver for the verified Pruned Report-and-Run APSP code (prr.ll).
 *
 * Usage:
 *   prr [FILE]              read a graph ("n m" then m lines "u v w", 0-based)
 *                           from FILE (or stdin) and print the distance matrix
 *   prr --check [FILE]      as above, but compare with Dijkstra instead of printing
 *   prr --random N M SEED   run on a random graph and compare with Dijkstra
 *
 *   prr --johnson [--check] [FILE]
 *                           signed weights: Johnson's reweighting (verified
 *                           Bellman-Ford, then PR&R); reports a negative cycle or
 *                           prints/checks the distance matrix
 *   prr --jrandom N M SEED  random graph with negative weights but no negative
 *                           cycle (weights shifted by a random potential)
 *   prr --jrandom-any N M SEED
 *                           random graph with small signed weights (negative cycles
 *                           are likely on dense graphs)
 *   The Johnson modes are compared with Bellman-Ford (negative cycles) and
 *   Floyd-Warshall on (distance, edges) pairs.
 *
 * The verified function computes, for all pairs (s,t), the lexicographically
 * smallest (distance, number of edges) over all s-t paths.  The proof assumes the
 * input is in CSR form without repeated edges; the driver therefore sorts the
 * edges by source, drops self-loops and keeps only the lightest of parallel edges
 * (neither changes any distance pair).  It also checks the size bounds of the
 * proof: the memory size and (n+1)*max_weight must stay below 2^62.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int64_t *prr_apsp(int64_t n, int64_t m, int64_t *off, int64_t *dst, int64_t *wt);
int64_t *prr_johnson(int64_t n, int64_t m, int64_t *off, int64_t *dst, int64_t *wt);

typedef struct { int64_t u, v, w; } edge;

static int cmp_edge(const void *a, const void *b) {
  const edge *x = a, *y = b;
  if (x->u != y->u) return x->u < y->u ? -1 : 1;
  if (x->v != y->v) return x->v < y->v ? -1 : 1;
  if (x->w != y->w) return x->w < y->w ? -1 : 1;
  return 0;
}

static void die(const char *msg) { fprintf(stderr, "prr: %s\n", msg); exit(2); }

/* CSR graph after normalisation. */
typedef struct { int64_t n, m; int64_t *off, *dst, *wt; } csr;

/* With keep_loops, self-loops are kept (a negative one is a negative cycle). */
static csr make_csr(int64_t n, int64_t m, edge *es, int keep_loops) {
  csr g; g.n = n;
  qsort(es, (size_t)m, sizeof(edge), cmp_edge);
  int64_t k = 0;
  for (int64_t i = 0; i < m; i++) {
    if (!keep_loops && es[i].u == es[i].v) continue;
    if (k > 0 && es[k-1].u == es[i].u && es[k-1].v == es[i].v) continue; /* sorted: lighter first */
    es[k++] = es[i];
  }
  g.m = k;
  g.off = calloc((size_t)n + 1, sizeof(int64_t));
  g.dst = malloc(sizeof(int64_t) * (size_t)(k ? k : 1));
  g.wt = malloc(sizeof(int64_t) * (size_t)(k ? k : 1));
  if (!g.off || !g.dst || !g.wt) die("out of memory");
  for (int64_t i = 0; i < k; i++) { g.off[es[i].u + 1]++; g.dst[i] = es[i].v; g.wt[i] = es[i].w; }
  for (int64_t x = 0; x < n; x++) g.off[x+1] += g.off[x];
  return g;
}

static void check_bounds(const csr *g) {
  const double lim = 4611686018427387904.0; /* 2^62 */
  double n = (double)g->n, m = (double)g->m;
  if (24 + 13*n*n + 5*n + 3*m >= lim) die("graph too large for the verified bounds");
  int64_t wmax = 0;
  for (int64_t i = 0; i < g->m; i++) if (g->wt[i] > wmax) wmax = g->wt[i];
  if ((n + 1) * (double)wmax >= lim) die("weights too large for the verified bounds");
}

/* The bounds of the Johnson proof: msize < 2^62 and
   (n+1) * (n*m + n + 1) * max|w| < 2^62. */
static void check_bounds_signed(const csr *g) {
  const double lim = 4611686018427387904.0; /* 2^62 */
  double n = (double)g->n, m = (double)g->m;
  if (24 + 13*n*n + 5*n + 3*m >= lim / 2) die("graph too large for the verified bounds");
  double wabs = 0;
  for (int64_t i = 0; i < g->m; i++) {
    double a = g->wt[i] < 0 ? -(double)g->wt[i] : (double)g->wt[i];
    if (a > wabs) wabs = a;
  }
  if ((n + 1) * (n*m + n + 1) * wabs >= lim / 2) die("weights too large for the verified bounds");
}

static csr read_graph(FILE *f, int signed_weights) {
  int64_t n, m;
  if (fscanf(f, "%" SCNd64 " %" SCNd64, &n, &m) != 2 || n < 0 || m < 0) die("bad header, expected \"n m\"");
  edge *es = malloc(sizeof(edge) * (size_t)(m ? m : 1));
  if (!es) die("out of memory");
  for (int64_t i = 0; i < m; i++) {
    if (fscanf(f, "%" SCNd64 " %" SCNd64 " %" SCNd64, &es[i].u, &es[i].v, &es[i].w) != 3)
      die("bad edge line, expected \"u v w\"");
    if (es[i].u < 0 || es[i].u >= n || es[i].v < 0 || es[i].v >= n) die("vertex out of range");
    if (es[i].w < 0 && !signed_weights) die("negative weight (use --johnson)");
  }
  csr g = make_csr(n, m, es, signed_weights);
  free(es);
  return g;
}

static uint64_t rng_state;
static uint64_t rng(void) { /* xorshift64* */
  rng_state ^= rng_state >> 12; rng_state ^= rng_state << 25; rng_state ^= rng_state >> 27;
  return rng_state * 2685821657736338717ULL;
}

static csr random_graph(int64_t n, int64_t m, uint64_t seed) {
  if (n <= 0) die("need n > 0");
  rng_state = seed * 0x9E3779B97F4A7C15ULL + 1;
  edge *es = malloc(sizeof(edge) * (size_t)(m ? m : 1));
  if (!es) die("out of memory");
  for (int64_t i = 0; i < m; i++) {
    es[i].u = (int64_t)(rng() % (uint64_t)n);
    es[i].v = (int64_t)(rng() % (uint64_t)n);
    es[i].w = (int64_t)(rng() % 10); /* small weights: many ties */
  }
  csr g = make_csr(n, m, es, 0);
  free(es);
  return g;
}

/* Random signed weights. mode 0: w = b + p(u) - p(v) with b >= 0 and a random
   potential p, so there is no negative cycle; mode 1: w in [-3, 9]. */
static csr random_signed_graph(int64_t n, int64_t m, uint64_t seed, int mode) {
  if (n <= 0) die("need n > 0");
  rng_state = seed * 0x9E3779B97F4A7C15ULL + 7;
  int64_t *p = malloc(sizeof(int64_t) * (size_t)n);
  edge *es = malloc(sizeof(edge) * (size_t)(m ? m : 1));
  if (!p || !es) die("out of memory");
  for (int64_t v = 0; v < n; v++) p[v] = (int64_t)(rng() % 21) - 10;
  for (int64_t i = 0; i < m; i++) {
    es[i].u = (int64_t)(rng() % (uint64_t)n);
    es[i].v = (int64_t)(rng() % (uint64_t)n);
    if (mode == 0) es[i].w = (int64_t)(rng() % 6) + p[es[i].u] - p[es[i].v];
    else es[i].w = (int64_t)(rng() % 13) - 3;
  }
  csr g = make_csr(n, m, es, 1);
  free(es); free(p);
  return g;
}

/* Reference for signed weights: Bellman-Ford from a virtual source for negative
   cycles, then Floyd-Warshall on (distance, edges) pairs. Returns 1 on agreement. */
static int check_signed(const csr *g, const int64_t *out, int *neg) {
  int64_t n = g->n;
  int64_t *h = calloc((size_t)(n ? n : 1), sizeof(int64_t));
  int64_t *src = malloc(sizeof(int64_t) * (size_t)(g->m ? g->m : 1));
  if (!h || !src) die("out of memory");
  for (int64_t x = 0; x < n; x++)
    for (int64_t j = g->off[x]; j < g->off[x+1]; j++) src[j] = x;
  for (int64_t r = 0; r < n; r++)
    for (int64_t j = 0; j < g->m; j++)
      if (h[src[j]] + g->wt[j] < h[g->dst[j]]) h[g->dst[j]] = h[src[j]] + g->wt[j];
  *neg = 0;
  for (int64_t j = 0; j < g->m; j++)
    if (h[src[j]] + g->wt[j] < h[g->dst[j]]) *neg = 1;
  int ok = (out[0] == 1) == *neg;
  if (!ok) fprintf(stderr, "negative cycle: reference %d, verified code %" PRId64 "\n", *neg, out[0]);
  if (ok && !*neg) {
    /* reach[s*n+t]: 0 unreachable; d, k: lexicographically least (distance, edges) */
    char *reach = calloc((size_t)(n*n ? n*n : 1), 1);
    int64_t *d = malloc(sizeof(int64_t) * (size_t)(n*n ? n*n : 1)), *k = malloc(sizeof(int64_t) * (size_t)(n*n ? n*n : 1));
    if (!reach || !d || !k) die("out of memory");
    for (int64_t s = 0; s < n; s++) { reach[s*n+s] = 1; d[s*n+s] = 0; k[s*n+s] = 0; }
    for (int64_t j = 0; j < g->m; j++) {
      int64_t a = src[j]*n + g->dst[j];
      if (!reach[a] || g->wt[j] < d[a] || (g->wt[j] == d[a] && 1 < k[a])) { reach[a] = 1; d[a] = g->wt[j]; k[a] = 1; }
    }
    for (int64_t z = 0; z < n; z++)
      for (int64_t s = 0; s < n; s++) {
        if (!reach[s*n+z]) continue;
        for (int64_t t = 0; t < n; t++) {
          if (!reach[z*n+t]) continue;
          int64_t nd = d[s*n+z] + d[z*n+t], nk = k[s*n+z] + k[z*n+t], a = s*n+t;
          if (!reach[a] || nd < d[a] || (nd == d[a] && nk < k[a])) { reach[a] = 1; d[a] = nd; k[a] = nk; }
        }
      }
    long bad = 0;
    for (int64_t s = 0; s < n; s++)
      for (int64_t t = 0; t < n; t++) {
        int64_t hc = out[1 + n*n + s*n + t];
        int good = !reach[s*n+t] ? hc == 0 : (hc == k[s*n+t] + 1 && out[1 + s*n + t] == d[s*n+t]);
        if (!good && bad++ < 10) fprintf(stderr, "mismatch at (%" PRId64 ",%" PRId64 ")\n", s, t);
      }
    ok = bad == 0;
    free(reach); free(d); free(k);
  }
  free(h); free(src);
  return ok;
}

/* Reference: Dijkstra on (distance, hops) pairs, O(n^2) per source. */
static int check(const csr *g, const int64_t *mem) {
  int64_t n = g->n;
  int64_t *d = malloc(sizeof(int64_t) * (size_t)(n ? n : 1)), *h = malloc(sizeof(int64_t) * (size_t)(n ? n : 1));
  char *done = malloc((size_t)(n ? n : 1));
  long bad = 0;
  for (int64_t s = 0; s < n; s++) {
    for (int64_t v = 0; v < n; v++) { d[v] = -1; h[v] = 0; done[v] = 0; }
    d[s] = 0;
    for (;;) {
      int64_t x = -1;
      for (int64_t v = 0; v < n; v++)
        if (!done[v] && d[v] >= 0 && (x < 0 || d[v] < d[x] || (d[v] == d[x] && h[v] < h[x]))) x = v;
      if (x < 0) break;
      done[x] = 1;
      for (int64_t j = g->off[x]; j < g->off[x+1]; j++) {
        int64_t t = g->dst[j], nd = d[x] + g->wt[j], nh = h[x] + 1;
        if (d[t] < 0 || nd < d[t] || (nd == d[t] && nh < h[t])) { d[t] = nd; h[t] = nh; }
      }
    }
    for (int64_t t = 0; t < n; t++) {
      int64_t hc = mem[22 + n*n + s*n + t];
      int ok = d[t] < 0 ? hc == 0 : (hc == h[t] + 1 && mem[22 + s*n + t] == d[t]);
      if (!ok && bad++ < 10)
        fprintf(stderr, "mismatch at (%" PRId64 ",%" PRId64 ")\n", s, t);
    }
  }
  free(d); free(h); free(done);
  return bad == 0;
}

static void print_matrix(const csr *g, const int64_t *mem) {
  int64_t n = g->n;
  for (int64_t s = 0; s < n; s++) {
    for (int64_t t = 0; t < n; t++) {
      if (t) putchar(' ');
      if (mem[22 + n*n + s*n + t] == 0) fputs("inf", stdout);
      else printf("%" PRId64, mem[22 + s*n + t]);
    }
    putchar('\n');
  }
}

static int run_signed(csr g, int do_check) {
  check_bounds_signed(&g);
  int64_t *out = prr_johnson(g.n, g.m, g.off, g.dst, g.wt);
  int rc = 0, n = (int)g.n;
  if (do_check) {
    int neg;
    int ok = check_signed(&g, out, &neg);
    printf("n=%" PRId64 " m=%" PRId64 " (%s): %s\n", g.n, g.m, neg ? "negative cycle" : "no negative cycle",
           ok ? "agrees with Bellman-Ford/Floyd-Warshall" : "MISMATCH");
    rc = ok ? 0 : 1;
  } else if (out[0] == 1) {
    puts("negative cycle");
  } else {
    for (int64_t s = 0; s < n; s++) {
      for (int64_t t = 0; t < n; t++) {
        if (t) putchar(' ');
        if (out[1 + n*n + s*n + t] == 0) fputs("inf", stdout);
        else printf("%" PRId64, out[1 + s*n + t]);
      }
      putchar('\n');
    }
  }
  free(out); free(g.off); free(g.dst); free(g.wt);
  return rc;
}

int main(int argc, char **argv) {
  int do_check = 0;
  csr g;
  if (argc >= 2 && (strcmp(argv[1], "--jrandom") == 0 || strcmp(argv[1], "--jrandom-any") == 0)) {
    if (argc != 5) die("usage: prr --jrandom[-any] N M SEED");
    g = random_signed_graph(atoll(argv[2]), atoll(argv[3]), (uint64_t)atoll(argv[4]),
                            strcmp(argv[1], "--jrandom-any") == 0);
    return run_signed(g, 1);
  }
  if (argc >= 2 && strcmp(argv[1], "--johnson") == 0) {
    int a = 2;
    if (argc > a && strcmp(argv[a], "--check") == 0) { do_check = 1; a++; }
    FILE *f = stdin;
    if (argc > a && !(f = fopen(argv[a], "r"))) die("cannot open input file");
    g = read_graph(f, 1);
    if (f != stdin) fclose(f);
    return run_signed(g, do_check);
  }
  if (argc >= 2 && strcmp(argv[1], "--random") == 0) {
    if (argc != 5) die("usage: prr --random N M SEED");
    g = random_graph(atoll(argv[2]), atoll(argv[3]), (uint64_t)atoll(argv[4]));
    do_check = 1;
  } else {
    int a = 1;
    if (argc > a && strcmp(argv[a], "--check") == 0) { do_check = 1; a++; }
    FILE *f = stdin;
    if (argc > a && !(f = fopen(argv[a], "r"))) die("cannot open input file");
    g = read_graph(f, 0);
    if (f != stdin) fclose(f);
  }
  check_bounds(&g);
  int64_t *mem = prr_apsp(g.n, g.m, g.off, g.dst, g.wt);
  int rc = 0;
  if (do_check) {
    int ok = check(&g, mem);
    printf("n=%" PRId64 " m=%" PRId64 ": %s\n", g.n, g.m, ok ? "all distances agree with Dijkstra" : "MISMATCH");
    rc = ok ? 0 : 1;
  } else {
    print_matrix(&g, mem);
  }
  free(mem); free(g.off); free(g.dst); free(g.wt);
  return rc;
}
