/* Driver for the verified Pruned Report-and-Run APSP code (prr.ll).
 *
 * Usage:
 *   prr [FILE]              read a graph ("n m" then m lines "u v w", 0-based)
 *                           from FILE (or stdin) and print the distance matrix
 *   prr --check [FILE]      as above, but compare with Dijkstra instead of printing
 *   prr --random N M SEED   run on a random graph and compare with Dijkstra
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

static csr make_csr(int64_t n, int64_t m, edge *es) {
  csr g; g.n = n;
  qsort(es, (size_t)m, sizeof(edge), cmp_edge);
  int64_t k = 0;
  for (int64_t i = 0; i < m; i++) {
    if (es[i].u == es[i].v) continue;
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

static csr read_graph(FILE *f) {
  int64_t n, m;
  if (fscanf(f, "%" SCNd64 " %" SCNd64, &n, &m) != 2 || n < 0 || m < 0) die("bad header, expected \"n m\"");
  edge *es = malloc(sizeof(edge) * (size_t)(m ? m : 1));
  if (!es) die("out of memory");
  for (int64_t i = 0; i < m; i++) {
    if (fscanf(f, "%" SCNd64 " %" SCNd64 " %" SCNd64, &es[i].u, &es[i].v, &es[i].w) != 3)
      die("bad edge line, expected \"u v w\"");
    if (es[i].u < 0 || es[i].u >= n || es[i].v < 0 || es[i].v >= n) die("vertex out of range");
    if (es[i].w < 0) die("negative weight");
  }
  csr g = make_csr(n, m, es);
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
  csr g = make_csr(n, m, es);
  free(es);
  return g;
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

int main(int argc, char **argv) {
  int do_check = 0;
  csr g;
  if (argc >= 2 && strcmp(argv[1], "--random") == 0) {
    if (argc != 5) die("usage: prr --random N M SEED");
    g = random_graph(atoll(argv[2]), atoll(argv[3]), (uint64_t)atoll(argv[4]));
    do_check = 1;
  } else {
    int a = 1;
    if (argc > a && strcmp(argv[a], "--check") == 0) { do_check = 1; a++; }
    FILE *f = stdin;
    if (argc > a && !(f = fopen(argv[a], "r"))) die("cannot open input file");
    g = read_graph(f);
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
