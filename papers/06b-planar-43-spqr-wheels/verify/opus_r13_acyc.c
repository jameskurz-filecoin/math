/* Round 13 (Opus). Exact acyclic / Theorem-A 4-coloring checker.
 *
 * Reads plantri ASCII output (-a) on stdin: "n adj1,adj2,..." with letters.
 * Modes (argv[1]):
 *   P  proper acyclic 4-coloring (every two colour classes induce a forest,
 *      adjacent vertices differ)
 *   I  improper Theorem A (every two colour classes induce a forest; an edge
 *      with equal end colours c lies in all three pairs {c,x})
 *   PI first try proper, if none try improper
 * Optional argv[2] = node limit per attempt (0 = unlimited; default 0).
 * Output: one line per graph that FAILS (no colouring), plus a summary.
 * With argv[3]="v", every witness is independently re-verified by a separate
 * routine that recomputes all six induced subgraphs and checks acyclicity.
 *
 * Union-find with union by size and no path compression, with an undo
 * stack, gives exact incremental cycle detection with backtracking.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 512
#define MAXD 64
static int n, deg[MAXN], adj[MAXN][MAXD];
static int col[MAXN], order[MAXN], pos[MAXN];
static int par[6][MAXN], sz[6][MAXN];
static int undo_p[6 * MAXN * MAXD], undo_r[6 * MAXN * MAXD], undo_top;
static int pairid[4][4];
static long long nodes, limit;
static int improper;

static int find(int p, int x) { while (par[p][x] != x) x = par[p][x]; return x; }

static void rollback(int mark) {
  while (undo_top > mark) {
    undo_top--;
    int p = undo_p[undo_top], r = undo_r[undo_top];
    int q = par[p][r];
    sz[p][q] -= sz[p][r];
    par[p][r] = r;
  }
}
/* returns 0 if a cycle would be created */
static int unite(int p, int a, int b) {
  a = find(p, a); b = find(p, b);
  if (a == b) return 0;
  if (sz[p][a] < sz[p][b]) { int t = a; a = b; b = t; }
  par[p][b] = a; sz[p][a] += sz[p][b];
  undo_p[undo_top] = p; undo_r[undo_top] = b; undo_top++;
  return 1;
}

static int place(int v, int c) {
  for (int i = 0; i < deg[v]; i++) {
    int u = adj[v][i];
    if (col[u] < 0) continue;
    int d = col[u];
    if (d != c) {
      if (!unite(pairid[c][d], u, v)) return 0;
    } else {
      if (!improper) return 0;
      for (int x = 0; x < 4; x++) if (x != c)
        if (!unite(pairid[c][x], u, v)) return 0;
    }
  }
  return 1;
}

/* forward check: every uncoloured neighbour of v still has a placeable colour */
static int fc_ok(int v) {
  for (int i = 0; i < deg[v]; i++) {
    int w = adj[v][i];
    if (col[w] >= 0) continue;
    int any = 0;
    for (int c = 0; c < 4 && !any; c++) {
      int mark = undo_top;
      col[w] = c;
      if (place(w, c)) any = 1;
      rollback(mark);
      col[w] = -1;
    }
    if (!any) return 0;
  }
  return 1;
}

static int search(int k, int maxc) {
  if (k == n) return 1;
  if (limit && ++nodes > limit) return -1;
  int v = order[k];
  int top = maxc + 1 < 4 ? maxc + 1 : 3;
  for (int c = 0; c <= top; c++) {
    int mark = undo_top;
    col[v] = c;
    if (place(v, c) && fc_ok(v)) {
      int r = search(k + 1, c > maxc ? c : maxc);
      if (r) { if (r < 0) { rollback(mark); col[v] = -1; } return r; }
    }
    rollback(mark);
    col[v] = -1;
  }
  return 0;
}

static unsigned rng = 12345;
static unsigned rnd(void) { rng = rng * 1103515245u + 12345u; return rng >> 8; }

/* BFS order from a start vertex, preferring vertices with most coloured nbrs */
static void make_order(int start, int randomize) {
  static int done[MAXN], cnt[MAXN];
  memset(done, 0, sizeof(int) * n); memset(cnt, 0, sizeof(int) * n);
  for (int k = 0; k < n; k++) {
    int best = -1, bk = -1;
    if (k == 0) best = start;
    else for (int v = 0; v < n; v++) if (!done[v]) {
      int key = cnt[v] * 1024 + deg[v] * 16 + (randomize ? (int)(rnd() % 16) : 0);
      if (key > bk) { bk = key; best = v; }
    }
    done[best] = 1; order[k] = best; pos[best] = k;
    for (int i = 0; i < deg[best]; i++) cnt[adj[best][i]]++;
  }
}

static int attempt(int imp) {
  improper = imp;
  for (int p = 0; p < 6; p++) for (int v = 0; v < n; v++) { par[p][v] = v; sz[p][v] = 1; }
  for (int v = 0; v < n; v++) col[v] = -1;
  undo_top = 0;
  /* restarts with growing limits, then unlimited */
  long long lim = limit ? limit : 2000;
  int start = 0;
  for (int v = 0; v < n; v++) if (deg[v] > deg[start]) start = v;
  for (int round = 0; ; round++) {
    make_order(round == 0 ? start : (int)(rnd() % n), round > 0);
    nodes = 0;
    long long save = limit;
    limit = (round < 30) ? lim : 0;
    int r = search(0, -1);
    limit = save;
    if (r >= 0) return r;
    for (int p = 0; p < 6; p++) for (int v = 0; v < n; v++) { par[p][v] = v; sz[p][v] = 1; }
    for (int v = 0; v < n; v++) col[v] = -1;
    undo_top = 0;
    lim = lim * 3 / 2;
  }
}

/* independent verifier: for each pair {a,b}, induced subgraph on classes a,b
 * (all edges with both ends in a or b) must be a forest: |E| = |V| - #comp */
static int verify(int imp) {
  for (int v = 0; v < n; v++) if (col[v] < 0 || col[v] > 3) return 0;
  if (!imp) for (int v = 0; v < n; v++) for (int i = 0; i < deg[v]; i++)
    if (col[adj[v][i]] == col[v]) return 0;
  for (int a = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) {
    static int seen[MAXN], st[MAXN];
    int V = 0, E2 = 0, comp = 0;
    for (int v = 0; v < n; v++) seen[v] = 0;
    for (int v = 0; v < n; v++) {
      if (col[v] != a && col[v] != b) continue;
      V++;
      for (int i = 0; i < deg[v]; i++) { int u = adj[v][i]; if (col[u] == a || col[u] == b) E2++; }
      if (seen[v]) continue;
      comp++; int t = 0; st[t++] = v; seen[v] = 1;
      while (t) { int x = st[--t]; for (int i = 0; i < deg[x]; i++) { int u = adj[x][i];
        if ((col[u] == a || col[u] == b) && !seen[u]) { seen[u] = 1; st[t++] = u; } } }
    }
    if (E2 / 2 != V - comp) return 0;
  }
  return 1;
}

int main(int argc, char **argv) {
  for (int a = 0, k = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) { pairid[a][b] = pairid[b][a] = k++; }
  const char *mode = argc > 1 ? argv[1] : "P";
  limit = argc > 2 ? atoll(argv[2]) : 0;
  int ver = argc > 3 && argv[3][0] == 'v';
  static char line[1 << 16];
  long long total = 0, okP = 0, okI = 0, fail = 0, verified = 0;
  while (fgets(line, sizeof line, stdin)) {
    char *s = line;
    if (line[0] == '#') {
      /* numeric format: "# n m u1 v1 u2 v2 ..." */
      s = line + 1;
      n = (int)strtol(s, &s, 10);
      if (n > MAXN) { fprintf(stderr, "input exceeds MAXN\n"); exit(2); }
      int m = (int)strtol(s, &s, 10);
      for (int v = 0; v < n; v++) deg[v] = 0;
      for (int e = 0; e < m; e++) {
        int a = (int)strtol(s, &s, 10), b = (int)strtol(s, &s, 10);
        if (a < 0 || b < 0 || a >= n || b >= n || deg[a] >= MAXD || deg[b] >= MAXD) {
          fprintf(stderr, "input exceeds MAXN/MAXD\n"); exit(2); }
        adj[a][deg[a]++] = b; adj[b][deg[b]++] = a;
      }
    } else {
    n = (int)strtol(s, &s, 10);
    if (n <= 0) continue;
    while (*s == ' ') s++;
    int v = 0; deg[0] = 0;
    for (; *s && *s != '\n'; s++) {
      if (*s == ',') { v++; deg[v] = 0; continue; }
      if (deg[v] >= MAXD || v >= MAXN) { fprintf(stderr, "input exceeds MAXN/MAXD\n"); exit(2); }
      adj[v][deg[v]++] = (unsigned char)*s - 'a';
    }
    }
    total++;
    int done = 0;
    if (strchr(mode, 'P')) {
      if (attempt(0)) { okP++; done = 1; if (ver) { if (!verify(0)) { printf("VERIFYFAIL P %s", line); exit(1);} verified++; } }
    }
    if (!done && strchr(mode, 'I')) {
      if (attempt(1)) { okI++; done = 1; if (ver) { if (!verify(1)) { printf("VERIFYFAIL I %s", line); exit(1);} verified++; } }
    }
    if (!done) { fail++; printf("FAIL %s", line); fflush(stdout); }
    else if (argc > 3 && strchr(argv[3], 'a')) { printf("OK %lld n=%d %s\n", total, n, okI && done && !(strchr(mode,'P') && 0) ? "" : ""); fflush(stdout); }
  }
  printf("total %lld proper %lld improper_only %lld fail %lld verified %lld\n", total, okP, okI, fail, verified);
  return 0;
}
