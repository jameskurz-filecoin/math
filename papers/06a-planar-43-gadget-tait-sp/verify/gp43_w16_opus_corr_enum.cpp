// Wave 16D (Opus): exhaustive exact maximisation of ex(H) = 2*S(H) - 3|E(H)| over all subgraphs H
// that are unions of per-Y-vertex "states" (each Y-vertex y picks one neighbourhood N_H(y) from a list).
// S(H) = sum over the L labelings (L = 18) of cyc(H cap F_s).  Integer arithmetic only.
// DFS over Y-vertices with an undo-able union-find per labeling (union by size, no path compression).
// Input (stdin):  n m ; m lines "u v" ; L ; L lines of n labels (0/1) ;
//                 nY ; for each y: k ; k lines "c e1 .. ec"  (edge ids of the state)
// Output: best ex, best ex over nonempty H, #nodes, best ex over H using >= 1 flagged state
//         (a state line with negative count c is flagged, |c| edges); then the two argmax state lists.
#include <cstdio>
#include <vector>
#include <cstring>
using namespace std;

int n, m, L, nY;
vector<int> eu, ev;
vector<vector<char>> lab;
vector<vector<vector<int>>> states;
vector<vector<char>> flag;
int nflag=0; long long bestF=-(1LL<<60);
vector<int> argF;
// per labeling DSU
vector<vector<int>> par, sz;
struct Undo { int l, a, b; };
vector<Undo> stk;
long long S = 0; int E = 0;
long long best = -(1LL << 60), bestNE = -(1LL << 60);
vector<int> cur, arg, argNE;
long long nodes = 0;

int findr(int l, int a) { while (par[l][a] != a) a = par[l][a]; return a; }

void addEdge(int e) {
    for (int l = 0; l < L; l++) {
        int u = eu[e], v = ev[e];
        if (lab[l][u] != lab[l][v]) continue;
        int a = findr(l, u), b = findr(l, v);
        if (a == b) { S++; stk.push_back({l, -1, -1}); continue; }
        if (sz[l][a] < sz[l][b]) { int t = a; a = b; b = t; }
        par[l][b] = a; sz[l][a] += sz[l][b];
        stk.push_back({l, a, b});
    }
    E++;
}

void rollback(size_t to, int ecount) {
    while (stk.size() > to) {
        Undo u = stk.back(); stk.pop_back();
        if (u.a < 0) { S--; continue; }
        par[u.l][u.b] = u.b; sz[u.l][u.a] -= sz[u.l][u.b];
    }
    E -= ecount;
}

void dfs(int i) {
    nodes++;
    if (i == nY) {
        long long ex = 2 * S - 3LL * E;
        if (ex > best) { best = ex; arg = cur; }
        if (E > 0 && ex > bestNE) { bestNE = ex; argNE = cur; }
        if (nflag > 0 && ex > bestF) { bestF = ex; argF = cur; }
        return;
    }
    for (int k = 0; k < (int)states[i].size(); k++) {
        size_t mark = stk.size();
        for (int e : states[i][k]) addEdge(e);
        cur[i] = k; nflag += flag[i][k];
        dfs(i + 1);
        nflag -= flag[i][k];
        rollback(mark, states[i][k].size());
    }
}

int main() {
    if (scanf("%d %d", &n, &m) != 2) return 1;
    eu.resize(m); ev.resize(m);
    for (int i = 0; i < m; i++) if (scanf("%d %d", &eu[i], &ev[i]) != 2) return 1;
    if (scanf("%d", &L) != 1) return 1;
    lab.assign(L, vector<char>(n));
    for (int l = 0; l < L; l++) for (int v = 0; v < n; v++) { int x; if (scanf("%d", &x) != 1) return 1; lab[l][v] = (char)x; }
    if (scanf("%d", &nY) != 1) return 1;
    states.resize(nY); flag.resize(nY);
    for (int i = 0; i < nY; i++) {
        int k; if (scanf("%d", &k) != 1) return 1;
        states[i].resize(k); flag[i].assign(k, 0);
        for (int j = 0; j < k; j++) {
            int c; if (scanf("%d", &c) != 1) return 1;
            if (c < 0) { c = -c; flag[i][j] = 1; }
            states[i][j].resize(c);
            for (int t = 0; t < c; t++) if (scanf("%d", &states[i][j][t]) != 1) return 1;
        }
    }
    par.assign(L, vector<int>(n)); sz.assign(L, vector<int>(n, 1));
    for (int l = 0; l < L; l++) for (int v = 0; v < n; v++) par[l][v] = v;
    cur.assign(nY, 0);
    dfs(0);
    printf("%lld %lld %lld %lld\n", best, bestNE, nodes, bestF);
    for (int i = 0; i < nY; i++) printf("%d ", argNE.empty() ? -1 : argNE[i]);
    printf("\n");
    for (int i = 0; i < nY; i++) printf("%d ", argF.empty() ? -1 : argF[i]);
    printf("\n");
    return 0;
}
