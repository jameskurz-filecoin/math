// Exact row-histogram enumerator for {2}-domination SFR_2 verification.
// Reads: n W, then n closed-neighborhood bitmasks (hex).
// Enumerates all rows t in {0,1,2}^V with 1 <= |t| <= W and prints: w |X| |D_2| D count
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
static u128 Nmask[128];
static int n_verts, W_max, S_stride;
static unsigned int *Hist;

#define PC128(x) (__builtin_popcountll((unsigned long long)(x)) + __builtin_popcountll((unsigned long long)((x) >> 64)))
#define IDX(w, x, d, D) ((((size_t)(w) * (W_max + 1) + (x)) * S_stride + (d)) * (2 * S_stride) + (D))

static void rec(int i, int w, int x, u128 a, u128 b, u128 X) {
    if (w) {
        int d = PC128(b & ~X);
        int D = 2 * n_verts - PC128(a) - PC128(b);
        Hist[IDX(w, x, d, D)]++;
    }
    if (w == W_max) return;
    for (int v = i; v < n_verts; v++) {
        u128 m = Nmask[v];
        u128 b1 = b | (a & m);
        u128 a1 = a | m;
        u128 Y = X | ((u128)1 << v);
        rec(v + 1, w + 1, x + 1, a1, b1, Y);
        if (w + 2 <= W_max) {
            rec(v + 1, w + 2, x + 1, a1, b1 | m, Y);
        }
    }
}

int main(void) {
    if (scanf("%d %d", &n_verts, &W_max) != 2) return 1;
    S_stride = n_verts + 1;
    char s[64];
    for (int i = 0; i < n_verts; i++) {
        if (scanf("%63s", s) != 1) return 1;
        u128 r = 0;
        for (char *c = s; *c; c++) {
            r = r * 16 + (*c <= '9' ? *c - '0' : *c - 'a' + 10);
        }
        Nmask[i] = r;
    }
    size_t total = (size_t)(W_max + 1) * (W_max + 1) * S_stride * 2 * S_stride;
    Hist = (unsigned int *)calloc(total, sizeof(unsigned int));
    if (!Hist) return 2;
    rec(0, 0, 0, 0, 0, 0);
    for (int w = 1; w <= W_max; w++)
        for (int x = 0; x <= w; x++)
            for (int d = 0; d < S_stride; d++)
                for (int D = 0; D < 2 * S_stride; D++) {
                    unsigned int c = Hist[IDX(w, x, d, D)];
                    if (c) printf("%d %d %d %d %u\n", w, x, d, D, c);
                }
    free(Hist);
    return 0;
}
