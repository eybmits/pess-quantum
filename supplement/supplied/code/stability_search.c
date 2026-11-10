// Randomised local search for lists maximising A/D (all lists) and A/F (PESS instances).
// Also evaluates the family of the proposition "A lower bound",
//   (3, 6, ..., 3*2^(k-1), 3*2^k - 2, 3*2^k - 1, 3*2^k),
// for which F = 1, A = 6*2^k - 5 and D = 4*2^k - 3, so A/D -> 3/2.
// usage: ./stability_search seconds seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 24
#define MAXW (1 << 21)
static unsigned *f0, *f1;

static int cmpl(const void *x, const void *y) { long a = *(const long *)x, b = *(const long *)y; return (a > b) - (a < b); }

// returns 0 if too large; fills A, D, F, pess
static int eval(long *a, int n, long *A, long *D, long *F, int *pess) {
  qsort(a, n, sizeof(long), cmpl);
  long W = 0; for (int i = 0; i < n; i++) W += a[i];
  if (W + 1 >= MAXW) return 0;
  memset(f0, 0, (W + 1) * sizeof(unsigned)); f0[0] = 1;
  long S = 0;
  for (int i = 0; i < n; i++) {
    long w = a[i];
    for (long v = S + w; v >= w; v--) f0[v] += f0[v - w];
    S += w;
  }
  long sp = 0; for (long v = 0; v <= W; v++) sp += (f0[v] != 0);
  long N = 1L << n;
  *F = N - sp; *D = N + W + 1 - 2 * sp;
  long AA = 0; for (int i = 0; i < n; i++) AA += labs(a[i] - (1L << i));
  *A = AA; *pess = (W < N - 1);
  return 1;
}

static void pr(const char *tag, double r, long *a, int n, long A, long D, long F) {
  printf("%s %.6f  n=%d A=%ld D=%ld F=%ld  (", tag, r, n, A, D, F);
  for (int i = 0; i < n; i++) printf("%ld%s", a[i], i < n - 1 ? "," : "");
  printf(")\n"); fflush(stdout);
}

int main(int argc, char **argv) {
  double secs = atof(argv[1]); srand(atoi(argv[2]));
  f0 = malloc(MAXW * sizeof(unsigned)); f1 = malloc(MAXW * sizeof(unsigned));
  long A, D, F; int pess;
  printf("explicit family:\n");
  for (int k = 1; k <= 16; k++) {
    long a[MAXN]; int n = k + 3;
    for (int i = 0; i < k; i++) a[i] = 3L << i;
    a[k] = (3L << k) - 2; a[k + 1] = (3L << k) - 1; a[k + 2] = 3L << k;
    if (!eval(a, n, &A, &D, &F, &pess)) break;
    printf("  k=%2d n=%2d  A=%7ld (6*2^k-5=%7ld)  D=%7ld (4*2^k-3=%7ld)  F=%ld  A/D=%.6f\n", k, n, A, (6L << k) - 5, D, (4L << k) - 3, F, (double)A / D);
  }
  double bestAD = 0, bestAF = 0;
  long bAD[MAXN], bAF[MAXN]; int nAD = 0, nAF = 0; long sAD[3] = {0}, sAF[3] = {0};
  time_t t0 = time(NULL); long evals = 0;
  while (difftime(time(NULL), t0) < secs) {
    int n = 4 + rand() % 9;                        // n in 4..12
    long cur[MAXN], cap = (1L << n) * 2;
    int mode = rand() % 3;                          // 0: A/D any, 1: A/F pess, 2: A/D pess
    // random start
    int famstart = (rand() % 2 == 0);
    if (famstart) {
      int k = n - 3;
      for (int i = 0; i < k; i++) cur[i] = 3L << i;
      cur[k] = (3L << k) - 2; cur[k + 1] = (3L << k) - 1; cur[k + 2] = 3L << k;
      for (int j = 0; j < 3; j++) { int i = rand() % n; cur[i] += rand() % 7 - 3; if (cur[i] < 1) cur[i] = 1; }
    } else
    for (int i = 0; i < n; i++) {
      int t = rand() % 3;
      if (t == 0) cur[i] = 1 + rand() % (cap / n + 1);
      else if (t == 1) cur[i] = (1L << i) + (rand() % ((1L << i) + 1)) - (1L << i) / 2;
      else cur[i] = (3L << i) / 2 + rand() % 5;
      if (cur[i] < 1) cur[i] = 1;
    }
    double curv = -1;
    for (int it = 0; it < 4000; it++) {
      long cand[MAXN]; memcpy(cand, cur, sizeof cur);
      int moves = 1 + rand() % 2;
      for (int m = 0; m < moves; m++) {
        int i = rand() % n; long step = 1 + rand() % (1 + (cand[i] >> (rand() % 8)));
        cand[i] += (rand() & 1) ? step : -step; if (cand[i] < 1) cand[i] = 1;
      }
      if (!eval(cand, n, &A, &D, &F, &pess)) continue;
      evals++;
      double v;
      if (mode == 0) v = D > 0 ? (double)A / D : 0;
      else if (mode == 1) v = pess ? (double)A / F : -1.0 / (1 + labs(D));
      else v = (pess && D > 0) ? (double)A / D : -1;
      if (v >= curv) { curv = v; memcpy(cur, cand, sizeof cur); }
      if (D > 0 && (double)A / D > bestAD + 1e-12) { bestAD = (double)A / D; memcpy(bAD, cand, sizeof cand); nAD = n; sAD[0] = A; sAD[1] = D; sAD[2] = F; }
      if (pess && (double)A / F > bestAF + 1e-12) { bestAF = (double)A / F; memcpy(bAF, cand, sizeof cand); nAF = n; sAF[0] = A; sAF[1] = D; sAF[2] = F; }
    }
  }
  printf("local search: %ld evaluations\n", evals);
  pr("max A/D found:", bestAD, bAD, nAD, sAD[0], sAD[1], sAD[2]);
  pr("max A/F found (PESS):", bestAF, bAF, nAF, sAF[0], sAF[1], sAF[2]);
  return 0;
}
