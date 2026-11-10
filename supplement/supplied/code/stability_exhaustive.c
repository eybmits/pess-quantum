// Exhaustive check of the stability theorem and its ingredients over all sorted
// lists a_1 <= ... <= a_n with a_n <= wmax (appendix "How sharp is the stability theorem?").
//
// For every list (and every prefix, which is again a sorted list) it checks
//   (ID)  A - D = 2(s - 1 - m),  m = sum_i min(a_i, 2^{i-1}),  s = number of distinct sums
//         (equivalent to the proposition "Exact form", since m = N - 1 - A_-)
//   (I1)  W_{i-1} < 2 a_i   =>  D_i - D_{i-1} >= |a_i - 2^{i-1}|      [lemma "One step"]
//   (I2)  3 a_i <= W_i      =>  D_i > 2 (W_i + 1) / (3 pi)            [lemma "No dominant number"]
//   (TH)  A <= (3 pi + 1) D                                           [theorem "Stability"]
// and records the extremal ratios A/D (all lists; PESS instances) and A/F (PESS instances),
// plus the smallest D/J over the lists with 3 a_n <= W ("non-peelable" below).
//
// usage: ./stability_exhaustive n wmax
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXN 12
#define MAXW 4096
static int n, wmax;
static unsigned cnt[MAXN + 1][MAXW];
static long a[MAXN + 1], S[MAXN + 1], Dv[MAXN + 1], Av[MAXN + 1], mv[MAXN + 1], supp[MAXN + 1];
static double bestAD = 0, bestADp = 0, bestAF = 0, minDJ = 1e9;
static long argAD[MAXN + 1], argADp[MAXN + 1], argAF[MAXN + 1], argDJ[MAXN + 1];
static long long total = 0, viol = 0, nonpeel = 0;

static void rec(int d, long lo) {
  if (d == n) return;
  for (long w = lo; w <= wmax; w++) {
    int i = d + 1;                       // 1-indexed position of the new (largest) item
    long Sp = S[d], Sn = Sp + w;
    unsigned *c0 = cnt[d], *c1 = cnt[i];
    long sp = 0;
    for (long v = 0; v <= Sn; v++) {
      unsigned x = (v <= Sp ? c0[v] : 0) + (v >= w ? c0[v - w] : 0);
      c1[v] = x; sp += (x != 0);
    }
    long Ni = 1L << i, pw = 1L << (i - 1);
    a[i] = w; S[i] = Sn; supp[i] = sp;
    Dv[i] = Ni + Sn + 1 - 2 * sp;
    Av[i] = Av[d] + labs(w - pw);
    mv[i] = mv[d] + (w < pw ? w : pw);
    long F = Ni - sp, J = Sn + 1;
    total++;
    // (ID)
    if (Av[i] - Dv[i] != 2 * (sp - 1 - mv[i])) { viol++; printf("ID violated\n"); }
    // (I1)
    if (Sp < 2 * w && Dv[i] - Dv[d] < labs(w - pw)) { viol++; printf("I1 violated\n"); }
    // (I2)
    if (3 * w <= Sn) {
      nonpeel++;
      if (!(Dv[i] * 3.0 * M_PI > 2.0 * J)) { viol++; printf("I2 violated\n"); }
      double r = (double)Dv[i] / J;
      if (r < minDJ) { minDJ = r; memcpy(argDJ, a, sizeof a); argDJ[0] = i; }
    }
    // (TH)
    if (!(Av[i] <= (3.0 * M_PI + 1.0) * Dv[i] + 1e-9)) { viol++; printf("TH violated\n"); }
    if (Dv[i] > 0) {
      double r = (double)Av[i] / Dv[i];
      if (r > bestAD + 1e-12) { bestAD = r; memcpy(argAD, a, sizeof a); argAD[0] = i; }
      if (Sn < Ni - 1) {
        if (r > bestADp + 1e-12) { bestADp = r; memcpy(argADp, a, sizeof a); argADp[0] = i; }
        double rf = (double)Av[i] / F;
        if (rf > bestAF + 1e-12) { bestAF = rf; memcpy(argAF, a, sizeof a); argAF[0] = i; }
      }
    }
    rec(i, w);
  }
}

static void show(const char *name, double val, long *arg) {
  printf("%-34s %.6f  at (", name, val);
  for (int i = 1; i <= arg[0]; i++) printf("%ld%s", arg[i], i < arg[0] ? "," : "");
  printf(")\n");
}

int main(int argc, char **argv) {
  n = atoi(argv[1]); wmax = atoi(argv[2]);
  if (n > MAXN || (long)n * wmax + 1 >= MAXW) { fprintf(stderr, "too large\n"); return 1; }
  cnt[0][0] = 1; S[0] = 0; Dv[0] = 0; Av[0] = 0; mv[0] = 0; supp[0] = 1;
  rec(0, 1);
  printf("n<=%d wmax=%d: %lld lists (all prefixes included), %lld non-peelable, violations=%lld\n", n, wmax, total, nonpeel, viol);
  show("max A/D (all lists)", bestAD, argAD);
  show("max A/D (PESS promise)", bestADp, argADp);
  show("max A/F (PESS promise)", bestAF, argAF);
  show("min D/J (non-peelable lists)", minDJ, argDJ);
  printf("reference: 2/(3 pi) = %.6f, 3 pi + 1 = %.6f\n", 2.0 / (3.0 * M_PI), 3.0 * M_PI + 1.0);
  return 0;
}
