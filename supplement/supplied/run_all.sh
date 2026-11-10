#!/bin/bash
# Regenerates every number quoted in the appendix "Test programs and formalisation".
# Needs gcc, Python 3 and numpy.  Takes roughly half an hour on two cores; almost all of
# that time is the exhaustive search with n <= 7.
set -e
cd "$(dirname "$0")"
mkdir -p results
gcc -O2 -o code/stability_exhaustive code/stability_exhaustive.c -lm
gcc -O2 -o code/stability_search code/stability_search.c
(
  for cfg in "4 120" "5 70" "6 44" "7 48" "8 22"; do ./code/stability_exhaustive $cfg; echo; done > results/stability_exhaustive.txt
) &
(
  python3 code/structure_check.py > results/structure_check.txt
  python3 code/sampler_check.py > results/sampler_check.txt
  python3 code/dense_bin_check.py > results/dense_bin_check.txt
  python3 code/dense_moments_check.py > results/dense_moments_check.txt
  ./code/stability_search 120 11 > results/stability_search.txt
  { python3 code/avgcase_tree.py 5 8 40 4.0 1; python3 code/avgcase_tree.py 9 10 30 4.0 1; } > results/avgcase_rho4.txt
  python3 code/avgcase_tree.py 5 9 40 1.0 4 0.5 > results/avgcase_rho1.txt
) &
wait
echo done
