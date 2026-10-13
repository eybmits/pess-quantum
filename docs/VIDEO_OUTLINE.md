# Presentation outline for the current paper

Updated for the 13 October 2026 accessible version. This is a proposed 25-minute explanation, not a recorded video or confirmation of conference requirements. Use the [current paper](../build/PESS_Complete_Paper.pdf) for theorem statements and [STOC preparation](STOC_2027.md) for dated policy guidance.

| Time | Topic | Essential point |
| --- | --- | --- |
| 0–3 min | PESS and Theorem 1 | Positive weights with total `<2^n−1`; exact example `(1,2,3)`; `O*(2^(3n/11))` in QRAQM |
| 3–6 min | Collision excess and Theorem 2 | Excess counts extra representations; uniform bound remains useful at sparse excess |
| 6–10 min | Modular bins and Lemma 3 | Counting table enables coherent access; bins must be both small and useful; joint load/concentration estimate |
| 10–14 min | Multiplicity-sensitive search | Coloring and restricted short lists preserve a claw; cite the imported bounded search and amplification interfaces |
| 14–18 min | One budget, per-scale attempts | `d=ceil(Δ/(2m))`; two inequalities choose `P`; whole-list branch for `h>N/P`, otherwise a table fixed during amplification |
| 18–22 min | Structural reduction and `3/11` | Explain binary structure and the balance `k/2=(3n−2k)/7`; reduced excess reaches `N′^(1/6)/poly(n)` |
| 22–25 min | Novelty, resources and scope | Credit primitives; identify `P≫L` range; distinguish restricted-input literature; state exponential memory and evidence limits |

The current paper has no internal `2/7` appendix or separate supplement. Do not present those older comparisons as part of this version. Separate tables per scale are allowed; fixed-table amplification does not mean a single table is shared by all scales.

Use only results present in the final paper. Update the concurrent-work comparison before recording if a full manuscript becomes available. The Lean companion checks components rather than the complete quantum algorithm. No new claims or missing proof steps should be introduced by the video.
