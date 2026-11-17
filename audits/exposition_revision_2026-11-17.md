# Exposition revision — 17 November 2026

A reader's report on presentation was supplied; this records how each point was handled. **No statement, proof step or constant changed**: the edits move, rename, merge or explain. All 40 pages of the rebuilt paper were inspected.

## Order and repetition

- §1.2 now has eight lines that point into §2 instead of a second account of the ideas; the figure of the sampler moved into §2.2.
- "Where the exponent 1/4 comes from" moved from §9 into §2.8 ("Why not faster?"). The two cost expressions are now related explicitly: `S+M/(S√Δ)` ties the sample size to the number of bins, and decoupling them, `p+(M²/(pΔ))^{1/3}`, has the same optimum `√M/Δ^{1/4}`.
- §4 and §5 were swapped: the body now follows the overview (procedures and Theorem 1.2, then structure, then Theorem 1.1). §5 states that it does not depend on §4.
- With the requested additions (notation table, dependency diagram, second example, derivations) the preliminaries now begin on page 12 and the first proof on page 14; the overview is longer, the repetition is gone.

## Case split and vocabulary

- Algorithm 1's branches are now *near-binary* and *far from binary*, after the computable deviation `A`. §2.6, §5 and §6 say that `F` is unknown, that large `A` certifies `F>A/21`, and that small `A` makes the kernel small whatever `F` is; `(1,1,4,8,…,2^{n−1})` has `A=1` and `F=N/4`. *Sparse/dense* now only names the surplus split inside the modular solver. Figure 3 is the dependency diagram of both levels; Table 3's rows follow the new names.
- Instances with `Σa_i<2^{n−1}` are no longer called dense (§2.8, §9, open problem 1, Appendix E).
- `F` is the *surplus* throughout, *excess* only the vector `E`; Lemma 4.2 is *witness recovery* everywhere; memory is counted in *cells*.

## Symbols

`Σ_i` → `𝒱_i` (via the `\Sig` macro); the block exponent `i` of (13) → `ℓ` from the start; circuit `𝒜` → `𝒬`; matrix `𝐀` → `𝐇`; the flag probability `p` → `sin²θ` (Lemma 3.1, (5), Appendix A); the solution count `t` → `τ`; the residue in Lemma 4.4 → `r_0`; the trial label `t` → `r` and the label range `R` → `p̄`; `J_pr` → `|𝒫|`; the block count `K` in the cores proof → `N/Q`; `s` in Appendix C → `|𝒱_n|`; coordinate domains `D_c` → `𝒳_c`; pattern at position `i` → `π^{(i)}` with generic coordinates `w_1,…,w_4`. The notation table opens §2 and adds `q, h, J, K, s, p̄`; §4 starts with one line translating `(a_i, N, σ)` into `(β_j, M, g)`.

## Connecting the halves

Remark 5.3 (One Fourier transform) and §2.6 show that `D=‖E‖₁=F+h`, that `Φ−Ψ` is the Fourier transform of `E` at a real frequency, that on the grid `θ=2πk/J` it gives the sampler's `X_k` (with `|Φ−Ψ|≤D` the sampler's bound), and that Lemma 5.2 evaluates it at `3π/J`, between the grid points `2π/J` and `4π/J`. The abstract (275 words, previously 323) now presents this as one object used twice, keeps the PESS trade-off and its polynomial-space case together, and places the random-inputs result last with "a different method".

## Proofs

- Proposition 4.7 opens with an outline; Lemma 4.6 (*Random bins*) states once the three properties of a random bin and proves the moment bound; the proposition explains the empty bins (they make the marginal probability `1/p̄` independent of `p`, so (8) is exact) and marks both uses of `Δ≥M/S`.
- Theorem 7.2(2) and Remark 7.5 instantiate Lemma 4.6 with random linear maps and with residue bins over coordinates.
- Lemma 4.4 spells out the target-residue update during unranking.
- Smaller points: §2.4 derives the bin cost; §2.9 explains why parts have sum `1` (to exclude the empty part) and why `z` is balanced (Lemma D.3); Figure 4 no longer mentions Algorithm 2's light buckets and §8 uses the block order `L, T, R`; caps and verification are stated once in §3; QRACM and the averaged success probability are explained once each; "Further consequences" is a list; the history paragraph points to Table 1; Appendix B adds that `g`, hence `a`, is fixed.

## Not done

The second example adds a row to Figure 1 rather than a separate running example. No section was removed. The arXiv build follows automatically.
