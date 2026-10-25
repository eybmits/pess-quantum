# VTAA comparison and claw interface — 13 October 2026

This audit supports the revision of commit `66c7f43`. The paper keeps its `3/11` main result. The comparison below replaces the weaker dense-only `2/7` comparison with a closer hybrid that uses the **current paper's collision routine** together with a previously published variable-time strategy. It is a derivation made for this revision, not a published `5/18` PESS record or an optimality barrier for prior techniques. The earlier [novelty audit](novelty_clarification.md) remains dated provenance.

## Sources and attribution boundary

[Allcock et al., arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2), Fact 2.6, Lemmas 3.9–3.10 and Algorithm 4 were read again for this revision. They already provide variable-time amplification and sparse useful-bin analysis. Their Algorithm 4 amplifies prime selection, counting-table construction and bin search together. Lemma 3.9 assumes an upper bound on exact solution pairs; Algorithm 4 first tries direct pair search to handle inputs violating that bound. The present comparison follows that architecture but substitutes the current Lemma 4, retaining its dependence on multiplicity `h`.

[Ambainis, STACS 2012, Theorems 1–2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol014-stacs2012/LIPIcs.STACS.2012.636/LIPIcs.STACS.2012.636.pdf) distinguishes maximum stopping time from root-mean-square stopping time and explicitly derives a truncation-based version. The truncation below makes this point visible instead of omitting the maximum-time term. In Allcock et al., the relevant pinpoint is **Fact 2.6**, inside Section 2.5, not a Section 2.6.

The calculations below are our specialization and parameter analysis. They do not invoke the current joint fixed-prime useful-bin lemma. This matters: invoking that lemma would fail to isolate its contribution.

## Setup and dyadic guesses

Let `N=2^m` be the number of subset representations, and let `1≤Δ<N` be the supplied excess lower bound. Put

`d=ceil(Δ/(2m))`.

For each `h∈{2,4,…,N}`, set `L=ceil(d/h)`. Since `h` divides `N` and `d≤N`, these parameters satisfy `Lh≤N`; also `Lh≥d`. If the actual excess is at least `Δ`, the same dyadic argument as Section 5 supplies one scale with at least `L` distinct values of multiplicity in `[h,2h)`. Select any `L` such values for analysis only. The algorithm does not identify them. The constructions below run on every guessed scale with prescribed clocks, whether or not that scale is correct.

All `O*` and `Ω*` factors below are polynomial in the input encoding length, including `m` and the bit length of signed weights. In particular, the prime-collision factor `γ` from Section 3 is polynomial. The prime scale is rounded to a power of two within a factor of two whenever it is at least two; small scales use whole-list search as specified below.

## Dense branch

Write `x=N/h` and `P_s=x^(2/5)`. If `L≥P_s`, set

`A=(N²/(Lh²))^(1/4)`.

The branch condition implies `A≤L`, because it is equivalent to `L^5≥(N/h)^2`. Also `A≤N/h`. If `A≥2`, choose the largest power of two `P≤A`, so `A/2<P≤A≤L` and `P≤N/h`.

For a random prime in `[P,2P]` and a uniform residue, let `Y` count selected distinct values in that bin, and `B` count all subset representations in the bin. Pairwise prime-collision estimates give

`E Y≥L/(2P)`, `E Y²≤L/P+γL²/P²`, and `E B≤N/P`.

Paley–Zygmund therefore gives inverse-polynomial probability of `Y≥L/(4P)` when `L≥P`. Markov with a sufficiently large polynomial cutoff `B_* = O*(N/P)` makes `Pr[B>B_*]` smaller than half that probability. A union bound then leaves inverse-polynomial probability of both events, without assuming independence. Use `K=max{1,floor(L/(4P))}=Θ(L/P)` and apply the current Lemma 4 to the bin, padded to `B_*`; bin sizes below `Kh` are rejected. Polynomially many trials suffice. Their cost is

`O*(P+(N²/(PLh²))^(1/3)) = O*(A) ≤ O*((N²/d)^(1/4))`.

If `A<2`, whole-list Lemma 4 with `(B,K,h)=(N,L,h)` costs `O*(A^(4/3))=O*(1)`. Thus no invalid modulus or small-`L` endpoint is hidden in this branch.

## Sparse branch: pair count and stopping-time moment

Now suppose `L<P_s`. If `P_s<2`, whole-list search again costs only a constant, because

`(N²/(Lh²))^(1/3) = x^(2/3)/L^(1/3)` and `x<2^(5/2)`.

Otherwise choose the largest dyadic `P≤P_s`. Then `P=Θ(P_s)`, `2≤P≤N/h`, and `L/P<2`. The latter permits the usual sparse occupancy bound even if rounding makes `P≤L` by a constant factor.

Let

`Q=Σ_v m_v(m_v−1)`

count **ordered distinct** equal-value representation pairs. Run a capped Grover search over the `N²` ordered pairs, rejecting equal positions and verifying exact sums. If `Q>N²/P`, the marked fraction exceeds `1/P`, so `O*(sqrt(P))` time suffices for constant success. A constant number of repetitions gives any chosen constant success above `2/3`. Its clock is unchanged if this condition is false. Failure of this preliminary search is not treated as proof that `Q≤N²/P`; the correctness proof splits into the two cases.

In the case `Q≤N²/P`, diagonal pairs contribute `N`, exact off-diagonal pairs contribute `Q`, and unequal-value pairs use the prime-collision estimate. Hence, for a random prime and residue,

`E B² ≤ (N+Q)/P + γN²/P² = O*(N²/P²)`.

The diagonal term is absorbed because `P≤N`. This is the `s=0` moment calculation underlying the older variable-time method, written with the diagonal convention explicit.

One base trial coherently selects a prime and residue, builds its table, rejects when `B<h`, and otherwise runs current Lemma 4 with `(B,K,h)=(B,1,h)`. All prime-selection and search seeds remain in work registers. The table is **inside** this variable-time trial. Using a dyadic stopping schedule only changes constants and logarithmic factors. Its stopping time obeys

`τ=O*(P+(B/h)^(2/3))`.

By concavity, `E B^(4/3)≤(E B²)^(2/3)`. Consequently a known polynomially enlarged upper bound `R` can be chosen with

`sqrt(E τ²) ≤ R = O*(P+(N/(Ph))^(2/3))`.

For the selected-value count, the same first and second moments as above give

`Pr[Y>0] ≥ (E Y)²/E Y² ≥ L/[4(P+γL)] = Ω*(L/P)`,

where the last equality uses `L/P<2`. A bin containing a selected value contains at least `h` equal representations, so Lemma 4 succeeds there with constant probability. The base trial thus has success at least a known bound `ρ_0=Ω*(L/P)`. Bounded prime sampling has a constant failure allowance; conditional on success its prime is uniform. This only changes the constant in `ρ_0`.

## Maximum time, truncation and incorrect guesses

Choose a fixed constant `C≥2` and stop a base trial after

`H=C R/sqrt(ρ_0)`.

Markov applied to `τ²` bounds the removed probability mass by `R²/H²=ρ_0/C²`. This loses at most that much success probability, so the truncated base trial still succeeds with probability at least `(1−1/C²)ρ_0`. Its maximum time is now `H`.

The standard VTAA bound `O*(T_max+T_av/sqrt(ρ))`, applied to this trial, is therefore `O*(R/sqrt(ρ_0))`; the maximum-time term is included. This is also the truncation mechanism behind Ambainis's Theorem 2. Only a classical verified witness is required, so discarding a small fraction of the original successful branches is harmless. Work registers and explicit stop flags supply the controlled continuation and inverse operations. Exact final comparison excludes erroneous witnesses.

Use the known promised bounds to prescribe the outer amplification clock as well, with its logarithmic factors, and cap the whole call at that clock. If a dyadic guess or the pair-count assumption is false, neither a stopping-time moment nor a success probability is asserted, but the cap still supplies the claimed resource bound. If `Q>N²/P`, the preliminary pair search already supplies the success guarantee. If `Q≤N²/P` and the dyadic guess is correct, the bounded VTAA call supplies it. Thus the two cases cover every promised input without a test that certifies which case holds.

The largest workspace is at most the charged maximum time, up to word factors. Table construction uses reversible evaluation with polynomial overhead; sequential dyadic guesses reuse memory. Approximate gates use the same polynomial-bit precision and adjoint convention as Section 5. No full end-to-end circuit or Lean verification is claimed here.

## Uniform cost and PESS exponent

For `P=Θ((N/h)^(2/5))`, the two terms in `R` balance. Including sparse amplification gives

`R/sqrt(ρ_0) = O*(N^(3/5)/(sqrt(L) h^(3/5)))`

`= O*(N^(3/5)/(sqrt(Lh) h^(1/10))) ≤ O*(N^(3/5)/sqrt(d))`.

The preliminary `sqrt(P)` cost is smaller. Together with the dense branch and the polynomial number of scales, this proves the internal comparison bound

`O*(max{(N²/Δ)^(1/4), N^(3/5)/sqrt(Δ)})`.

Replacing `d` by `Δ` costs only polynomial factors. In the structural reduction, `N′=O(2^k)` and `Δ=Ω*(2^(2k−n))`, hence the reduced cost is

`O*(max{2^(n/4), 2^(n/2−2k/5)})`.

Balancing the second term with the classical small-excess cost `2^(k/2)` gives `k=5n/9` and PESS exponent `5/18`; `1/4<5/18`. Floors, list lengths `k` or `k+1`, and the reduction's polynomial denominators do not change that exponent. The same capped small-excess procedure and sequential enumeration handle false excess guesses. For sufficiently small `n`, exhaustive search covers the constant-size endpoint.

The new theorem's `3/11` exponent improves this hybrid by

`5/18−3/11=1/198`.

The comparison is intentionally conservative about attribution: its multiplicity search belongs to the current paper, whereas its setup-amplification and moment architecture are older. No claim is made that `5/18` is the strongest conceivable algorithm obtainable from the earlier literature.

## Claw-interface review and validation status

The revised [Section 4 source](../history/2026-10-25-before-expanded/manuscript/walk.tex) was read during this audit. It specifies two clean length-`t` value oracles of cost `τ`, separately charged read-only preprocessing, a unitary trial and its adjoint costing `O*(t^(2/3)τ)` on every input, candidate original indices, an exactly verified flag, and success at least `1/2` whenever a claw exists. It treats constant `t` directly and bounds workspace by charged time. The input word length and hashing arithmetic incur the polynomial factors allowed by `O*`.

Beyond the directly checked constant-size cases, its shared pairwise-independent hash has range `R=Θ(t²)`. Among at most `2t` distinct tagged records, a union bound makes accidental equality probability less than `1/100`. A true claw is preserved by every seed; on the event of no accidental equality the published equal-length single-claw routine applies. Constant repetition therefore reaches the stated success probability, with exact comparison rejecting all false candidates. Side-specific dummy records and the coloring in Lemma 4 prevent an invalid position or the same original position from being accepted as the two sides of its collision.

The wrapper also explains its bounded schedule on claw-free inputs, stored seeds and deferred measurement outcomes, padding of stopped branches, and controlled clean-oracle calls via compute–controlled-copy–uncompute. These give the adjoint on all work registers while leaving the preprocessing table unchanged. An output candidate need not have clean workspace, since amplification uses the trial together with its actual adjoint. This is consistent with Lemma 4: that lemma only needs a positive constant success probability per sampled claw instance and separately repeats its entire trial to reach `1/2`.

The revised Section 7 comparison was also read against the derivation above. Its rounded sparse scale requires `L/P=O(1)`, not strict `L<P`; dyadic rounding preserves that condition. Its dense optimum is admissible by the stated branch condition. No substantive discrepancy was found in these two manuscript additions during this source review. Build, page count, rendered review, arithmetic checks, source-archive reproduction, repository checks and Git/CI state are not predeclared here. Their observed results belong to [current validation](../checks/submission_revision.json).

This is an AI-assisted source and mathematical review. It is not independent human sign-off, a proof of novelty against all possible prior combinations, or a complete formal verification of the quantum algorithm.
