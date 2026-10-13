# Novelty clarification — 13 October 2026

This revision follows the critical review of the reconstructed accessible manuscript at commit `f9f038ca7905ed6985e83ea0b98d3f0afd30e8d4`. It sharpens attribution and the internal comparison without changing the two main theorem statements or claiming a new proof certificate. The supplied [PDF](../reference/PESS_STOC_accessible.pdf) remains unchanged. The current [source](../manuscript/PESS_Complete_Paper.tex) deliberately differs from that PDF in the introduction, related work and shortened non-proof exposition in Section 6.

## What changed

- The introduction now states the sparse-excess requirement of the structural reduction, the joint useful-bin/load obstruction and the precise increment over the closest quantum analysis.
- The earlier quantum PESS bound `O*(2^(2n/5))` is explicitly attributed to Allcock et al., alongside the classical `O*(2^(n/3))` benchmark.
- Section 7 credits earlier sparse useful bins and distinguishes the fixed-prime guarantee and setup accounting. Its short internal `2/7` comparison isolates a contribution while keeping `3/11` the sole PESS headline result.
- Ordinary PESS is correctly identified as a special case of Chukhin et al.'s modular problem; the comparison uses the actual runtime rather than an incorrect separation of promises.
- The FOCS comparison remains bounded by the public sources identified on 13 October. No conclusion about the complete unpublished technique overlap is asserted.

Repeated introductory exposition was shortened to retain the 12-page target with unchanged typography and no figures. Actual page count, rendered review, preserved proof/source comparisons, archive reproduction and package results belong to [the final validation record](../checks/submission_revision.json); this note does not predeclare their success.

## Primary-source comparison

[Allcock et al., arXiv:2111.07059v2](https://arxiv.org/html/2111.07059v2) already addresses useful-bin/size dependence. Lemma 3.10 includes sparse occupancy, so `P≫L` alone is not our novelty claim. Lemma 3.9 bounds a product of bin sizes assuming an upper bound on solution pairs. In Algorithm 4, the sparse branch amplifies steps 4–6, including the counting-table construction. Theorem 6.3 gives quantum PESS time `O*(2^(2n/5))`.

Our Lemma 3 instead controls selected-value load and concentration jointly for a constant fraction of fixed primes, without a bound on the total number of collision pairs. This supports the Section 5 schedule: select a prime and construct its table outside residue amplification, then use trials with a common clock. The novelty claim is this joint guarantee, the multiplicity-sensitive composition and the resulting uniform excess bound, not the underlying amplification or unranking primitives.

[Jin and Wu, ICALP 2024, §3.2](https://doi.org/10.4230/LIPIcs.ICALP.2024.94) supplies the earlier dense-bin comparison. [Jin, Williams and Zhang, ESA 2025](https://doi.org/10.4230/LIPIcs.ESA.2025.86) supplies the classical structure and reduction; its Lemma 6 fast-excess interface assumes excess at least `√N`. Our reduction needs an excess as small as `N^(1/6)/poly(log N)` at the crossover. This is a comparison of stated interfaces, not an impossibility claim about other uses of the prior methods.

## Derivation of the internal dense-bin comparison

This is our comparison using the current collision primitive with a restricted dense-bin analysis. It is neither a published `2/7` PESS record nor a lower bound on single-bin algorithms. The earlier full derivation is preserved in [the historical comparison source](../history/2026-09-21/manuscript/comparison_single_bin.tex). The following gives the parameter check using the current integer convention.

Set `d=ceil(Δ/(2m))`. A correct dyadic multiplicity scale supplies at least `L=ceil(d/h)` selected distinct values, each with multiplicity at least `h`, with `Lh≥d` and `Lh≤N`. For `2≤P≤L`, the usual second-moment bound on selected values in a random bin gives inverse-polynomial probability of at least `L/(4P)` selected values. A polynomially enlarged Markov cutoff on total bin size leaves inverse-polynomial probability of a bin that is both useful and of size `O*(N/P)`. These events need not be independent. With `K=max{1,floor(L/(4P))}=Θ(L/P)`, Lemma 4 gives capped cost

`O*(P + (N²/(PLh²))^(1/3))`.

Polynomially many independently sampled tables/bins suffice; no sparse-residue amplification is used in this comparison. Put

`A=(N²/(Lh²))^(1/4)`, `P*=min{A,L}`.

When `P*≥2`, rounding down changes only constants. If `P*=A`, both setup and search cost `O*(A)`, and `A≤(N²/d)^(1/4)` because `Lh²≥d`. If `P*=L`, setup is at most `A` and search costs `(N/(Lh))^(2/3)≤(N/d)^(2/3)`.

When `P*<2`, use the whole list with `K=L`. If `A<2`, its cost `(N²/(Lh²))^(1/3)=A^(4/3)` is constant. Otherwise `L<2`, hence `L=1` and `d≤h`; its cost `(N/h)^(2/3)` is at most `(N/d)^(2/3)`. Thus rounding and the high-multiplicity cases preserve the same bound. Trials remain capped on false guesses and accept only exactly verified witnesses. Sequential dyadic scales contribute only polynomial factors. Replacing `d` by `Δ` gives

`O*(max{(N²/Δ)^(1/4),(N/Δ)^(2/3)})`.

For an excess scale `F≈2^k`, the classical reduction supplies `N′=O(2^k)` and `Δ=Ω*(2^(2k−n))`. Substitution gives

`O*(max{2^(n/4),2^(2(n−k)/3)})`.

Balance the small-excess cost `2^(k/2)` against the decreasing second term: `k/2=2(n−k)/3` yields `k=4n/7` and exponent `2/7`; the first term has smaller exponent `1/4`. The current uniform theorem instead balances at `k=6n/11` and gives `3/11`. The difference `2/7−3/11=1/77` measures this particular comparison; it does not claim optimality of either route.

## Ordinary versus modular PESS

[Chukhin et al., arXiv:2608.07309v1, Definition 4.1 and Theorem 4.2](https://arxiv.org/html/2608.07309v1) considers positive weights and modulus `q≤2^n−1`, with runtime `O*(3^(2n/7))`. For an ordinary PESS instance with integer total `W<2^n−1`, choose `q=W+1≤2^n−1`. Every subset sum lies in `[0,W]`, so congruence modulo `q` is exactly equality for these sums. This is a direct special case, with no extra items or exponential preprocessing.

The resulting runtime is `O*(2^((2 log₂3)n/7))`, approximately `O*(2^(0.453n))`, slower than both the named classical `1/3` bound and the current `3/11` result. The source's target Subset Sum algorithm concerns another problem. This corrects the reconstructed paper and the favorable comparison sentence in [the earlier reconstruction audit](accessible_revision.md); that audit is retained as dated provenance, not silently rewritten.

## Scope of evidence

The main theorem and proof preservation, document checks and final source-archive reproduction are recorded in [current validation](../checks/submission_revision.json). No mathematical Lean source is intentionally changed, and no new kernel run is claimed by this editorial/comparison revision. The 340 recorded component statements remain narrower than the complete costed quantum algorithm. This is an AI-assisted source and derivation review, not independent human sign-off or an exhaustive priority assessment. No public posting or conference submission is part of the revision.
