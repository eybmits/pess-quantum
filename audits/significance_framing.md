> **Later revision, 21 September 2026:** The main binning proof and dense/sparse schedule described in this record have been replaced by one load/concentration lemma and one search schedule. See [the unified binning revision](unified_binning_revision.md). This record preserves the earlier audit; its isolation claims do not establish the replacement proof or its Lean coverage.

# Significance framing revision — 21 September 2026

The revision explains the significance of the established result. It adds no theorem, no general implicit-family claim and no DAG-path application. The theorem statements, mathematical proofs and Lean proof sources retain their previous scope.

## Main argument now made explicit

1. The joint sparse-bin lemma gives many distinct, size-controlled collision bins under one preprocessing choice.
2. That guarantee supports amplification over residues with one unchanged modular counting table, so construction is paid once.
3. The changed setup/search balance yields the sparse seventh-root term in the uniform collision-excess theorem, including preprocessing and a fixed budget on false promises.
4. The structural reduction needs a supplied excess lower bound of approximately `(N')^(1/6)` at the basic crossover. This is below the square-root hypothesis of the earlier fast-excess theorem and determines the `3/11` PESS bound.

The named comparison `1/3 -> 3/11` reduces the exponent by `2/11 ≈ 18.2%`, with ratio `2^(2n/33)` between exponential terms. It is not an 18.2% runtime reduction or a lower bound against every classical algorithm. The internal `2/7 -> 3/11` comparison isolates the gain within this construction; `2/7` is not presented as a published benchmark or a barrier to other approaches.

## Source-qualified novelty

The review rechecked [AHJKS v2, Section 1.2 and Algorithm 4](https://arxiv.org/html/2111.07059v2). That paper already identifies the difficulty of simultaneously obtaining useful and small bins and uses variable-time amplification for Shifted-Sums. Algorithm 4 is a **Shifted-Sums** algorithm: its amplified branch includes prime/residue selection, table construction and pair finding. The revised related-work text credits both the obstruction and its earlier treatment.

The local distinction is the multiplicity-scale joint estimate and the resulting uniform excess-sensitive fixed-table schedule. The schematic `(P+C)/sqrt(q)` versus `P+C/sqrt(q)` comparison explains fixed-cost setup accounting; it is not a reconstruction of AHJKS's variable-time complexity or a lower bound on its methods.

The earlier excess range is Jin–Wu's result, restated in [JWZ ESA 2025, Lemma 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf): `sqrt(N) <= Delta < N`. JWZ Theorem 1 supplies the named classical `1/3` benchmark. Improving that upper bound in QRAQM does not answer the classical version of their open question.

For the local sparse lemma, multiplicities lie in `[h,2h)`, and `4 Gamma L <= P <= N/h`. At least one-third of primes yield at least `L/4` distinct bins with size at most `4(Gamma+2)N/P`. These exact quantifiers remain in the lemma; the introduction summarizes them at a suitable multiplicity scale. The actual excess of a reduced instance may exceed its supplied lower bound.

## Files and scope

Revised abstract, introduction, technical overview, result comparison and related work; aligned the README and 25-minute video narration. A separate AI-assisted source/claim review checked attribution and quantifiers. This is not independent human expert review.

The full concurrent FOCS manuscript comparison remains open. The `0.262777368...` refinement remains separately attributed to the imported 7-SUM theorem. The formal companion still checks 340 component statements and does not verify the full quantum algorithm. None of these limits is removed by the stronger significance framing.

Validation is recorded in [submission_revision.json](../history/2026-09-21/checks/submission_revision.json), with rendered-layout evidence in [submission_visual_review.md](submission_visual_review.md).
