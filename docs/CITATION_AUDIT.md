# Citation scope — supplied version adopted 10 November 2026

The active paper's bibliography and comparisons come from the newly supplied version. The title and technical scope now include modular sums, groups and vectors. Adoption and compilation do not constitute a fresh exhaustive novelty search. Version-specific source checks are identified below; earlier audits keep their original dates and scope.

## Primary-source checks

- [Jin–Williams–Zhang, ESA 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf): Theorems 1 and 2 give the cited classical worst-case exponent `1/3` and polynomial-space exponent `2/3`. Their Definition 3 uses the same excess `F`. Section 5 defines Pigeonhole Equal k-SUM with array entries in `[0,(n^k−1)/k)`; the adopted application now states that numeric range. Merely promising fewer than `n^k` distinct sums would not supply the no-wrap range used by the modular solver.
- [Ambainis, Theory of Computing 2005](https://tocbeta.cs.uchicago.edu/articles/v001a003/v001a003.pdf): the relevant range-invariance statement is **Theorem 3.1**, including symmetric partial properties. The new black-box appendix's supplied theorem-number citation was corrected accordingly. Its proposition concerns generic oracle collision finding, not a lower bound for structured PESS.
- [Jin–Wu, ICALP 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf), checked on 30 October: equation (3) uses the same collision excess; Lemma 6/equation (8) give coordinatewise deviation bounds under their normalization. The current paper proves its aggregate `A≤(3π+1)D` bound locally without importing their small-excess algorithm.
- [Allcock et al., full version](https://arxiv.org/abs/2111.07059), checked on 30 October: Theorem 6.3 provides the prior binary quantum `2^(2n/5)` bound, and Section 2.2 describes its memory model. The paper distinguishes QRAQM from fixed classical QRACM tables and credits the residue-counting construction.

The first two sources were checked directly during this adoption. The latter two retain the date and scope of the previous audit; they are not presented as a new full-paper literature review.

## Comparisons inherited from the supplied manuscript

- [Chukhin et al., arXiv:2608.07309](https://arxiv.org/abs/2608.07309) is cited for the recent modular quantum bound `3^(2n/7)` and Subset Sum algorithms. The adopted paper compares upper bounds in their stated models.
- [Bhati et al., arXiv:2610.31056](https://arxiv.org/abs/2610.31056) gives a deterministic `poly(n)·U^{O(1/log δ)}` algorithm for weights at most `U` with `nU<2^n−1` (Theorem 1.1), and an `O*(2^{n/4})` algorithm that succeeds with probability `Ω(n^{-2})` on `n` integers drawn uniformly from `{1,…,M}`, `M=Θ(2^n)` (Theorem 1.3); such inputs need not satisfy the pigeonhole promise. Its concluding section (p. 47) conjectures a classical worst-case `O*(2^{n/4})` algorithm. The paper describes these results accordingly since 15 November. The present paper's random-instance experiments are explicitly heuristic.
- [Czyżewska et al., arXiv:2610.25338](https://arxiv.org/abs/2610.25338) concerns dense total-search promises; these are not automatically interchangeable with unrestricted binary PESS.

The standard search, amplitude-amplification, QFT, sample-and-search and memory-model references are retained. A generic bin-query bound does not itself prove a lower bound for the subset-sum bin family. The discussion is framed through optimization of the present cost expression, with stronger reductions or within-bin procedures left open.

No independent human expert novelty sign-off, classical separation or optimality of the quarter exponent is claimed by this repository audit. The [historical citation snapshot](../history/2026-10-25-before-expanded/docs/CITATION_AUDIT.md) remains available with its original scope.
