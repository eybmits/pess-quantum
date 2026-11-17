# Citation scope — supplied version adopted 10 November 2026

The active paper's bibliography and comparisons come from the newly supplied version. The title and technical scope now include modular sums, groups and vectors. Adoption and compilation do not constitute a fresh exhaustive novelty search. Version-specific source checks are identified below; earlier audits keep their original dates and scope.

## Recheck of 17 November 2026

Two reader reports asked for the 2026 references, on which the baselines in Table 1 rest, to be checked by hand. An AI-assisted check read every cited source in full: the arXiv and LIPIcs PDFs, the FOCS 2026 accepted-papers page, and Crossref for metadata. Its findings, and the changes made, are below. The author's own reading of each source remains open.

- [Chukhin et al., arXiv:2608.07309](https://arxiv.org/abs/2608.07309) (v1, 7 August 2026): the modular bound `3^(2n/7)` with QRAQM is its Theorem 4.2, the proof reduces to 7-SUM, and no Fourier structure is used. Its introduction says that nothing faster than `2^(n/3)` is known for PESS, quantum included. The paper now says "best worst-case bound", because Bhati et al. are faster on random inputs and on small weights.
- [Bhati et al., arXiv:2610.31056](https://arxiv.org/abs/2610.31056), FOCS 2026: Theorem 1.1, Theorem 1.3 and the conjecture of Section 8 are as cited. The paper is on the FOCS 2026 accepted list, but no proceedings pages or DOI existed on 17 November; recheck before submission.
- [Czyżewska et al., arXiv:2610.25338](https://arxiv.org/abs/2610.25338): title, authors and topic match (SIS, Equal Vector Sums, Minkowski and Blichfeldt in the dense regime).
- Randolph and Węgrzycki, STOC 2026: the topic is confirmed. The proceedings pages `1314–1325` and the DOI `10.1145/3798129.3800841` were taken from Crossref and added to the bibliography.
- Jin, Williams and Zhang, ESA 2025: the bounds `2^(n/3)` and `2^(2n/3)` in polynomial space, and the polynomial-space split into costs of about `F` and `2^n/√F`, are confirmed. Their open question asks for a classical improvement of `2^(n/3)`. The paper now says that Theorem 1.1 answers it for quantum algorithms with QRACM. Their reduction yields at most `200n^5` instances, one of which has the stated surplus; Appendix D now says so.
- Jin and Wu, ICALP 2024: the randomised `2^(0.4n)` algorithm was the first to beat `2^(n/2)`, and its row in Table 1 is restored. Their Section 3.1 gives the cited coordinatewise bound under their normalisation.
- Both classical algorithms branch on the surplus `F`, few or many solutions, not on the deviation `A`. §4 and the caption of Table 2 now say so, and the caption states the condition `Δ≥√M` of their many-solutions bound.
- Allcock et al., ESA 2022, with the full version arXiv:2111.07059: element distinctness inside a residue class, indexed access to residue bins and the QRAQM bound `2^(2n/5)` are confirmed, and the modular `2^(n/2)` bound is in the full version. Their own `2^(n/2)` algorithm for PESS is a dynamic program modulo a prime, not meet-in-the-middle; the introduction now credits meet-in-the-middle to Horowitz and Sahni only.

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
