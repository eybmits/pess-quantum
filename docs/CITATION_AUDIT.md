# Citation scope — binary-first rewrite, 30 October 2026

The current manuscript cites the original algorithmic and structural sources directly and removes the former reconstructed `0.262777…` benchmark. That derivation and its seven-sum dependency remain in historical versions; they are not a current comparison claim. Numeric citations and bibliography formatting follow the official LIPIcs style.

## Primary-source checks for this rewrite

- **Allcock et al.** The [full version](https://arxiv.org/abs/2111.07059), Theorem 6.3, supplies the binary PESS `O*(N^(2/5))` quantum bound. Its quantum-memory model and residue-counting/element-distinctness implementation support the QRAQM comparison in the result table. The current algorithm instead uses fixed classical data with coherent reads (QRACM); its polynomial active workspace excludes the QRACM access device. This is a comparison of stated upper bounds in identified models.
- **Jin–Wu.** In the [ICALP 2024 paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf), equation (3) defines the same excess quantity as our `F`. Their Lemma 6 and equation (8), under the no-promised-proper-prefix normalization, give per-coordinate sorted deviation bounds when the excess is bounded by `Δ`. The present sorted-stability lemma proves the aggregate `A≤17D`, hence `A<34F` under PESS, without that normalization. The current main proof does not invoke their small-excess algorithm as a black box.
- **Jin–Williams–Zhang.** The [ESA 2025 paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf) is the source for the cited classical `O*(N^(1/3))` worst-case upper bound. The paper compares this with the new quantum exponent; it asserts no classical lower bound or quantum/classical separation.

The main paper credits standard Grover search, amplitude amplification, approximate QFT, collision sample-and-search, and residue-counting tables as prior tools. The contribution is the stated structural control and carry reductions together with the excess-sensitive quantum procedures, including the joint bin-population/excess estimate.

## Other related work and scope

- [Bhati et al., arXiv:2610.31056v1](https://arxiv.org/abs/2610.31056v1) is publicly available; earlier unavailability statements are historical. Its subexponential-weight and average-case results have different promises. In particular, an average-case quarter exponent is not a worst-case guarantee for every binary PESS instance. No exhaustive overlap review is claimed by this rewrite.
- [Czyżewska et al., arXiv:2610.25338v1](https://arxiv.org/abs/2610.25338v1) concerns dense total-search regimes; those promises are kept distinct from the current worst-case statement.
- [Gao et al., arXiv:2604.04656](https://arxiv.org/abs/2604.04656) concerns lattice algorithms for bounded coefficients. The bibliography retains its identified source version; this rewrite does not silently substitute a later revision.

The older [citation audit snapshot](../history/2026-10-25-before-expanded/docs/CITATION_AUDIT.md) and dated reviews retain their original scope. Source checks and AI-assisted analysis are not independent human approval, a complete novelty assessment, or a formal proof certificate.
