# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The current manuscript presents the binary PESS argument first, following the [30 October rewrite proposal](reference/rewrite_proposal_2026-10-30.txt). It retains the complete results and proofs, with bounded-digit generalizations and implementation details in appendices. The target is **ICALP 2027, Track A: Algorithms, Complexity and Games**, using the official, unmodified anonymous LIPIcs class. The current full paper has **26 pages**: title page, thirteen main-text pages, one reference page and eleven appendix pages. These are editorial counts, not confirmed Track A limits.

## Result and method

For `N=2^n` subsets of positive integer weights with total weight `W<N−1`, the **Binary PESS theorem** gives quantum time **`O*(√N/S)`** using **`O*(S)` QRACM records**, for `1≤S≤N^(1/4)`. In particular, both time and classical table memory are **`O*(2^(n/4))`**. QRACM means quantum random access to classical memory: tables are constructed classically and remain fixed during each quantum search. Construction and storage are charged. Polynomial active quantum workspace is in addition to the QRACM access device.

The proof starts with a classical statement: sorting gives total deviation `A=∑|aᵢ−2^(i−1)|≤17D`, and hence `A<34F` under the PESS promise. Here `F` is collision excess and `D` is interval discrepancy. One shared carry construction supplies both a small modular kernel and small instances retaining enough excess. The quantum part combines a Fourier sampler for sparse excess with a dense-collision procedure whose joint estimate controls bin population and usefulness. The overview includes an exact `(1,2,4,7)` example, a diagram, a notation table, and explicit algorithm interfaces.

The **Further results** section retains bounded-digit integer time `O*(√N/S)`, modular time `O*(S+√(N/S))` and the optimized `O*(q^(1/3))` consequence, a small-span bound, and a separate polynomial-total-space algorithm with expected time `O*(min{√A,F/√C₂})≤O*(√F)`. Complete proofs are in the appendices. The worst-case quarter exponent is not claimed with polynomial total space. The reconstructed `0.262777…` comparison has been removed from the active paper; historical versions remain preserved.

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make check       # integrity, recorded evidence, current finite structure checks and historical regressions
make paper       # rebuild and check the anonymous manuscript
make package     # prepare dist/PESS_ICALP_sources.zip; no submission
```

PDF work needs `latexmk`, a TeX distribution and Poppler. The source ZIP includes the anonymous active TeX, bibliography, overview figure and official template dependencies. [Reproduction instructions](docs/REPRODUCIBILITY.md) describe fresh ZIP builds and separate the two Lean packages from document checks. Current artifact hashes and results are recorded in [validation](checks/submission_revision.json).

## Provenance and verification

The preceding 17-page paper at commit `ed42cb3` is [archived](history/2026-10-30-before-binary-rewrite/README.md). Supplied PDFs remain byte-identical; the current paper is a deliberate rewrite, not a literal reconstruction of the earlier English PDF. The main text has six sections, with three appendices preserving precision, bounded-digit and further-result proofs.

The new [binary structural diagnostic](checks/check_binary_structure.py) checks 22,020 finite cases, including sorted stability, all three kernel branches, carry lifts and core-excess guarantees. These checks do not prove the general structural theorem, simulate the quantum algorithm, or certify resource bounds. See [claim boundaries](docs/CLAIMS.md) and [verification scope](docs/VERIFICATION.md).

Both Lean packages remain unchanged as version-specific historical evidence. The [supplied companion](formalization/README.md) records formal integer/binary specifications and defined hybrid-execution counters for an earlier manuscript; its certificate identifies that preserved PDF, not this rewrite. No fresh kernel run or formalization of the new sorted proof is claimed. The active paper's Lean paragraph was removed. `make certificate` checks consistency of the supplied records; `make lean` concerns the separate legacy Lean 4.19 component package.

The private repository identifies the author and is not an anonymous review artifact. A push does not submit or publicly release the paper. Inspect [GitHub Actions](https://github.com/eybmits/pess-quantum/actions) for the actual pushed commit. Final Track A rules remain to be confirmed. No public reuse license has been selected for the research; vendored LIPIcs files retain their own license. See [CITATION.cff](CITATION.cff), [citation scope](docs/CITATION_AUDIT.md), [revision history](REVISION_NOTES.md), and the [submission checklist](docs/SUBMISSION_CHECKLIST.md).
