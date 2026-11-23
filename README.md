# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

**[ICALP version](build/PESS_ICALP.pdf)** (anonymous, for submission) · **[arXiv version](build/PESS_arXiv.pdf)** (the same paper with the author's name) · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [Current supplement](supplement/README.md) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. It holds **one paper** with two builds from the same files: anonymously in the official LIPIcs template for **ICALP 2027, Track A** (19 pages), and with the author's name in the `article` class for arXiv (19 pages). The only source file that differs is the frame (class and front matter); `make paper` fails if a label or citation has another number in the two builds or if either exceeds 20 pages ([record](audits/twenty_pages_lipics_2026-11-22.md)).

The paper descends from the version supplied on 10 November 2026, whose PDF and source bundle are preserved in [reference/2026-11-10](reference/2026-11-10/). The LIPIcs version of 17 November, with three results and a ten-page main text, is [archived](history/2026-11-20-lipics-version/README.md), as are the [40-page version](history/2026-11-17-before-short-version/README.md) and the [26-page paper](history/2026-11-10-before-new-version/) before it. [Current validation](checks/submission_revision.json) records pagination and hashes.

## Results and model

For binary PESS with `N=2^n` subsets of positive integer weights and total weight `W<N−1`, **Theorem 1.1** gives quantum time and a classical table read in superposition (QRACM) of size **`O*(2^(7n/32))`**. The exponent `7/32` is below `1/4`, the exponent that Bhati et al. (FOCS 2026) conjecture to be attainable classically in the worst case; this is a comparison with a conjecture, and no lower bound separates quantum from classical algorithms. The proof gives `0.2186`, and `7/32=0.21875` is a round number above it. **Theorem 1.2** is the trade-off: time `O*(√N/S)` with `O*(S)` cells for integer `1≤S≤N^(1/4)`, where `S=1` is polynomial space without QRACM. **Theorem 1.3** solves the modular problem in time `O*(2^(11n/40))`.

QRACM provides coherent access to tables built classically and fixed during each search. Table construction and storage are charged. Polynomial active quantum workspace is separate from the ideal QRACM access device; no result that uses a table is a polynomial-total-memory or hardware-cost claim.

The new ingredient is the excess sampler: the excess `f−1` has a Fourier transform that is a product over the input numbers. A sampler with windows prepares part of this product directly. One table (plain, or with representations in the sense of Howgrave-Graham and Joux) and one procedure for instances with many collisions complete the toolbox. Two reductions by `A=∑|aᵢ−2^(i−1)|` then give Theorems 1.1 and 1.2; they need only an elementary form of the structural property of Jin and Wu. See [claims and assumptions](docs/CLAIMS.md).

For `n` independent uniform numbers of size `Θ(2^n)` the paper gives a fourth result, **Theorem 1.4 (random inputs)**: quantum time and QRACM `O*(2^(n/5))` with success probability `1−o(1)`, where the best known classical algorithm takes `O*(2^(n/4))` with success `Ω(n^{-2})` ([audit](audits/random_inputs_high_success_2026-11-19.md)). It is an average-case statement, and its proof has not been read by a human expert.

The paper has a title page and seven sections and no appendix: introduction with the four theorems and the AI declaration; techniques (from page 3); preliminaries (5); a table and two procedures with the proof of Theorem 1.3 (6); Theorems 1.1 and 1.2 (10); Theorem 1.4 (12); open problems (18); references (18). The pages read for sure, 2–11, contain the introduction, the techniques and the proof of Theorem 1.3, and reach into the proofs of Theorems 1.1 and 1.2. [Reading guide](docs/READING_GUIDE.md).

The [36-page version](history/2026-11-22-36-page-version/README.md) holds what was cut. Earlier versions are archived under `history/`; the earlier random-inputs proof with success `Ω(n^{-2})` is a [draft note](notes/random-inputs/README.md).

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make paper       # build both PDFs, compare their numbering, validate and preflight
make package     # anonymous ICALP sources and supplement, and the arXiv source archive
make check       # integrity, recorded evidence and scoped regression checks
```

`make paper` writes `build/PESS_ICALP.pdf` and `build/PESS_arXiv.pdf`. Both compile copies of `manuscript/`; for the ICALP build `frame-icalp.tex` takes the place of `frame.tex`, the only file that names the author. The build stops on any LaTeX warning, on any identifying text in the ICALP sources or PDF, and if a label or citation has another number in the two builds. `make package` writes `dist/PESS_ICALP_sources.zip` and `dist/PESS_ICALP_supplement.zip` (anonymous) and `dist/PESS_arXiv_sources.zip` (author named, supplement as ancillary files under `anc/`); each source archive is extracted, compiled with `pdflatex` alone and compared with the built PDF.

PDF work requires `latexmk`, a TeX distribution and Poppler. The source archives contain the active sources, the built bibliography and the unchanged `plainurl.bst`; the ICALP archive also has the unchanged LIPIcs class. [Reproduction instructions](docs/REPRODUCIBILITY.md) distinguish layout validation from mathematical evidence.

The [supplement guide](supplement/README.md) describes safe bounded reproduction, the optional full experiments, and the separate Lean 4.24 check. Original supplied programs and outputs remain unchanged under [supplement/supplied](supplement/supplied/). Fresh validation is recorded separately in [supplement_validation.json](checks/supplement_validation.json).

## Evidence and provenance

The current supplement formalizes the lemma on sum and rank, the carry identities and injectivity, and the lifting arguments of the reduction for small `A`. It does **not** formalize the structural property, the reduction for large `A` or the quantum algorithm. Theorems 1.1 to 1.3 rest on the written proofs of Sections 4 and 5, which were checked by AI tools and by finite computations; they have no formal proof, and no human expert has read them. The programs and the Lean file keep the names of earlier versions of the paper: *surplus* for the `F`-value, *deviation* for `A`, *stability* for the structural property of the 36-page version, *rank strip* for the lemma on sum and rank, *kernel* for the modular instance of the reduction for small `A`, *cores* for the lists of the reduction for large `A`, and *sparse* and *dense route* for the procedures for small and large `F`. Numerical experiments check finite identities and inequalities; the random-instance experiments are exploratory. Theorem 1.4 rests on its written proof; `moment_checks.py` tests only its finite counting inequalities and the shape of its local estimate. [Verification scope](docs/VERIFICATION.md) gives the exact boundaries.

The two earlier Lean packages remain unchanged, version-specific historical evidence: the [Lean 4.35 artifact](formalization/README.md) and the [Lean 4.19 components](lean/CURRENT_STATUS.md). Their older manuscript bindings do not certify this version. The 22,020-case diagnostic from October and earlier regression suites likewise retain their original scope.

The private repository identifies the author. The anonymous PDF, source archive and supplement are separate review artifacts. A private push does not submit or publicly release the paper. Consult [GitHub Actions](https://github.com/eybmits/pess-quantum/actions) for the actual commit, [venue preparation](docs/ICALP_2027.md) for policy status, the [15 November review](audits/review_2026-11-15.md) for the latest corrections and remaining minor points, and [revision notes](REVISION_NOTES.md) for preserved history. No public reuse license has been selected for the research; vendored assets retain their own licenses.
