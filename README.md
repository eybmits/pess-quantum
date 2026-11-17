# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

**[Read the current paper](build/PESS_Complete_Paper.pdf)** (anonymous ICALP version) · [Named arXiv version](build/PESS_arXiv.pdf) · [Editable LaTeX](manuscript/PESS_Complete_Paper.tex) · [Current supplement](supplement/README.md) · [ICALP preparation](docs/ICALP_2027.md)

Private research repository of Markus Baumann, LMU Munich. The active paper is the new version supplied on **10 November 2026**, under the title above, targeting **ICALP 2027, Track A: Algorithms, Complexity and Games**. Its PDF and source bundle are preserved in [reference/2026-11-10](reference/2026-11-10/); the preceding 26-page paper is [archived](history/2026-11-10-before-new-version/). The supplied PDF has 30 pages; the current short submission version of 17 November has 23 ([previous 40-page version](history/2026-11-17-before-short-version/README.md)). [Current validation](checks/submission_revision.json) records the actual rebuilt pagination and differences from the supplied artifact.

## Results and model

For binary PESS with `N=2^n` subsets of positive integer weights and total weight `W<N−1`, the **Integer sums** theorem gives quantum time **`O*(√N/S)`** with **`O*(S)` QRACM records**, for integer `1≤S≤N^(1/4)`. The largest budget gives time and classical table memory **`O*(2^(n/4))`**. Budget `S=1` gives `O*(2^(n/2))` time with polynomial space and no QRACM.

QRACM provides coherent access to tables built classically and fixed during each search. Table construction and storage are charged. Polynomial active quantum workspace is separate from the ideal QRACM access device; the quarter-exponent result is not a polynomial-total-memory or hardware-cost claim.

The proof reads one Fourier transform, that of the excess vector `f−1`, twice: on the frequency grid it samples colliding sums, and off the grid it proves stability. The new stability proof gives `A=∑|aᵢ−2^(i−1)|≤(3π+1)D`, hence `1≤A<21F` under PESS. A shared carry construction supplies a modular kernel and small cores retaining collision excess. Sparse and dense quantum routes yield the main bound. The paper also gives polynomial-space time `O*(2^(n/2))` directly from the sampler, modular time `O*(q^(1/3))`, an application to short integer solutions over `Z_p^d`, and bounds for near-binary inputs. Its black-box comparison concerns generic collision queries, not a lower bound for PESS. See [claims and assumptions](docs/CLAIMS.md).

The submission version (17 November) tells the story once, in a main text that fills the ten pages ICALP reads for sure (pages 2–11) in five sections: introduction, three stages, extensions and limits. After two reader reports the main text proves the excess sampler and the stability theorem, states the dense route, kernel, cores and black-box barrier precisely, and compares both branches with the classical algorithms; nine appendices hold the remaining proofs (24 pages, [body-revision audit](audits/body_revision_2026-11-17.md)). The random-inputs result (quantum `O*(2^(n/5))` with success probability `Ω(n^{-2})`) moved into a [draft note](notes/random-inputs/README.md); the groups `|G|^(2/5)` bound, vector sums, separable keys and Equal k-SUM, the small-total corollary and the long sharpness appendix were removed and remain in the [archived version](history/2026-11-17-before-short-version/README.md). See the [short-version audit](audits/short_version_2026-11-17.md); the 23-page version before the body revision is [archived](history/2026-11-17-before-body-revision/README.md).

## Reproduction

```sh
python3 -m pip install -r requirements.txt
make paper       # rebuild and inspect the anonymous LIPIcs paper
make package     # produce the anonymous LaTeX source archive
make arxiv       # build the named arXiv PDF and a tested arXiv source archive
make check       # integrity, recorded evidence and scoped regression checks
```

`make arxiv` derives the arXiv version from the same entry point by a fixed set of front-matter substitutions (author instead of anonymous, no line numbers, no separate title page); the text is identical. It writes `build/PESS_arXiv.pdf` and `dist/PESS_arXiv_sources.zip`, which compiles with `pdflatex` alone, as arXiv does. The generated entry point stays in `build/` and never enters the anonymous package.

PDF work requires `latexmk`, a TeX distribution and Poppler. The source archive contains the active anonymous sources and genuine LIPIcs build dependencies. The supplied source README reports local stand-ins used for the original PDF; the repository rebuild uses its recorded official bibliography style and installed TeX packages. [Reproduction instructions](docs/REPRODUCIBILITY.md) distinguish source correspondence, layout validation and mathematical evidence.

The [supplement guide](supplement/README.md) describes safe bounded reproduction, the optional full experiments, and the separate Lean 4.24 check. Original supplied programs and outputs remain unchanged under [supplement/supplied](supplement/supplied/). Fresh validation is recorded separately in [supplement_validation.json](checks/supplement_validation.json).

## Evidence and provenance

The current supplement formalizes the rank strip, carry identities/injectivity and specified kernel-lifting arguments. It does **not** formalize stability, the core lemma or the quantum algorithm. Numerical experiments check finite identities and inequalities; the random-instance experiments are explicitly exploratory and establish no `2^(n/5)` theorem. [Verification scope](docs/VERIFICATION.md) gives the exact boundaries.

The two earlier Lean packages remain unchanged, version-specific historical evidence: the [Lean 4.35 artifact](formalization/README.md) and the [Lean 4.19 components](lean/CURRENT_STATUS.md). Their older manuscript bindings do not certify this version. The 22,020-case diagnostic from October and earlier regression suites likewise retain their original scope.

The private repository identifies the author. Anonymous paper/source and supplement packages are separate review artifacts. A private push does not submit or publicly release the paper. Consult [GitHub Actions](https://github.com/eybmits/pess-quantum/actions) for the actual commit, [venue preparation](docs/ICALP_2027.md) for policy status, the [15 November review](audits/review_2026-11-15.md) for the latest corrections and remaining minor points, and [revision notes](REVISION_NOTES.md) for preserved history. No public reuse license has been selected for the research; vendored assets retain their own licenses.
