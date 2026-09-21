# A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum

**[Read the complete paper](build/PESS_Complete_Paper.pdf)** · [Main article](build/PESS_Quantum_Paper.pdf) · [Supplement](build/PESS_Supplementary_Information.pdf)

Private research repository of Markus Baumann, LMU Munich: manuscript, reproducible checks and Lean proof companion. The complete paper has 22 pages and presents its argument through text, equations and tables, without graphics, in the [required STOC 2027 submission format](docs/STOC_2027.md).

## Main contribution and its PESS consequence

The new joint bin guarantee works even when the modulus scale **P is much larger than the number L of selected repeated sums**. This is the decisive regime at the low-multiplicity PESS crossover: **P ≈ N^(1/2)** while **L ≈ N^(1/6)**. The lemma guarantees enough bins that are both small and collision-rich, permitting residue search with one paid table. The introduction and its prior-work comparison distinguish this guarantee from established amplification, modular unranking and claw search.

The **uniform excess theorem is the main algorithmic contribution**. It reaches the supplied lower-bound regime **Δ ≈ N^(1/6)** needed by the structural reduction, and respects its budget even on false promises. Its principal consequence is worst-case PESS time and space **O*(2^(3n/11))** in QRAQM, using the existing reduction and small-excess routine. This is the paper's sole PESS headline bound. Compared with the named classical **O*(2^(n/3))** bound, it gives an **18.2% decrease in the exponent**. Holding the reduction and multiplicity primitive fixed, the internal single-bin comparison gives **2/7**, identifying the gain from the joint guarantee and fixed-table composition.

| Result | Time and space |
| --- | --- |
| Main contribution: uniform excess theorem, N = 2^m | O*(max{(N²/Δ)^(1/4), (N⁴/Δ³)^(1/7)}) |
| Principal consequence: worst-case PESS | O*(2^(3n/11)) |

QRAQM is the standard quantum random-access model used by the cited subset-sum and claw-search algorithms; [Allcock et al., §2.2](https://arxiv.org/pdf/2111.07059v2#page=9) specifies coherent memory access with polylogarithmic overhead. Gates, accesses, stored bits and qubits, loading and initialization are counted. The excess theorem includes coherent-access construction and respects its budget on false excess promises. [Claims, assumptions and dependencies](docs/CLAIMS.md) specify the scope.

## Installation and reproduction

Python 3.10+ suffices for the lightweight checks. Building PDFs additionally needs `latexmk`, a TeX distribution and Poppler. Document checks use:

```sh
python3 -m pip install -r requirements.txt
make check       # integrity, links, recorded proof evidence, finite sanity checks
make paper       # build all PDFs and run document/preflight checks
make arxiv       # minimal TeX archive in dist/; build PDFs first
```

Fresh Lean checks use pinned **Lean 4.19.0** and mathlib **c44e0c8**. Follow [the reproduction guide](docs/REPRODUCIBILITY.md) to obtain dependencies, then run `make lean`. Local dependency caches, TeX intermediates, image previews and ZIP archives stay out of Git.

## Documentation

| Start here | Contents |
| --- | --- |
| [Repository guide](docs/REPOSITORY.md) | Private remote, layout, maintenance and cleanup decisions |
| [Reproduction](docs/REPRODUCIBILITY.md) | Installation, commands and what each check establishes |
| [Verification scope](docs/VERIFICATION.md) | Current and historical Lean evidence and missing bridges |
| [Technical audits](audits/README.md) | Current source/claim reviews and dated provenance |
| [STOC preparation](docs/STOC_2027.md) | Format, deadlines and source-upload workflow |
| [Submission checklist](docs/SUBMISSION_CHECKLIST.md) | Remaining scientific and author actions |
| [Author metadata](docs/SUBMISSION_METADATA.md) | Supported fields and unresolved declarations |
| [Video outline](docs/VIDEO_OUTLINE.md) | 25-minute explanation of the contribution |
| [Revision history](REVISION_NOTES.md) | Mathematical and manuscript changes |

## Limits

The Lean companion checks **340 component statements: 104 new and 236 historical**. The replacement binning lemma and global-budget schedule are **not** covered by those proofs. The companion also does **not** verify the complete quantum algorithm or its end-to-end success/time/space theorem. The method permits exponential QRAQM storage. The numerical comparisons concern upper bounds, not classical lower bounds or measured hardware speedups.

Concurrent FOCS work announces a deterministic classical algorithm for a dense regime and an average-case algorithm; the inspected announcements state no quantum result. Our PESS theorem covers every input satisfying its promise. A full concurrent manuscript was not located in the dated public-source check, so the complete theorem and technique comparison remains open. Independent human expert review has not been recorded. No arXiv or conference submission is implied by this private repository. See [current proof status](lean/CURRENT_STATUS.md) and [literature scope](audits/concurrent_work_2026.md).

Lightweight GitHub checks run on pushes and pull requests; PDF and fresh Lean jobs are manual options. [Actions](https://github.com/eybmits/pess-quantum/actions) reports actual hosted status. No public reuse license has been selected. Citation metadata is in [CITATION.cff](CITATION.cff); review conventions are in [CONTRIBUTING.md](CONTRIBUTING.md).
