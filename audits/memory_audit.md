# Focused audit of the collision-walk implementation

> Historical audit of baseline commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. Retained as provenance; it does not audit the revised three-elevenths proof. See [the revision audit](three_elevenths_revision.md) for the current scope.

Date: 9 September 2026. Scope: original manuscript Lemmas 4--5 and
Appendix A. This is a conventional technical audit, not a Lean proof or
independent human peer review. It does not audit modular hashing,
structural PESS reduction, or the 7-SUM composition.

## Finding

The implementation argument is internally supportable in the stated
writable quantum random-access model. No exponent-changing obstruction
was found in the audited portion. Two explicit interface repairs improve
the proof and should be incorporated before final packaging.

1. **Outgoing diffusion must reflect on all preparation registers.**
   The initial zero-state projector must include the edge label and every
   sampler work register. The rank/select sampler is proved clean on its
   designated input. Treating it as clean on every ambient input is
   unnecessary and potentially wrong. The replacement in
   `memory_reflection_patch.tex` gives a rank-one-reflection proof that
   avoids that stronger assumption. With this convention, valid-edge
   states and clean workspace are preserved at reflection boundaries.
2. **Use the formal BLPS theorem and satisfy its padding conditions.**
   Cite published Theorem 9, rather than only its informal Theorem 1
   summary; round the sparsity and pad virtual memory to meet its strict
   inequalities. State an additional failure-probability guarantee for
   the output relation. `memory_compression_patch.tex` gives exact text.
   In the main lemma replace “additional output-probability error” by
   “additional failure probability”.

## What was checked directly

- The overlapping-pair second moment has the correct ordered-pair
  coefficient `D = K h(h-1)(h-2)`. The bounds on `p3`, `p4`, the mean,
  and `h r/B` establish marked mass at least `1/(56r)` with the stated
  rounding and enumeration branch. The hypotheses `K >= 1`, `h >= 2`,
  `K h <= B` imply `R >= 1`.
- Canonical leaf counts recover the subset. A counter width
  `ceil(log2(r+2))` represents all values through `r+1`. Value-frequency
  words, prefix counts, and the collision counter depend only on the set.
- The clean setup identity follows from the bijection between a k-set
  with an excluded index and a (k+1)-set with an included index. The
  inverse sampler receives precisely its prepared state, so its cleanup
  argument does not require ambient-input cleanliness.
- Uniform interval preparation has only one partially filled prefix per
  bit depth; its controlled rotation angles and controls admit
  polynomial descriptions. The use of ideal rotations followed by
  synthesis after compression is compatible with the cited gate model.
- Insertion/deletion can erase queried old values using the updated cell
  and the known increment/decrement. This avoids retaining a stale read
  of a mutated frequency cell. Invalid arcs must remain guarded.
- The directed-edge encoding is an isometry, and the guarded reversal is
  an involution. With the complete-workspace reflection above, its
  conjugation supplies the second diffusion.
- All-intermediate sparsity requires the table, retained phase registers,
  scan transcript, and temporary word transfers. Each class has the
  claimed `O*(P+r)` support bound; the union of addresses over branches
  is not used as a sparsity bound. Sampler intermediate steps only read
  the record and use polynomial workspace.
- Extraction uses two linear scans with the existing frequencies, not
  an uncharged dictionary construction or a quadratic pair scan. Exact
  final validation must check decoded subsets and their original sums;
  the full manuscript's ExcessESS pseudocode already says this.
- The finite-gate hybrid bound is appropriately applied only after the
  sparse exact circuit has been compressed. Failed parameter guesses
  affect the success claim, not the capped schedule.

## External interfaces checked against primary texts

BLPS, *Memory Compression with Quantum Random-Access Gates*, TQC 2022,
Theorem 9, Definition 2, Section 2 and Lemma 3: support sparsity is
required at every elementary step; writable random-access swaps and
all one-qubit gates are permitted; controlled operations have constant
multiplicative gate overhead. The formal theorem preserves an output
relation with increased failure probability and requires power-of-two
padding. Source:
https://drops.dagstuhl.de/storage/00lipics/lipics-vol232-tqc2022/LIPIcs.TQC.2022.10/LIPIcs.TQC.2022.10.pdf

MNRS, *Search via Quantum Walk*, arXiv quant-ph/0608026v4, Theorems
6--7 and the displayed Quantum Search procedure: the number of
amplification iterations has a predetermined bound; each approximate
reflection gets fresh phase-estimation ancillas. This supports the
manuscript's retained-ancilla accounting and logarithmic-overhead
schedule. Source: https://arxiv.org/pdf/quant-ph/0608026v4

## Remaining scope

This audit establishes no complete kernel-checked implementation,
physical QRAQM construction, formal compiler correctness, global
novelty result, or correctness of the unaudited reductions. The two
patches are clarification/repair of ordinary proofs and introduce no
additional exponential cost.
