# Follow-up research on equal subset sums

These notes and proofs are separate from the [arXiv and ICALP submission](https://github.com/eybmits/pess-quantum/tree/c69018e5231c40ea01b13123ea73519781cae205). The submission builds do not include this directory. The paper's worst-case integer bounds remain $O^\ast(2^{0.281n})$ with ordinary memory and $O^\ast(2^{0.22n})$ with QRACM.

## Deterministic classical search on random legal inputs

[Result and proof guide](classical/README.md) · [Lean theorem](classical/lean/EndToEnd.lean) · [Verification report](classical/verification.json)

Draw an **ordered** list uniformly from all positive integer lists of length $n$ and sum at most $2^n-2$. A deterministic algorithm finds two distinct disjoint subsets of equal sum with probability tending to one. Its work and storage are $O^\ast(2^{0.1998n})$ on **every** legal input in the counted model. It can report failure, and every pair it returns is correct.

The distinction matters when comparing exponents. The paper's quantum algorithms guarantee success probability at least $2/3$ for **each** legal input. Here the probability comes entirely from sampling the input. The [Lean development](classical/lean/) establishes this result for the ordered legal distribution. The independent-weight variant in the notes remains a proposal.

## Research proposals

The exponents below are from the exploratory notes. A time exponent $t$ means $O^\ast(2^{tn})$ time, with polynomial factors suppressed. Each link provides a dated PDF, its TeX source, checking programs and reference outputs.

| Setting | Proposed bound | Where to read |
| --- | --- | --- |
| Quantum, ordinary classical memory, worst case | $0.276117$ time and at most the same space exponent. The modular variant uses $O^\ast(q^{0.355767})$ time. | [Ordinary-memory search](notes/ordinary-memory/README.md) · [PDF](notes/ordinary-memory/ordinary.pdf) |
| Quantum, QRACM, worst case | $0.2149$ time and QRACM cells. The same note gives an earlier $0.278070$ ordinary-memory construction. | [Two search methods](notes/two-methods/README.md) · [PDF](notes/two-methods/research.pdf) |
| Quantum, QRACM, worst case with smaller tables | Time and space exponents $(0.21991, 0.213)$, $(0.2498445, 0.18)$ and $(0.249987, 0.1794)$. | [Sparse lists, ``9–11C](notes/sparse-lists/README.md) · [PDF](notes/sparse-lists/targets.pdf) |
| Classical, independent uniform weights | $0.1998$ under the size and distribution assumptions of the note. | [Sixteen rows, ``7C–7H](notes/sparse-lists/targets.pdf) |
| Classical, earlier average-case and promised-input methods | $0.2267$ for the two specified input laws. The $0.2495$ bound requires a small-support solution or additional structure. | [Eight-row search](notes/eight-rows/README.md) · [PDF](notes/eight-rows/quarter.pdf) |

**Open in this work.** We have no unrestricted worst-case bound below $0.25$ using polynomially many qubits and ordinary classical memory. The limitations in the notes apply to particular constructions or cost formulas.

## How to check the evidence

- The [classical proof guide](classical/README.md#reproduce-the-proof) gives a single command for the end-to-end Lean check. The report covers the deterministic ordered-input theorem only.
- Each note has its own reproduction instructions. The 24 Python programs and four standalone Lean files check finite examples, numerical inequalities and parts of the arguments. These checks leave the proposed algorithms open to mathematical review.
- Section and theorem numbers in the notes follow their respective drafts. The [submission statement map](../supplement/lean_without_qracm/CHECKPOINT.md) is the reference for the paper.

Run all 28 checks from the repository root with Python 3.9 or later and Lean 4.35.0. The note checks use Lean's standard library and need no mathlib checkout.

```sh
python3 research/notes/check.py
```

Pass `--note sparse-lists` to select one note or `--compare` to compare each program's output with the archived text. The archived runs used Python 3.14.3. Printed decimals and axiom order can differ between runtimes.
