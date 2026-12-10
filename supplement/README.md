# Development files

This material accompanies “Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum”. The PDF attachments record the Lean sources and verification reports bundled with each paper build. The repository records subsequent proof work in the [Lean checkpoint](lean_without_qracm/CHECKPOINT.md).

| Folder | Contents |
|---|---|
| `worst_case/` | `finite_checks.py` checks the finite and numerical claims of the paper: exponents, constants, the inequalities used in the proofs and the examples. |
| `lean_without_qracm/` | Ordinary-memory certificates, the finite abelian sampler, and QRACM correctness proofs. [Lean README](lean_without_qracm/README.md) |
| `lean_lemmas_3_4_3_5/` | A Lean 4 file for the lifting arguments of Lemmas 4.1 and 4.2. It was written for an earlier version of the paper, in which these were Lemmas 3.4 and 3.5; the folder keeps that name. |

## Finite checks

They need Python 3 with the packages in `requirements.txt` and take about one minute. The last line of the output is `PASS`.

```sh
pip install -r requirements.txt
python3 worst_case/finite_checks.py
```

## What the Lean developments check

| Statement of the paper | Lean |
|---|---|
| Theorem 1.1 | Lean checks valid original indices, success at least `2/3`, running time at exponent `9/25 = 0.36`, polynomial active qubits and zero coherent reads. The peak bound covers the modelled ordinary-memory buffers. Accounting for all allocation lifetimes remains open. [MODULAR_9_25.md](lean_without_qracm/MODULAR_9_25.md) |
| Theorem 1.2 | The same guarantees hold on original integer inputs with running-time exponent `281/1000 = 0.281`. The peak-memory proof also covers only the modelled buffers. [Integer execution](lean_without_qracm/INTEGER_281.md) |
| Lemma 2.1 | Cancellation, the coefficient bound and Parseval are proved for additive list sums in any finite abelian group. [Lean proof](lean_without_qracm/Analysis/FiniteAbelianExcess.lean) |
| Theorem 2.2 and Corollary 2.3 | On explicit products of cyclic groups, the measured sampler returns a multiply represented value with probability at least `1/10` at the correct scale. Every random branch uses at most `√Γ` times a polynomial in the input length in gates and polynomially many qubits, for every allowed guess. [Finite abelian theorem](lean_without_qracm/Analysis/FiniteAbelianComplexity.lean) The counted collision-finding corollary covers subset sums modulo `q` and PESS. For arbitrary additive lists, the coordinate evaluator and native equality test are verified. The general two-witness algorithm remains open. |
| Lemmas 4.1 and 4.2 | The proof of Theorem 1.2 in `lean_without_qracm` proves its own versions of both reductions. [PessStructure.lean](lean_lemmas_3_4_3_5/PessStructure.lean) checks the rank strip, the carry weights with their lift and the arithmetic of the kernel lemma (Lemma 4.1), with its own choice of the carry index `j`, in Lean 4.24.0 without libraries: `lean PessStructure.lean`. |
| Theorem 1.3 and Lemmas 5.1 to 5.3 | Lean verifies success probability at least `2/3` on every eligible modular or integer input and validates the returned original indices. The far integer branch for `n ≥ 5120` meets the time, qubit and QRACM-cell bounds in the stated model. The all-input resource proofs require the concrete modular sampler to satisfy its output-law and resource assumptions on every reached scale. [QRACM checkpoint](lean_without_qracm/CHECKPOINT.md) |
| Corollary A.4 | Open. |

Classical costs count word operations in the reference implementations. Comments in the Lean sources that name sections or appendices refer to earlier versions of the manuscript.

## Use of AI tools

Claude Opus 5.5 (Anthropic) assisted with manuscript preparation, checks of derivations and references, and simulation and plotting code. Markus Baumann reviewed the outputs and takes responsibility for the final content.
