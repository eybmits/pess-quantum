# Submission supplement

[Paper](../build/PESS_arXiv.pdf) · [Lean archive](../build/pess-lean.zip) · [Statement map and replay instructions](lean_without_qracm/CHECKPOINT.md) · [Verification report](lean_without_qracm/MAIN_RESULTS_VERIFICATION.json)

The December 12 checkpoint covers all seven main results in the computational model of Appendix E. The directory [lean_without_qracm](lean_without_qracm/) retains its original name and now includes both memory models.

## Where to read the proofs

Start with the [joint statements](lean_without_qracm/Analysis/Submission.lean) and the [axiom audit](lean_without_qracm/AuditSubmission.lean). Each collision theorem concerns the original input. It guarantees success probability at least $2/3$, rules out invalid outputs and bounds resources on every run.

| Paper | Proof guide |
| --- | --- |
| Theorems 1.1 and 1.2 | [Ordinary-memory executions](lean_without_qracm/Analysis/ConcreteAllocatorSubmission.lean) include preprocessing storage, persistent updates and failed decode visits. See the [allocator accounting](lean_without_qracm/AllocatorMemory.md). |
| Theorem 1.3(a) and (b) | The [QRACM sampler](lean_without_qracm/Analysis/QRACMPhysicalProgramExecution.lean) starts from a blank register. Its measured law and costs feed directly into the [two solvers](lean_without_qracm/Analysis/QRACMPhysicalCertified.lean). |
| Lemma 2.1 | [Fourier cancellation](lean_without_qracm/Analysis/FiniteAbelianExcess.lean) gives the coefficient bound and the probability mass on multiply attained sums. |
| Theorem 2.2 | The [excess sampler](lean_without_qracm/Analysis/FiniteAbelianComplexity.lean) has the claimed resource bound for every allowed guess. At the correct scale it returns a multiply attained value with probability at least $1/10$. |
| Corollary 2.3 | [Collision search](lean_without_qracm/FINITE_ABELIAN_COLLISION.md) recovers two distinct original tuples on explicit lists in products of cyclic groups. |

Appendix E lists the separate checks for auxiliary statements. The proof of Theorem 1.2 uses its own versions of Lemmas 4.1 and 4.2. The earlier [standalone lifting arguments](lean_lemmas_3_4_3_5/PessStructure.lean) use Lean 4.24.0 and retain the original numbering in their directory name.

## Reproduction

The [repository guide](../README.md#reproduce-the-main-check) explains the pinned Lean and mathlib setup. The [Lean guide](lean_without_qracm/README.md) includes historical targets. Use `--main-results --replay-closure` for this submission.

The [finite checks](worst_case/finite_checks.py) test constants, exponents, inequalities and small instances separately. Run them from the repository root with `make check` after installing [the Python requirements](../requirements.txt).

## Use of AI tools

Claude Opus 5.5 (Anthropic) assisted with manuscript preparation, checks of derivations and references, and simulation and plotting code. Markus Baumann reviewed the outputs and takes responsibility for the final content.
