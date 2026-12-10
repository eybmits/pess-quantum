# Development files

This material accompanies the paper "Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum". No proof in the paper uses it. Appendix E of the paper lists, statement by statement, what is checked here. The PDF embeds the Lean proof sources and verification records as `pess-lean.zip`; Appendix E describes them.

| Folder | Contents |
|---|---|
| `worst_case/` | `finite_checks.py` checks the finite and numerical claims of the paper: exponents, constants, the inequalities used in the proofs and the examples. |
| `lean_without_qracm/` | A Lean 4 development for the results without QRACM (Sections 3 and 4), see its [README](lean_without_qracm/README.md). |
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
| Theorem 1.1 | Proved end to end with the exponent `9/25 = 0.36`, slightly weaker than `1/(3 − 2p*) = 0.3597…`, for execution histories with counted word operations and quantum gates. [MODULAR_9_25.md](lean_without_qracm/MODULAR_9_25.md) |
| Theorem 1.2 | The full execution is certified at `9/32 = 0.28125`. A separate calculation verifies that the rational table, sampling and recovery exponents in the analytic proof all lie below `0.281`. [Full execution](lean_without_qracm/INTEGER_9_32.md) · [Rational parameters](lean_without_qracm/Analysis/RationalPessRates.lean) |
| Theorem 2.2 and Corollary 2.3 | One executed run of the excess sampler is checked, and so is the time `O*(q^(1/2))` without QRACM for sums modulo `q` and for PESS. The paper states both for every finite abelian group; Lean treats sums of subsets. |
| Lemmas 4.1 and 4.2 | The proof of Theorem 1.2 in `lean_without_qracm` proves its own versions of both reductions. [PessStructure.lean](lean_lemmas_3_4_3_5/PessStructure.lean) checks the rank strip, the carry weights with their lift and the arithmetic of the kernel lemma (Lemma 4.1), with its own choice of the carry index `j`, in Lean 4.24.0 without libraries: `lean PessStructure.lean`. |
| Corollary A.4, Theorem 1.3 and Lemmas 5.1 to 5.3 | Not formalised. Checked components and open steps are listed in [STATUS.md](lean_without_qracm/STATUS.md). |

The paper refers to the Lean development for the algorithms of Theorems 1.1 and 1.2, without their memory bounds. Classical costs are counts attached to reference implementations, not derived from a machine model. Comments in the Lean sources that name sections or appendices refer to earlier versions of the manuscript.

## Use of AI tools

Claude Opus 5.5 (Anthropic) assisted with manuscript preparation, checks of derivations and references, and simulation and plotting code. Markus Baumann reviewed the outputs and takes responsibility for the final content.
