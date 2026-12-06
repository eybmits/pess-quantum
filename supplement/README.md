# Supplementary material

This material accompanies the paper "Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum". No proof in the paper uses it.

| Folder | Contents |
|---|---|
| `worst_case/` | `finite_checks.py` checks the finite and numerical claims of the paper: exponents, constants, the inequalities used in the proofs and the examples. |
| `lean_without_qracm/` | A Lean 4 development for the results without QRACM (Section 3), see its [README](lean_without_qracm/README.md). |
| `lean_lemmas_3_4_3_5/` | A Lean 4 file for the lifting arguments of Lemmas 3.4 and 3.5, written for an earlier version of the paper. |

## Finite checks

They need Python 3 with the packages in `requirements.txt` and take about two minutes. The last line of the output is `PASS`.

```sh
pip install -r requirements.txt
python3 worst_case/finite_checks.py
```

## What the Lean developments check

| Statement of the paper | Lean |
|---|---|
| Theorem 3.3 | Proved end to end with the exponent `9/25 = 0.36`, slightly weaker than `1/(3 − 2p*) = 0.3597…`, for execution histories with counted word operations and quantum gates. [MODULAR_9_25.md](lean_without_qracm/MODULAR_9_25.md) |
| Theorem 3.6 | The algorithm is proved end to end in the same model with the exponent `9/32 = 0.28125`, slightly weaker than `0.2809…`. [INTEGER_9_32.md](lean_without_qracm/INTEGER_9_32.md) |
| Theorem 2.2 and Corollary 2.3 | One executed run of the excess sampler is checked, and so is the time `O*(q^(1/2))` without QRACM for sums modulo `q` and for PESS. |
| Lemmas 3.4 and 3.5 | The proof of Theorem 3.6 in `lean_without_qracm` proves its own versions of both reductions. [PessStructure.lean](lean_lemmas_3_4_3_5/PessStructure.lean) checks the rank strip, the carry weights with their lift and the arithmetic of the kernel lemma (Lemma 3.4), with its own choice of the carry index `j`, in Lean 4.24.0 without libraries: `lean PessStructure.lean`. |
| Theorem 4.1, Theorems 5.1 and 5.2, Theorem 6.1 | Not formalised. Checked components and open steps are listed in [STATUS.md](lean_without_qracm/STATUS.md). |

The paper refers to the Lean development for the algorithms of Theorems 3.3 and 3.6, without their memory bounds. Classical costs are counts attached to reference implementations, not derived from a machine model.
