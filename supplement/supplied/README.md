# Supplementary material

Anonymous supplement to the submission *Sampling the Excess: Faster Quantum Algorithms for
Pigeonhole Equal Subset Sum*.

Nothing here is needed to check the proofs in the paper. The archive contains a formalisation
of part of the section "The structure of pigeonhole instances", and test programs for the
numerical statements of the paper. Statements are referred to by the names they have in the
paper.

## Layout

| Path | Content |
| --- | --- |
| `lean/PessStructure.lean` | Lean 4 formalisation (core library only) |
| `code/` | Test programs (Python 3 with numpy; C) |
| `results/` | Output of every program, as quoted in the appendix "Test programs and formalisation" |
| `run_all.sh` | Compiles the C programs and regenerates `results/` |

## Formalisation

    lean lean/PessStructure.lean

with Lean 4.24.0 and no further library. It prints the axiom audit (only `propext`,
`Classical.choice` and `Quot.sound` occur) and exits with status 0. The header of the file
lists what is proved and what is not. In short: the lemma "Rank strip", all parts of the lemma
"Carry weights and lift", and the lifting arguments of the lemma "Kernel" are proved; the
stability theorem, the cores lemma and all quantum statements are not formalised.

## Tests

    ./run_all.sh

needs `gcc`, Python 3 and `numpy`, and takes about half an hour on two cores; almost all of
this is the exhaustive search with at most seven numbers. All Python programs use fixed
seeds. `stability_search` runs for a fixed time, so its evaluation count depends on the machine.

| Program | Checks |
| --- | --- |
| `code/structure_check.py` | Lemmas "One step" and "No dominant number", the stability theorem and its exact form on all sorted lists in a small range; then, on PESS instances: the rank strip, the carry weights and the lift, all three cases of the kernel with the lifting of collisions, the cores with the block identity, the corollary "Small total", and the facts behind the excess sampler |
| `code/stability_exhaustive.c` | The same statements about stability on all sorted lists in five ranges (about 251 million lists); reports the extremal ratios quoted in the appendix on sharpness |
| `code/stability_search.c` | The explicit family with A/D tending to 3/2, and a randomised local search for larger ratios |
| `code/sampler_check.py` | The sampler over finite abelian groups (product formula, norm facts, flag probability), the packing of vector sums, linear bins, the capped search lemma, the running example |
| `code/dense_bin_check.py` | Random dense instances: cost of collision search in a residue bin; the moment bounds in the proof of the dense route |
| `code/dense_moments_check.py` | Structured and random lists: the moment bounds and the bound on the probability of a good trial in the proof of the dense route, computed exactly |
| `code/avgcase_tree.py` | Exploratory simulation for random instances; the paper claims nothing about it |

## Limits

The instances are small (at most 14 numbers in the structural checks, at most 22 in the
experiments on dense instances), so the tests exercise the statements and their constants and
say nothing about asymptotic behaviour. No quantum circuit is simulated: the tests check the
classical identities and inequalities on which the analysis of the quantum procedures rests.
