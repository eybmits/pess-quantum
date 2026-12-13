# Sparse lists for equal subset sums

[Research index](../../README.md) · [Read the note](targets.pdf) · [TeX source](targets.tex)

Research draft dated 13 December 2026. The PDF preserves the original proposals. A [separate Lean proof](../../classical/README.md) now establishes the deterministic 0.1998 result for uniform ordered legal inputs. The independent-weight extension and quantum constructions remain proposals.

## Where to start

Start on [page 12 of the note](targets.pdf#page=12). Section 7C proposes a classical algorithm with time and ordinary space O*(2^(0.1998 n)). Sections 7G and 7H derive a deterministic algorithm with success 1-o(1) over each stated random input law. The first law is uniform over ordered positive lists of sum at most 2^n-2. The second uses independent uniform integers in [1,M] with M within polynomial factors of 2^n, also allowing a uniform unordered set. Only the first law requires the PESS promise throughout. The earlier eight-row algorithms are included to explain the development and common probability arguments.

The proof relies on the rank reduction and averaging in Sections 4 and 6, the legal-input estimate in 6A and the independent-input estimate in 7–7A. Section 7E is the main new counting argument. Its rank calculation includes the additional conditional bound when the entire signed word is known. The finite entropy estimates have small slack and require asymptotic lengths. No practical speed estimate is implied.

Section 8 rules out one direct amplification strategy at its specified costs. Sections 9–11C give worst-case proposals for quantum algorithms that can read classical tables in superposition. Section 11C is the simplest change to the original algorithm. The sub-quarter worst-case target with ordinary memory and polynomial qubits remains open here.

## Reproduce the checks

Python 3.9 or later, standard library only. Keep assertions enabled. The packaged outputs were made with Python 3.14.3. Checks compare exact fractions, and decimal output is only for readability. The finite trials use fixed examples and small parameters. Some labels are planted. They test combinatorial identities and implementations of subroutines, without estimating asymptotic success.

    python3 -B sixteen_check.py
    python3 -B sixteen_trials.py
    python3 -B seed_check.py
    python3 -B average_check.py
    python3 -B list_check.py --full
    python3 -B signed_check.py
    python3 -B signed_trials.py
    python3 -B amplification_check.py
    python3 -B quantum_check.py
    python3 -B two_blocks.py

The 16-row files cover rational entropy bounds, 539 exceptional tuples, generation costs, a specific obstruction to direct amplification, finite list comparisons, label decoding and gap counts. The 8-row files cover three binary and two signed laws. The two quantum files check the numerical inequalities, small half-injectivity predicates and pivot/correction counts. There is no full quantum simulator.

The Lean files import only Std. The packaged version uses Lean 4.35.0.

    lean SixteenBudget.lean
    lean RankBudget.lean
    lean QuantumBudget.lean

Each program has a companion .txt output. SixteenBudget and RankBudget check finite arithmetic by kernel reduction. QuantumBudget checks the affine resource implications and three single-radius points. Check the printed dependencies in the corresponding .txt files. These three files cover only the arithmetic claims. See the [complete classical proof](../../classical/lean/EndToEnd.lean) for the ordered legal distribution.

The PDF can be rebuilt with a LaTeX installation containing the packages named in targets.tex.

    latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=compile targets.tex

## Baselines

- [Bhati et al., Theorem 1.3](https://arxiv.org/pdf/2610.31056#page=4) for the deterministic average-case comparison.
- [Baumann and Linnhoff-Popien, Sampling the Excess](../../../build/PESS_arXiv.pdf) for the two memory models, table lemma, modular sampler, distance reductions and quantum search tools.

These comparisons do not establish priority. The input distribution and the memory model are essential to each comparison.
