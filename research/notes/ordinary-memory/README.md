# The ordinary-memory exponent for PESS

[Research index](../../README.md) · [Read the note](ordinary.pdf) · [TeX source](ordinary.tex)

Independent research note, 13 December 2026.

The proposed general exponent is 0.276117. The unrestricted target below 0.25
remains open in this work. Section 11C gives a second algorithm using polynomial
space and exponent 1/2 − C/(3n) when C weights have injective integer subset
sums and a polynomial-time inverse. Sections 11–11D give additional promises.
The floor in Section 12 applies only to the specified cost formulas.

The source manuscript and its formal development are separate. The algorithms
in this note require mathematical review. No end-to-end Lean claim is made for
these results. The only external mathematical inputs specific to this project
are the distance reductions, distance inequality and plain excess sampler in
[Sampling the Excess](../../../build/PESS_arXiv.pdf).

## Reproduce

Tested with Python 3.14.3 (standard library), Lean 4.35.0 (Std), pdfLaTeX
and latexmk. Use a shell in this directory with assertions enabled.

~~~sh
python3 -B bounds.py
python3 -B instances.py
python3 -B spectrum.py
python3 -B core.py
lean -j2 Budget.lean
latexmk -pdf -interaction=nonstopmode -halt-on-error ordinary.tex
~~~

Each check has a reference output with the same base name ending in .txt.
The last digits of printed floating-point values and the order of reported
foundational axioms may vary with the runtime. Neither affects the checks.

## Scope of the evidence

- bounds.py uses exact fractions for enclosure of entropy and rates, tests
  outward rounding, and brackets the roots used in Section 12.
- instances.py exercises list generation, planted joins, signed differences,
  pairwise independence and counting identities. The toy dimensions use
  simplified counts with the same local rules. Planted labels only check
  enumeration and inclusion of the designated masks.
- spectrum.py checks the Section 11B family by exact histograms, compressed
  interval sweeps and the rational consequences of the sine estimates.
- core.py compares both polynomial-time inverses with exhaustive enumeration,
  including rejection of nonimages, and counts all marked ordered pairs.
- Budget.lean checks ten arithmetic consequences of explicitly stated premises.
  It imports only Std and prints its foundational axiom dependencies. It does
  not import the paper project, prove entropy estimates, formalize the sampling
  distribution or establish the algorithm's complete correctness and cost.

No tests simulate the exponential quantum computation. Inspect Sections 5–7A
and 9–9A for the probabilistic arguments, and Section 11C for the shorter,
independent structural proof.
