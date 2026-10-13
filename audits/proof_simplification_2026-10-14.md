# Selective proof simplification — 14 October 2026

This revision evaluates the supplied simplification proposal against the reviewer-revision baseline `4a5e93a753abd00e08ed1e4fbf3aca00757994d8`. It keeps the uniform excess theorem, sole PESS headline `3/11`, exact JWZ contracts, full reduction proof and derived `5/18` VTAA comparison. This is an AI-assisted source review, not independent human approval or end-to-end Lean certification.

## Changes adopted

- Separate the many-useful-bins argument, combinatorial sampling estimate and bounded quantum interfaces. The main text retains precise bin-access, claw-search and fixed-table amplification contracts. Appendix A collects prime generation, unranking, coherent control and finite precision; Appendix D states and proves the degree-aware sampling lemma.
- Explain why separate counts of small and useful bins do not guarantee their intersection. Name `C_p` the weighted load and `M_p` the concentration, and interpret `L<P` and `L>=P` directly after the joint lemma.
- Use binary-linear coloring. Each distinct edge is separated with probability one half; individual colors need not be unbiased, and the zero index is harmless. Sampling still uses a cubic over the existing prime field and tagged invalid records.
- Display the fourth/seventh-root budget before the exact least-dyadic definition. Preserve `d=ceil(Delta/(2m))`, the two budget inequalities, admissibility, and execution limits on false promises. Explain that dyadic multiplicities connect linear excess to quadratic collision counts.
- Rewrite the structural enumeration using signed binary digits. The exact identity retains the residual `2^k`, which makes the threshold contradiction strict. Explain excess transfer through an attained anchor for each sum and its incident pairs. Construction and witness lifting remain valid on incorrect guesses.

## Parts deliberately not adopted

The binary-field sample space is valid, but a complete account needs an irreducible-polynomial construction, its correctness and its failure budget. The existing prime sampler already provides the required bounded construction, and padding/wrong-color dummy records are needed in either version. Retaining the prime avoids additional machinery and preserves the simpler complete proof.

A general graph statement cannot ignore degrees: a star defeats a constant-success claim based only on its selected edge count. The retained statement includes `2tD/q` in the second moment. This caveat concerns arbitrary selected graphs; a complete equality graph is a union of cliques, so the star does not refute every possible stronger theorem for equality lists. No unnecessary general algorithmic theorem is claimed.

The dense case is retained. Forcing `K=1` gives a table term `N^(2/5)`, which becomes `2^(2k/5)` after reduction and fits the `3/11` target only for `k<=15n/22`. This is a limitation of that proposed schedule, not an impossibility result for all algorithms. Replacing the reduction with a citation would also undo the reviewer's requested checkability, so its proof remains complete.

## Review and verification scope

Separate agents reviewed the sampling and reduction changes; the primary agent reviewed both and the integrated interfaces. The one anchor clarification found in cross-review was applied explicitly. See the [sampling audit](sampling_simplification.md) and [reduction audit](reduction_simplification.md). No new blocking mathematical defect was found within those reviewed changes.

The reproducible [finite checks](../checks/check_simplification.py) exercise exact small sampling moments, star negative controls, linear coloring including zero, signed-digit thresholds, anchor accounting and dyadic budgets. Their [record](../checks/simplification_results.json) is finite evidence, not a general proof or a quantum implementation. The existing finite suites and recorded Lean-source checks are also retained. Both headline theorem statements and all 35 Lean proof inputs remain byte-identical to the baseline; the rewritten proof text is not claimed byte-identical.

The main presentation stays at twelve pages including the title/abstract page and references, with ten main-text pages. Four technical appendices take six further pages, for eighteen total. The added page makes the combinatorial lemma and its implementation boundary explicit; fonts, margins and official LIPIcs assets are unchanged. Final Track A rules still require checking before submission. Actual build, visual, source-package and reproduction results are recorded in [current validation](../checks/submission_revision.json); dated earlier PASS records apply only to their original versions.

No fresh literature search, Lean kernel run, human sign-off, conference submission, public posting or external message is claimed by this revision.
