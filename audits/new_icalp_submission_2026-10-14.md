# Adoption of the new supplied ICALP manuscript — 14 October 2026

## Selected source and scope

The author requested adoption and a Git push of `pess-icalp-submission (1).pdf`. Its unchanged repository copy is [reference/PESS_ICALP_submission.pdf](../reference/PESS_ICALP_submission.pdf), SHA-256:

`e852d9c9dd4bea071ca6f26b66c182e825398a55c59f1d1faacb08c7ab63d618`.

The supplied PDF has 19 pages: title/abstract on page 1, main argument on pages 2–14, references on pages 14–15 and appendices on pages 15–19, with shared boundary pages. It has six main sections, two appendices, three illustrations, two tables, seven numbered theorem/corollary/lemma statements and 13 references. It is the new content baseline, superseding the earlier twelve-page selection and its exclusive `3/11` framing. The preceding `8cf4934` state is retained in [history](../history/2026-10-14-before-new-submission/), and the earlier [supplied STOC PDF](../reference/PESS_STOC_accessible.pdf) remains unchanged.

The editable reconstruction preserves the selected prose, mathematics, figures and tables in the official unmodified LIPIcs class. The three illustrations are retained as vector figures. The active PDF is built from the reconstructed source, not substituted by an unrelated historical PDF. The final reconstruction has 19 pages. Pagination and validation outcomes are recorded in [current validation](../checks/submission_revision.json); this does not establish compliance with the final Track A call.

## Scientific changes present in the selected version

- Theorem 1 uses threshold `floor(11n/19)` and proves `O*(2^(5n/19))` time and space.
- Corollary 2 balances the short-list and excess branches to give `α=3 log₂(3)/(7 log₂(6))≈0.262777368`.
- Lemma 4 uses the nonzero ternary reduction to worst-case integer 7-SUM, applied after structural reduction. The classical small-excess solver is no longer part of the algorithm.
- Lemma 6 directly runs the element-distinctness walk on a Johnson graph. Its stationary sampling already occurs without replacement; the earlier auxiliary sampling, coloring and claw interface are absent.
- The uniform excess result is Theorem 5, supported by the joint small/useful-bin Lemma 7 and a fixed dyadic budget.
- Appendix A gives the structural reduction and worked example. Appendix B supplies bounded coherent implementation, prime sampling and the large-bit-length 7-SUM interface.

Two narrow corrections were made while reconstructing the supplied source:

1. Equation (14) binds the candidate `2^j` explicitly: `N²≤d·2^(4j)` and `N⁴≤d³·2^(7j)`. This removes the supplied self-reference to the quantity `P` being defined and changes no budget.
2. Appendix A.3 explicitly includes the diagonal `X=Y` case by the low-only list. This states the coverage needed when two representations differ only on the low coordinates; it does not change the construction or exponent.

## Review and verification boundary

The primary Chukhin et al. preprint was checked for Theorem 1.2's worst-case integer 7-SUM interface, including the colored-list use. The new direct-walk arithmetic was examined for finite parameters `17≤B≤400`, with no counterexample found. These checks support specific interfaces and calculations; they are not a proof of the full quantum implementation or a correctness certificate.

The versioned [finite suite](../checks/check_direct_walk.py) records a reproducible, exact check on 79,873 feasible walk parameters with `17≤B≤200`, 786 seven-list witness fixtures against independent subset enumeration, and the rational exponent interfaces. See [its results](../checks/direct_walk_results.json). The separate source-archive rebuild reproduces the final paper's page text and pagination. All 19 final rendered pages were inspected; the native underfull vertical-box notice reflects page spacing and no clipping or overlap was found.

The existing 340 Lean component statements, their 35 proof-input hashes and their recorded kernel evidence are unchanged. No fresh kernel run or end-to-end formal verification is claimed. Historical coloring/claw evidence no longer describes the active search construction. Related finite collision statements and symbolic exponent identities are components only.

The historical `5/18` comparison is absent. A stronger internally derived fixed-prime VTAA construction recovers the same excess envelope, so that comparison cannot establish necessity of the joint-bin lemma or an exponent advantage over every VTAA construction. The selected text's direct comparison to the cited algorithm and fixed-duration proof does not resolve this broader optimality question. No prior publication is being invented for the internal alternative.

Full-text overlap with the announced FOCS and submitted Weak Pigeonhole manuscripts remains unresolved. Source matching, finite checks, compilation, repository integrity and CI do not constitute independent human expert sign-off.

## Format and handoff

The supplied expanded presentation takes precedence over the earlier editorial twelve-page/no-graphics selection. The final Track A call and page-count rules remain a separate submission gate. The private repository and author worksheet are excluded from the anonymous source archive. A push is neither public posting nor conference submission. Dated audits and earlier validation records are preserved with their original scope; fresh build/package results must identify the actual new artifacts.
