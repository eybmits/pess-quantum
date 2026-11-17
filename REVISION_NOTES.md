# Body revision — 17 November 2026

Act on two reader reports on the 23-page version: give the main text a short, checkable core. The excess sampler (Lemma 2.1) and the proof of the stability theorem (§4.1, Lemmas 4.1–4.2 and the induction) move into the main text verbatim, together with the remark that one Fourier transform serves both. The dense route (Proposition 3.1), kernel (Lemma 4.4), cores (Lemma 4.5) and black-box barrier (Proposition 1.5) are stated in the main text; their proofs stay in the appendices, which now refer back to the statements. Theorem 1.3 again states the trade-off `O*(S+√(2^n/S))`. The comparison with the classical branches (Table 2), "Why not faster?" and the instance-by-instance comparison in polynomial space return from the 40-page version. The proof of Theorem 1.2 now uses Lemma 2.1 instead of repeating it. An independent check of the black-box barrier led to minor fixes in Appendix G: a relabelled query costs two queries, the random restriction has explicit parameters, and the cited theorems of Ambainis are named. Proposition 1.5 now states its success probability. A source check of all cited works led to six citation fixes, among them the restored Jin–Wu row in Table 1 and the STOC 2026 pages of Randolph and Węgrzycki. The main text fills pages 2–11 (24 pages in all); the previous version is archived in `history/2026-11-17-before-body-revision/`. See `audits/body_revision_2026-11-17.md`.

# Short submission version — 17 November 2026

Rewrite the paper for a reader with ten pages: a six-page main text in five sections (introduction, three stages, extensions and limits) and nine appendices with all proofs, 23 pages instead of 40. The random-inputs theorem moves into a draft note (`notes/random-inputs/`); the group `|G|^(2/5)` bound, vector sums, separable keys, the small-total corollary and the long sharpness appendix are removed and archived with the previous version in `history/2026-11-17-before-short-version/`. Theorem 1.2 (polynomial space) is now proved directly in the main text from the sampler. Every kept statement and proof was compared token by token with the previous version. The supplement package drops the random-inputs programs and carries the test table in its README. See the [audit](audits/short_version_2026-11-17.md).

# Exposition revision — 17 November 2026

Act on a reader's report on presentation; the mathematics is unchanged. The body now follows the overview: quantum procedures (§4, proving Theorem 1.2) precede the structure theory (§5). §1.2 is a short map, the paragraph on where the exponent 1/4 comes from moved from §9 into §2.8, and the notation table, extended by `q, h, J, K, s, p̄`, opens §2. The integer algorithm's branches are called near-binary and far from binary, after the computable deviation `A` it tests; sparse/dense names only the surplus split inside the modular solver, and a new dependency diagram (Figure 3) shows both levels. `F` is always the surplus and "excess" only the vector `E`; witness recovery and memory cells have one name each; symbol clashes are removed (`𝒱_i`, block exponent `ℓ`, circuit `𝒬`, matrix `𝐇`, angle `θ`, `τ`, `r_0`, `p̄`, `𝒳_c`, pattern coordinates in Appendix D). Remark 5.3 shows that the sampler and the stability theorem read one Fourier transform on and off the grid, and the abstract (275 words) says so. The dense route is split into Lemma 4.6 (random bins, stated once with its three properties) and Proposition 4.7; Theorem 7.2(2) and Remark 7.5 instantiate the lemma instead of repeating the proof. Further: explicit unranking in Lemma 4.4, a second example `(1,2,3,8)` in Figure 1, the bin-cost derivation in §2.4, design choices in §2.9, caps and verification stated once in §3, `2^{n/2}/S` instead of `√N/S`, a list for the further consequences, and a shorter history paragraph. See the [audit](audits/exposition_revision_2026-11-17.md).

# Random-inputs theorem — 17 November 2026

Add **Theorem 1.3 (random inputs)** from a supplied German note at the author's request: for `n` numbers uniform on `{1,…,U}` with `U=Θ(2^n)` and no promise, a quantum algorithm with `O*(2^(n/5))` time and QRACM records finds two subsets with equal sum with probability `Ω(n^{-2})`. The proof was checked step by step and translated into the paper's notation as overview §2.9, Section 8 and Appendix D; stability and the black-box barrier become Theorem 1.4 and Proposition 1.5. Abstract, Table 1, introduction, discussion, open problems, notation, tests and AI-use appendices are updated; the comparison with quantum k-sum algorithms (exponent `1/5` for `k=8`) is stated. New independent programs `supplement/random_inputs/exact_audit.py` and `algorithm2_sim.py` reproduce the note's finite counts and simulate the algorithm; they run in `make check` and CI and are packaged with the anonymous supplement. The paper has 38 pages; editorial targets were raised (ICALP 2027 has no page or abstract limit). The note is preserved under `reference/2026-11-17/`; Appendix F names ChatGPT (OpenAI), which produced it, as confirmed by the author.

# Citation and claim corrections — 15 November 2026

Apply the four corrections of the [15 November review](audits/review_2026-11-15.md) at the author's request: describe Bhati et al.'s results with their actual input distribution, success probability, conditions and worst-case conjecture; replace the overview's black-box optimality remark by the upper-bound-only statement of Section 8; credit Jin and Wu with the first classical improvement and cite their Section 3.1; and state the modular bound's QRACM use in the abstract. Theorems, proofs and constants are unchanged. The paper grows to 31 pages because the references run onto page 26. Validation, source-fidelity and reproduction records, the anonymous source archive and the arXiv build are refreshed.

# Review, arXiv build and submission readiness — 15 November 2026

The manuscript text is unchanged. An AI-assisted review checked every proof and found no mathematical error; independent numerical checks agreed with every claim tested. Four open manuscript items (the description of Bhati et al., an optimality remark in the overview, Jin–Wu priority, and the abstract's modular memory) and minor clarity points are recorded in the [review](audits/review_2026-11-15.md), not applied, by the author's decision.

Add `build_arxiv.py` and `make arxiv`: a named, line-number-free LIPIcs version derived from the ICALP entry point by substitutions that must each match exactly once, with a source archive that compiles with `pdflatex` alone. `make check` and the hosted workflow verify that the derivation still applies. Record the now-posted ICALP 2027 call (no page limit, first ten pages read, anonymity with arXiv allowed, detailed AI disclosure, dates TBA) and correct the stale paper description in `CONTRIBUTING.md`.

# New supplied paper and scoped supplement — 10 November 2026

Adopt **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum** from the new PDF, editable source ZIP and separate anonymous supplement. Preserve supplied files exactly, archive the preceding `1e58173` reading copy/sources/validation, and rebuild with genuine LIPIcs dependencies instead of the supplied PDF's documented local stand-ins. The complete rebuilt paper has 30 pages, eight main sections and five appendices; the exact overlapping boundary-page convention is recorded in validation.

The main quarter-exponent tradeoff remains. The new stability proof gives `A≤(3π+1)D` and `A<21F`, simplifies the kernel, and adds group/vector extensions, black-box comparison and sharpness discussion. The previous arbitrary bounded-digit theorem and adaptive expected-time refinement remain historical. Minimal adoption fixes clarify the sampler's conditional correct-guess law, the group route's boundary budget, the Equal k-SUM range promise and a source theorem number; discussion of the optimized dense cost is bounded to the present analysis. The active-workspace interpretation and a dense-instance boundary are explicit.

The new Lean 4.24 core-only file was freshly checked and its printed axiom audits matched the supplied record. It formalizes only the stated rank/carry/kernel-lifting arguments. Supplied test outputs remain unchanged; fresh bounded numerical results are separate. Neither those runs nor the exploratory average-case simulations certify the full quantum algorithm. The two older Lean artifacts remain unchanged. See [supplement validation](checks/supplement_validation.json), [verification scope](docs/VERIFICATION.md) and [source fidelity](checks/selected_source_fidelity.json).

# Binary-first rewrite with complete appendices — 30 October 2026

Reorganize the paper around ordinary binary PESS while retaining the title **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum** and official anonymous LIPIcs format. Prove that sorting suffices for the aggregate stability bound, define one shared carry item/lift, and use it for both kernels and dense cores. Present intuition, the `(1,2,4,7)` running example, an overview figure, a notation table, model-aware comparison and explicit capped algorithms before the complete proof. Keep bounded-digit, precision, modular, small-span and polynomial-space details in three appendices. The complete version has 26 pages: title 1, main text 2–14, references 15, appendices 16–26.

Use QRACM for the fixed classical coherent-read tables and distinguish it from QRAQM; active workspace excludes the access device. Identify `F` with Jin–Wu's excess and explain the normalization difference. Remove the reconstructed `0.262777…` benchmark rather than retain an unproved comparison, and remove the paper's Lean paragraph because its artifact remains bound to an earlier manuscript. Both Lean packages and their evidence stay unchanged. Add the scoped 22,020-case binary structural diagnostic; it is not a general or quantum proof.

Preserve the user proposal and archive `ed42cb3072c3c4093bfc0b1b7f9e0dab277c5fe2` under [history](history/2026-10-30-before-binary-rewrite/README.md). Current build, source-package and verification records identify the rewritten artifact. Earlier entries below retain their historical source, page-count and claim scope.

# English full paper in LIPIcs — 27 October 2026

Adopt `PESS_ICALP_English_Full_Paper (1).pdf` as the active content source, preserving its original bytes under `reference/`. It contains fourteen physical Letter pages, despite the twelve-page description. Retain the title **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum** and official anonymous A4 LIPIcs class. Reconstruct seven sections, eleven statements and all proofs. Promote compact splitting, the core family and the small-span consequence to the selected explicit statements; retain the scoped Lean paragraph without changing the supplied formalization or its bound PDF. Archive the previous sources/PDF and validation. Record source-fidelity clarifications and actual pagination in the current audit and checks.

# Minimal Lean note — 26 October 2026

Add one short formal-verification paragraph explaining the supplied integer/binary specifications, success and the model's operation/storage counters, with the operational-refinement boundary explicit. The title, abstract, six scientific sections, mathematical statements/proofs, bibliography entries and AI methodology remain byte-identical. Allow the references to follow naturally on the final page; keep sixteen pages in unmodified LIPIcs typography.

Preserve all 1,166 supplied Lean files at [formalization/verified](formalization/verified/) and keep the old 340-component package unchanged. Verify the new file hashes, compiler records and axiom audit without claiming a fresh Lean kernel run. Preserve the exact pre-note manuscript identified by the certificate in [history](history/2026-10-26-before-lean-note/). See [source review](audits/lean_certificate_2026-10-26.md), [scope](docs/VERIFICATION.md) and [file guide](docs/LEAN_DATEIEN.md). No public release, tag, license or DOI was created.

# Expanded paper and restored title — 25 October 2026

Adopt the complete `PESS_STOC_Expanded.pdf` and restore **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. Reconstruct all six scientific sections, the full abstract, AI methodology and twelve references. Retain the existing anonymous official LIPIcs wrapper for ICALP preparation. The selected manuscript has no figures or appendices. The new principal result is the quarter exponent with fixed classical coherent-read tables, alongside arbitrary bounded digits, a modular tradeoff, mixed-radix stability and a separate polynomial-total-space algorithm. The former `0.262777…` result appears only as a reconstructed comparison.

The original PDF is preserved byte-for-byte. The preceding active state is commit `112af6a2958773e642f9257af669c2600738cd37`, with a reading PDF and scoped records in [history](history/2026-10-25-before-expanded/). Existing Lean inputs and evidence remain unchanged and do not verify the new algorithms. See the [adoption record](audits/expanded_selection_2026-10-25.md) and [current validation](checks/submission_revision.json).

All entries below retain their historical scope, titles and page counts.

# Stronger framing and explicit modularity — 14 October 2026

Center the title, abstract and introduction on the uniform collision-excess theorem and the improvement below the previously best known `1/3` exponent. Use the title **Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks**, keep QRAQM explicit, and distinguish the prior upper-bound benchmark from a lower bound or quantum–classical separation.

Retain Theorem 1 (`5/19`), Corollary 2 (`α≈0.262777368`) and Theorem 5. Add Theorem 8: the excess theorem and structural reduction alone give `2/7`, while an imported short solver of exponent `β` gives `min{β,2/7,max{1/4,3β/(7β+2)}}`. The direct-solver option prevents a false `1/4` floor. Textbook meet-in-the-middle gives a `0.315002994…` transfer calculation, but `2/7` already dominates it. Add Corollary 9 (`3/11`) using Jin–Wu's published small-excess routine on the original normalized input; this improvement is independent of the recent 7-SUM preprint.

Explain that the reduction's supplied excess guarantee at the optimized crossover is `N^(0.276691…)/poly(n)`, below the threshold of Jin–Wu's classical excess lemma. Do not equate this guarantee with actual excess or a hardness theorem. Refresh the primary-source comparison, credit AHJ's existing sparse-bin analysis and retain the full-text overlap boundary for the two announced Bhati papers.

Preserve commit `7205604` and its reports in [history](history/2026-10-14-before-framing/). Both supplied PDFs stay immutable; the current framing and added results intentionally go beyond the selected PDF, so its previous reconstruction-fidelity report is historical. The Lean component evidence is unchanged and does not certify these new algorithmic statements. Actual build, pagination, visual review and package checks are in [current validation](checks/submission_revision.json). See the [framing audit](audits/stronger_framing_2026-10-14.md).

The following entries retain their historical scope, including old titles and page counts.

# New supplied ICALP manuscript — 14 October 2026

Adopt the author's new `pess-icalp-submission (1).pdf` as the active content baseline and preserve its immutable copy in `reference/PESS_ICALP_submission.pdf`. Reconstruct six main sections, two technical appendices, three figures, two tables and 13 references in the official anonymous LIPIcs format. The preceding twelve-page state at `8cf4934` is preserved in [history](history/2026-10-14-before-new-submission/).

The selected manuscript replaces the classical small-excess branch with a 7-SUM solver on reduced short lists, giving rational exponent `5/19` and optimized `α≈0.262777368`. Its collision primitive directly uses the element-distinctness walk, removing auxiliary sampled lists, coloring and claw finding. Retain the full supplied exposition, including figures, and make only two narrow clarifications: bind the candidate `2^j` in the budget definition, and explicitly include the diagonal high-part case in Appendix A.3 through the low-only list. See the [adoption audit](audits/new_icalp_submission_2026-10-14.md).

Update active documentation and preserve all dated audits. Existing 340 Lean component statements and recorded kernel results remain unchanged; no end-to-end verification or independent human expert sign-off is implied. The old `5/18` comparison remains superseded for novelty assessment by the stronger fixed-prime VTAA alternative. Actual rebuilt pagination and validation belong to [current validation](checks/submission_revision.json); final Track A length requirements remain to be checked.

All entries below describe historical revisions, including their then-current page counts and editorial choices.

# Author-selected accessible content, ICALP format — 14 October 2026

Restore the abstract, seven main sections and disclosure from the original accessible reconstruction at commit `f9f038c`, matching the PDF selected again by the author. Adapt the presentation to the official anonymous LIPIcs format with numeric references; include no graphics or technical appendices. Use native unnumbered paragraph headings, put six short unnumbered displays inline for flow, and correct the bound-variable notation in the definition of `P` without changing its budget. The result has twelve pages: one title/abstract, ten main text and one references. The expanded/simplified draft remains recoverable at commit `43384a7`. Actual page counts and build checks are in [current validation](checks/submission_revision.json).

Update repository documentation to distinguish selected content from later scientific revisions and dated audits. Preserve the outstanding JWZ/claw exposition, literature and novelty-review findings. In particular, a stronger fixed-prime VTAA construction can reach the same uniform bound, so the older `5/18` comparison does not establish an exponent advantage for the joint-bin lemma. This is an internally derived alternative, not a located prior publication. No mathematical Lean inputs or checking evidence change. See the [selection audit](audits/selected_version_icalp_2026-10-14.md).

All entries below are historical accounts of their identified revisions. Their page counts, manuscript descriptions and review findings are not statements about the selected active paper. In particular, older positive assessments of the `5/18` novelty comparison are superseded by the finding above.

# Selective proof simplification — 14 October 2026

Separate the sampling second moment from the quantum claw interface, use binary-linear coloring, and explain the joint bin estimate, sparse/dense regimes and fourth/seventh-root budget. Move implementation details to Appendix A while keeping precise interfaces in the main text. Rewrite the structural enumeration with signed binary digits and account for excess with one attained anchor per sum. The exact dyadic schedule, dense case, full reduction proof, `3/11` theorem, and `5/18` comparison remain.

The proposed binary-field replacement was mathematically checked but not adopted: the existing capped prime sampler is simpler once field construction is counted. The new graph lemma retains the necessary degree term; it is not an unrestricted edge-count guarantee. Main presentation stays at twelve pages through references, followed by six appendix pages (eighteen total). The extra appendix page makes the separate combinatorial estimate explicit without compressing the official template. No mathematical Lean input or recorded kernel evidence changed. See the [selective audit](audits/proof_simplification_2026-10-14.md) and [current validation](checks/submission_revision.json).

# Source contracts and review response — 14 October 2026

Address the six reviewer concerns and the probability wording. Verify JWZ Definition 3, Eq. (1), Lemmas 4–5 and the original Jin–Wu proof; state the imported hypotheses, parameter ranges and notation in Section 6, with a short structural proof. Clarify the exponent balance and the `1/4` limit of the present estimates.

Correct the ambiguous single-claw and walk-history wording. Appendix A derives the bounded coherent wrapper for at least one claw; Appendix B supplies the full `5/18` VTAA calculation, and Appendix C retains the existing reduction proof. Lemma 4 consistently promises success at least `1/2`. Add introductory intuition, an exponent table, explicit QRAQM memory scope and a calibrated classical comparison. Keep the two headline theorem statements and `3/11` focus unchanged.

Cite the separate submitted Weak Pigeonhole work. Fresh inspection of the supplied author page finds non-clickable PDF placeholders, not full texts; complete overlap remains unresolved. The official LIPIcs draft has twelve pages through references plus five technical appendix pages; its abstract has 225 words under the documented convention. Final Track A requirements remain to be verified. See [review response](audits/reviewer_response_2026-10-14.md) and [current validation](checks/submission_revision.json). No new Lean proof, human sign-off, submission or public posting is claimed.

Earlier entries below describe their own identified versions.

# ICALP Track A target and LIPIcs format — 14 October 2026

Retarget the active paper and repository to ICALP 2027, Track A. Use the official, unmodified LIPIcs class, anonymous review metadata and numeric BibTeX references. Keep one active PDF, the `3/11` focus, full proofs, no graphics and a twelve-page editorial target. Actual page counts and validation results belong to [current validation](checks/submission_revision.json), not a presumed outcome of changing the template.

Track A's exact deadline and detailed call remain pending. The general anonymity announcement is public; Track B's ten-page presentation window and formatting advice are used only as provisional design guidance. See [ICALP preparation](docs/ICALP_2027.md). No Track A compliance certificate, conference submission or public posting is claimed.

Replace the active arXiv-named packaging command with `make package` and the generic source-package/reproduction reports. Preserve the preceding STOC version in Git history and its identified reports in [history/2026-10-13-stoc/](history/2026-10-13-stoc/); mark the old STOC guide and video plan inactive and correct their obsolete arXiv policy. Separate the anonymous source archive from private author and repository metadata. No new mathematical Lean verification is implied. See [the format audit](audits/icalp_revision.md).

The entries below describe earlier revisions. Their format, page and verification findings apply only to the versions they identify.

# Stronger VTAA comparison and explicit claw interface — 13 October 2026

Replace the dense-only `2/7` comparison in the current paper with the closer hybrid that combines prior variable-time amplification with the current multiplicity-sensitive collision routine. Its derived excess bound is `O*(max{(N²/Δ)^(1/4),N^(3/5)/sqrt(Δ)})`, yielding PESS exponent `5/18`. The difference to `3/11` is `1/198`. This is an internal derived comparison, not a published record or an optimality barrier; `3/11` remains the sole PESS headline result.

Make the imported claw-search interface explicit, including domain access, output-range hashing and exact verification, a resource cap on unsuccessful inputs, and coherent use of the bounded routine. The two main theorem statements are unchanged. Keep the 12-page target and no figures; final build, layout and source-package results are in [current validation](checks/submission_revision.json). Exact arithmetic checks now cover both excess envelopes and the `5/18` reduction balance. No mathematical Lean input changed and no new end-to-end formal or independent human verification is claimed. See [the VTAA and claw-interface audit](audits/vtaa_claw_revision.md).

The prior entries below describe their own revisions; their checks do not automatically establish the status of this revision.

# Decisive novelty comparison — 13 October 2026

Revised the introduction to state the concrete obstruction, the required sparse-excess regime and the distinction from the closest quantum method before the proof development. Credit Allcock et al.'s existing sparse-bin analysis and give its earlier quantum PESS bound `O*(2^(2n/5))`. Clarify the new joint guarantee for fixed primes and setup outside amplification. Section 7 includes a compact internal `2/7` comparison while retaining `3/11` as the sole PESS headline result.

Corrected the modular-PESS comparison: Chukhin et al.'s algorithm does apply to ordinary PESS with `q=W+1`, but its `O*(3^(2n/7))` runtime is weaker than the cited classical bound. The FOCS comparison remains limited to identified public announcements. The two main theorems, algorithm and proof claims are unchanged. The revision keeps the 12-page target without figures; final layout and preservation checks are recorded in [current validation](checks/submission_revision.json). See [the novelty audit](audits/novelty_clarification.md).

The supplied PDF remains unchanged. The reconstruction entry below describes the earlier, pre-revision text comparison rather than the revised paper's fidelity to that PDF.

# Accessible paper reconstructed — 13 October 2026

Adopted the author-supplied 12-page PDF and reconstructed its editable LaTeX. The original is preserved unchanged in `reference/`; the current build contains one complete paper. Archived the previous detailed source and PDFs under `history/2026-09-21/`.

Both headline bounds remain unchanged. The current proof uses integer `d=ceil(Delta/(2m))`, a high-multiplicity branch at each scale, and a single capped small-excess call in the PESS reduction. Updated build, document checks, finite schedule checks, source packaging, documentation and Lean label mappings. No mathematical Lean input changed; no end-to-end formal verification is claimed. See [the reconstruction audit](audits/accessible_revision.md) and [current validation](checks/submission_revision.json).

All entries below are historical and describe their own revision only.

# Selected title — 21 September 2026

Adopted **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum** throughout the title pages, running headers, PDF metadata, citation metadata and current documentation. Updated the existing document-title checks and rebuilt the PDFs/source package. All scientific text, theorem statements and proofs are unchanged; the full paper remains 22 pages with the same 221-word abstract.

# Immediate novelty comparison — 21 September 2026

Replaced the opening obstruction/method repetition with a direct prior-work comparison. The introduction now identifies the decisive modulus regime `P≫L` and shows its use at the sparse crossover. Recast the existing prior-work table as “source / established guarantee / contribution here,” and placed the closest methodological comparison before concurrent work. Explicitly credit the prior variable-time treatment of useful-bin/size dependence. All theorem statements and proofs, the 221-word abstract and 22-page length are unchanged. See [the method-significance audit](audits/method_significance_revision.md).

# Exclusive 3/11 PESS framing — 21 September 2026

Made the hierarchy explicit: the uniform excess theorem is the main algorithmic contribution, and `O*(2^(3n/11))` is its principal consequence and sole PESS headline bound. Removed the secondary signed/fixed-cardinality consequences from the abstract's closing pitch; they remain proved consequences in the body. No refinement is reintroduced. The paper remains 22 pages with a 221-word abstract. All theorem statements and proof blocks are unchanged from `5c9bbd4`. See the follow-up in [the method-significance audit](audits/method_significance_revision.md).

# Method significance — 21 September 2026

Strengthened the abstract, introduction and technical overview around the concrete useful-bin/size obstruction, the uniform excess guarantee at the reduction's supplied `N^(1/6)` threshold, and the resulting worst-case `3/11` bound. Explicitly credit ordinary amplitude amplification, modular counting/unranking and claw search as established ingredients. The internal `2/7` comparison identifies the method's contribution without claiming a barrier or optimality. Aligned the repository explanation and video narration; consolidated duplicate AI-development prose into the unchanged closing disclosure. All theorem statements and proofs are unchanged. The paper remains 22 pages with a 225-word abstract. See [the revision audit](audits/method_significance_revision.md).

## 21 September 2026 — one PESS result, 3/11

Focused the paper on the independent `O*(2^(3n/11))` PESS theorem and uniform excess bound. Removed the imported 7-SUM refinement, generic transfer and compatibility appendix, simplifying the outer algorithm and excess-spectrum corollary accordingly. The two central theorem statements and core proofs are unchanged. The presentation identifies QRAQM as standard in the cited algorithm literature while charging its resources, and distinguishes the publicly announced deterministic dense/average-case FOCS results from the quantum worst-case theorem. The paper is now 22 pages with a 214-word abstract. See [the revision audit](audits/single_result_revision.md).

## 21 September 2026 — submission typography correction

Raised the default 10 pt abstract to the nominal 11 pt body size and aligned title-page affiliation/date and running headers with it. Retained the separate title/abstract page, all wording and proofs, and the 25-page layout. Rebuilt all three PDFs, checked actual text sizes and rendered pages, and reproduced the refreshed source archive in a clean directory. See [current validation](history/2026-09-21/checks/submission_revision.json) and [visual review](audits/submission_visual_review.md).

## 21 September 2026 — one fixed budget across excess scales

Choose one dyadic budget from two inequalities, handle high multiplicities with a capped whole-list call, and reuse each prime's counting table across all remaining scales. This replaces scale-dependent optimization and rounding without adding a seed-freezing lemma or changing any of the 13 statement blocks. Updated both algorithms, the fixed-cardinality proof, finite arithmetic checks and formalization-scope records. The paper remains 25 pages with a 211-word abstract and no graphics; all recorded Lean proof inputs are unchanged. See [the fixed-budget audit](audits/fixed_budget_revision.md).

## 21 September 2026 — selective simplification, 25 pages

Adopted the revision pack's integer underpopulation bound in place of a case split and replaced repeated overview formulas with a worked PESS crossover example. Rewrote the abstract to 211 words, leading with the independent 3/11 result and separating the pinned-preprint 7-SUM refinement. Tightened prior-work attribution after primary-source checks. The full paper now has 25 pages without changing font sizes or margins; all 13 statement blocks and every other proof are unchanged. No redundant certificate or new result was added. See [the selective revision audit](audits/selective_revision.md).

## 21 September 2026 — paper without graphics

Removed the exponent figure and plotting script, replaced the arrow diagram with prose, and removed unused dependencies. Equations, tables and all statement/proof environments are unchanged. Current checks enforce the no-graphics requirement. Rechecked the official STOC 2027 call: the manuscript uses its required submission layout; the ACM `sigconf` template applies to accepted proceedings. The complete PDF remains 26 pages. See [the revision audit](audits/no_graphics_revision.md).

## 21 September 2026 — compact 26-page version

Reduced the complete paper from 30 to 26 pages, including a twelve-page main argument. Removed repeated exposition and duplicated PESS/transfer proofs, condensed artifact and bibliography notes, and kept all theorem statements, full technical proof obligations and limitations. Typography and margins are unchanged. The user confirmed shortening the existing proved version; no unsupported average-case theorem was added. See [the length-revision audit](audits/length_revision.md).

## 21 September 2026 — one binning lemma and one search schedule

Replaced the dense/sparse split in the main argument and implementation with the “Many useful bins” lemma, one padded multiplicity trial, and one balance with `P = floor(R)`. Recomputed the load cap, group count, success probability, repetition count and precision allocation. The original theorem statements and search primitives are unchanged. The retained single-bin construction now appears only in a comparison appendix; the 2/7 comparison and separate 7-SUM refinement remain supported. Updated the PESS explanation, abstract, introduction, overview and video together. Existing Lean inventories are unchanged and explicitly do not cover the new lemma or integer schedule. See [the revision audit](audits/unified_binning_revision.md).

## 21 September 2026 — private repository cleanup

Reused the existing private `eybmits/pess-quantum` repository under the author's normal account. Shortened the README and consolidated handoff/upload guidance in `docs/REPOSITORY.md` and the submission worksheets. Removed unused TeX and raster assets; retained all mathematical sources and check provenance. Added Make targets, portable local archive paths, a repository integrity/link/current-proof-input check, and lightweight push/PR CI with manual PDF/Lean options. No public release, license change or conference submission is part of this push.

## 21 September 2026 — significance framing

The introduction, abstract and overview now explain the causal contribution: the joint sparse-bin guarantee enables one fixed modular table, changes the setup/search balance and reaches the sparse lower-bound regime determining the independent 3/11 PESS result. The comparison quantifies the 18.2% exponent reduction from the named 1/3 benchmark. Related work credits AHJKS's earlier recognition of the useful-bin/size obstruction and its Shifted-Sums variable-time treatment. README and video narration are aligned. No new theorem or extension is asserted; concurrent-work, human-review and Lean-scope limits remain explicit. See [the framing audit](audits/significance_framing.md).

# 21 September 2026: proof-oriented STOC revision

The neutral title, strongest-result-first abstract, early sparse-excess comparison and figure, main-text algorithm outline, alphabetic appendices, current Lean scope, full BibTeX and submission preparation are recorded in [the improvement response](audits/submission_improvements.md). Validation is in [checks/submission_revision.json](history/2026-09-21/checks/submission_revision.json). Full concurrent-work theorem comparison and human expert sign-off remain open; no posting or submission occurred.

# Revision notes

## 20 September 2026: STOC positioning and presentation

- Center the paper on the uniform excess theorem and the joint sparse-bin/access analysis. Add the derived internal comparison 2/7 → 3/11 → 0.262777368..., keeping the imported 7-SUM step separate.
- Cite the concurrent FOCS 2026 work and the public NTU talk separately. State the comparison limits while no full manuscript was located in the dated search.
- Remove Lean from the abstract and discussion; keep a compact accurate artifact scope and preserve historical kernel evidence.
- Use the STOC 2027 submission layout, a separate named title page, alphanumeric citations and references at the end of the complete PDF. The key ideas and main/refinement proofs appear within the first twelve body pages.
- See [revision audit](audits/stoc_revision.md), [current validation](history/2026-09-21/checks/stoc_revision.json) and [STOC preparation](docs/STOC_2027.md).

## 20 September 2026: claw search and sparse residues

- Replace the custom Johnson-walk implementation in the main proof with a
  coloring and four-wise-independent restriction followed by published claw
  search. Use one shared output hash, chosen independently of other randomness.
- Strengthen the uniform excess budget to
  $O^*(\max\{(N^2/\Delta)^{1/4},(N^4/\Delta^3)^{1/7}\})$
  by building a modular counting table once per prime and reusing it across
  coherently amplified, size-capped residue trials.
- Balance the small-excess and reduced-instance branches at $k=6n/11$ to
  obtain the main $O^*(2^{3n/11})$ bound. The separate published 7-SUM input
  gives exponent $3\log_2 3/[7(1+\log_2 3)]=0.262777368328\ldots$.
- Preserve all 236 checked Lean statements and historical logs. Revise the
  crosswalk to distinguish reused finite components from the earlier custom
  walk and exponent identities. The new restriction, residue search and
  exponent formulas are conventionally proved and not Lean-checked.
- Identify the earlier manuscript by Git commit
  `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`, so historical labels and audit
  conclusions remain identifiable. The current build/check reports
  provide the evidence for this revision; old successful-build statements
  do not establish the status of changed documents.

## Prior revision

The earlier revision corrected the outgoing-reflection zero projector,
BLPS memory-compression interface, output-rank validation and prime-loss
constants, and documented the signed-ESS wrapper and the formalization
boundaries. Those custom-walk details and their check evidence remain
historical material. The witness-verification and modular-table component
statements retain their stated finite mathematical meaning.

Technical audits are bounded AI-assisted reviews. They do not certify
exhaustive priority, independent human expert review or a complete Lean
theorem for the quantum algorithm.
