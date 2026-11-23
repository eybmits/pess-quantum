# ICALP Track A submission checklist

Updated 10 November 2026 for the newly supplied paper and supplement. [Current validation](../checks/submission_revision.json) records artifact checks; [venue preparation](ICALP_2027.md) records the policy boundary. A local build or private push is not a conference submission.

**Status, 23 November 2026 (merge).** After the author's revision brief the 11/50 version and the 19-page version were merged: four theorems with complete proofs, 27 pages in LIPIcs, 20 of them main text without title page and references ([record](../audits/merge_2026-11-23.md)). The 20-page target of 22 November is exceeded because the brief asks for the trade-off and random inputs with complete proofs. The human reading concerns Sections 4 to 8 and both appendices ([guide](READING_GUIDE.md)). **Open for the author:** read the proofs; decide on "The author" versus "The author(s)" in the anonymous build; decide whether 26 pages are acceptable.

**Status, 23 November 2026.** Rebuilt after the author's plan: one main result, `O*(2^(11n/50))`, the modular theorem, and the refinement to `0.2186` in Appendix A; the 19-page version is archived ([record](../audits/rebuild_11_50_2026-11-23.md)). The AI declaration is a section of its own before the references. The human reading concerns Sections 4 to 6 and Appendix A ([guide](READING_GUIDE.md)). **Open for the author:** read the proofs; decide whether the ICALP build should say "The author(s)" instead of "The author" in the AI declaration, as the call asks that submissions not reveal the authors in any way.

**Status, 22 November 2026.** At most 20 pages and the official template, as the author asked: 19 pages in LIPIcs ([record](../audits/twenty_pages_lipics_2026-11-22.md)). The worst-case proofs were rewritten, so the human reading now concerns Sections 4, 5 and 6 ([guide](READING_GUIDE.md)). Page and section numbers in older entries refer to earlier versions.

**Status, 21 November 2026.** The author asked to make the paper ready for submission. Done: the one citation that was unverified, the exponent `1/5` for eight lists, was read in both cited papers and is correct ([citation audit](CITATION_AUDIT.md)); a [reading guide](READING_GUIDE.md) for Sections 8 and 9.3 was written. The paper did not change. **What only the author can do:** read Sections 8 and 9.3 or have them read; confirm ChatGPT in the AI statement; fill in the submission form; submit when Track A opens. The address `…/track-a/` of the conference site still returned "not found" on 21 November, so the posted call is still the one headed "for Track B".

**Status, 20 November 2026 (AI statement).** At the author's request the AI statement is now two sentences in Section 1.2, and the appendix with the details is gone; the paper has 36 pages. The author supplied the wording of another paper. Three things in it were changed, see [the record](../audits/exponent_7_32_2026-11-20.md): the tools and their uses are those of this paper, including the development of the algorithms and proofs; the author is not named, because the submission is anonymous; and "simulation and plotting code" became the test programs and the formalisation. **Open for the author:** confirm that ChatGPT belongs in the statement, as the earlier versions of the paper say; and make the sentence "The author reviewed the outputs" true for Sections 8 and 9.3 before submission.

**Status, 20 November 2026 (11 pt).** The author asked for the standard format. The call names 11 pt as its example of a readable font, so the paper is now set in 11 pt with one-inch margins: 37 pages, where the 10 pt version had 32. Nothing in the text changed except the place of the results table (top of page 3) and the page break before the last appendix, which is gone. Page numbers in the entries below refer to the 10 pt version.

**Status, 20 November 2026 (exponent 7/32).** The author supplied a five-page proof draft of a quantum algorithm for PESS with exponent `7/32` and asked for it to become the headline result, with four main results in all. It is now Theorem 1.1; the former main theorem is the trade-off Theorem 1.2; Theorem 1.3 has the exponent `11/40`; Theorem 1.4 is unchanged. Section 8 (14–19) contains the proofs, written out from the draft. The paper has 32 pages ([audit](../audits/exponent_7_32_2026-11-20.md)). **Open for the author:** Section 8 has been checked by AI tools only and is the least examined part of the paper; read it, or have it read, before submission. The author stated on 20 November that the draft was produced with Claude Opus 5.5, and the AI declaration says so; by a further statement of the author the strengthening of the random-inputs result was also produced with Claude Opus 5.5, and the declaration says so.

**Status, 20 November 2026 (short version).** At the author's request, and in response to a critical reading supplied by the author, the paper was rewritten in the form of Bhati et al. (FOCS 2026): 25 pages, standard terms, as little mathematics as possible before the proofs, an AI declaration on page 3. The proof of Theorem 1.1 now ends on page 11 and uses only `A≤(2n+1)F`, which follows from two inequalities of Jin and Wu; the structural property with the constant 21 is Section 7. Credits were added for the random-prime bins (Jin and Wu) and for the plan of the random-input analysis (Bhati et al.). All 60 statements and proofs of the tutorial version are in the paper, changed only by 61 declared replacements (terms and wording, one correction in a remark, one sentence deleted, one clause added), and one lemma was added ([audit](../audits/short_version_2026-11-20.md)). Open for the author: say in the AI declaration which proofs you have verified yourself; confirm the attribution of the exponent `1/5` for eight lists to Grassi et al. and Naya-Plasencia and Schrottenloher in their papers; an expert reading of Section 8.3; the type size.

**Status, 20 November 2026 (tutorial revision; superseded the same day).** At the author's request the paper was rewritten to read like a tutorial: a table of four results (previous against new bound), the technique on a running example, three quantum tools as the only background, and for every stage a goal, the idea, the proofs and a summary. All 60 statements and proofs are unchanged; the random-inputs theorem is now Theorem 1.4, so that the four main results are Theorems 1.1 to 1.4. The paper has 29 pages ([audit](../audits/tutorial_revision_2026-11-20.md)).

**Status, 20 November 2026 (one paper, two builds).** At the author's request the ICALP submission and the arXiv version are now the same paper: 24 pages in the `article` class, four main results, every proof where it is used. The anonymous build is the file to submit; the named build differs in the author line only, and the build fails otherwise ([audit](../audits/one_paper_two_builds_2026-11-20.md)). The LIPIcs version with three results is archived. Open for the author: an expert reading of the random-inputs proof (Section 6.3 then, Section 6.4 now), the choice of 10 pt type (the call names 11 pt as an example of a readable font), and the items below.

**Status, 17 November 2026 (body revision).** Following two reader reports, the excess sampler and the proof of the stability theorem moved into the main text, which now fills the ten pages after the title page (24 pages in all). The dense route, kernel, cores and black-box barrier are stated there, and the modular trade-off, the comparison table, "Why not faster?" and the polynomial-space caveat return from the 40-page version. Every statement and proof was compared by label with both earlier versions, and all 24 pages were inspected ([audit](../audits/body_revision_2026-11-17.md)). AI tools rechecked the black-box proof, which received minor fixes, and every cited source, which led to six citation fixes. The FOCS 2026 entry of Bhati et al. still has no pages or DOI. The author's own reading of every proof and of each cited result remains open.

**Status, 17 November 2026 (short version).** The paper was rewritten into a six-page main text with nine proof appendices (23 pages); every kept statement and proof was compared token by token with the previous version, and all pages were inspected ([audit](../audits/short_version_2026-11-17.md)). The random-inputs theorem moved into a separate note.

**Status, 17 November 2026 (exposition).** A reader report on presentation was acted on without changing any statement or proof ([audit](../audits/exposition_revision_2026-11-17.md)); all 40 pages were inspected after rebuilding.

**Status, 17 November 2026.** Theorem 1.3 (random inputs) was added from a supplied note after a step-by-step proof check and independent exact finite checks ([audit](../audits/random_inputs_2026-11-17.md)); its literature position is stated in §8.1. Appendix F names ChatGPT as the source of the note.

**Status, 15 November 2026.** An AI-assisted review found no proof errors; its four citation and claim corrections were applied the same day, and minor clarity points remain open ([review](../audits/review_2026-11-15.md)). The posted call now fixes the format, length, anonymity and AI-disclosure rules; only the dates and the portal are still open. After the corrections the paper was rebuilt (31 pages, no LaTeX warnings), preflight passed, and a clean rebuild of the anonymous source archive matched the review PDF page by page. The boxes below remain the author's to tick.

## Scientific freeze

- [ ] Review the excess, the simple sampler and the sampler with two halves (Section 4): finite precision, the coherent erasure, the bound for `t=0`, the caps.
- [ ] Review the block test, the compressed table and its residue targets (Lemmas 4.3, 4.4, 5.1), access/unranking, and the collision search in a residue class (Proposition 5.2).
- [ ] Review the structural lemma, the reductions for small and large `A` and the parameters of Theorem 1.1 (Section 6).
- [ ] Review Appendix A: windows, the `F`-bound and the exponent table.
- [ ] Review primary-source references; keep comparisons with conjectured bounds distinct from lower bounds.
- [ ] Review QRACM construction/storage and active-workspace accounting, plus the no-QRACM endpoint.
- [ ] Keep the sharpness conjecture and random-instance simulations distinct from proved theorems.
- [ ] Confirm the new Lean file's exact scope and fresh toolchain outcome; keep the two older packages version-specific.
- [ ] Distinguish supplied numerical records, fresh bounded runs and any full reruns.
- [ ] Record independent human expert review if obtained, identifying its version and scope.

## Document and artifact freeze

- [ ] Recheck the final Track A deadline, portal, format, anonymity, page counting and disclosure requirements.
- [ ] Reconcile current full-paper and abstract length with those actual rules.
- [ ] Inspect every page, equation, diagram, table and reference in both builds.
- [ ] Check anonymity in PDF text, metadata, links, source comments, bibliography and separate supplement.
- [ ] Rebuild the source archive in an empty directory; record hashes and comparison with the current reading copy.
- [ ] Include only intended anonymous files in each archive; exclude private worksheets and historical named artifacts.
- [ ] Record the final commit and hosted check result for that commit.

## Author and submission actions

- [ ] Complete author metadata, conflicts, funding, eligibility, permissions and declarations privately.
- [ ] Confirm the detailed AI-assistance disclosure accurately reflects the supplied version and subsequent editing.
- [ ] Check prior/simultaneous submission history against the final call.
- [ ] Obtain explicit authorization for any conference upload or public posting.
- [ ] Preserve the actual receipt and uploaded-file hashes after authorized submission.

Historical PASS records do not complete scientific review or author declarations for a new version.
