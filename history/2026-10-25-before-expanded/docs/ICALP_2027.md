# ICALP 2027, Track A

Active target: Track A, Algorithms, Complexity and Games. This is preparation, not a completed submission or certification against a final call.

## Policy record

The earlier check on **14 October 2026** recorded Kraków, Poland, 5–9 July 2027; a February 2027 Track A deadline without its exact day; anonymous submissions; and one Track A round. This framing revision does not claim a fresh policy lookup. Recheck all live requirements before submission.

Sources in that record: [EATCS conference listing](https://eatcs.org/index.php/future-icalps), [2027 announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012640.html), [conference website](https://icalp.uj.edu.pl/home/).

The earlier `/track-a/` request returned HTTP 404. The available [Track B guidelines](https://icalp.uj.edu.pl/track-b/) described a separate title/abstract page, contributions within the next ten pages, no total limit and recommended LIPIcs formatting. These are Track B rules and a provisional design reference, not verified Track A requirements. They do not establish the present manuscript's eligibility or page compliance.

## Current project choices

- One anonymous reading/review PDF, `build/PESS_Complete_Paper.pdf`.
- Official, unmodified `lipics-v2021` class and `plainurl` style; [provenance](../../../manuscript/template/UPSTREAM.json). No custom margins or font compression.
- The selected [supplied ICALP PDF](../../../reference/PESS_ICALP_submission.pdf) is preserved as the content baseline before stronger framing. The current title is **Breaking the 2^(n/3) Barrier for Pigeonhole Equal Subset Sum with Quantum Walks**. The revision adds a modularity theorem and published-ingredients corollary, retaining the figures and appendices; it is not a fidelity reconstruction of that PDF. Actual rebuilt counts belong to [validation](../checks/submission_revision.json). The 250-word abstract cap is an editorial choice.
- Theorem 1 gives `5/19`; Corollary 2 gives `α≈0.262777368`; Theorem 5 is the uniform excess result. Theorem 8 gives the `2/7` baseline and complete short-solver transfer; Corollary 9 recovers `3/11` with published ingredients. The earlier exclusive `3/11`, no-graphics and twelve-page selections are historical choices.
- The paper is being prepared for Track A; its expanded length must be reconciled with the final call before submission. The framing revision does not silently compress scientific content to an unverified limit.
- No invented submission ID, DOI, volume, publication license or acceptance status.
- The AI disclosure remains; it establishes neither independent human sign-off nor end-to-end Lean verification.

Use the [checklist](SUBMISSION_CHECKLIST.md) at freeze and the [private worksheet](SUBMISSION_METADATA.md) for actual author information. The named private repository is separate from the anonymous PDF/source archive. Build the ZIP with `make package` and reproduce it in a fresh directory.

No conference upload, arXiv posting or public repository change is included. STOC's former video/public-version workflow is not an ICALP instruction. The final Track A length, anonymity, AI and artifact policies require a live check.
