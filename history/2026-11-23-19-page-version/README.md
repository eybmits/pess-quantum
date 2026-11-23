# The 19-page version — archived 23 November 2026

The version of commit `f5d41be` (19 pages; ICALP build in the LIPIcs class, arXiv build in the article class), archived before the paper was rebuilt around one main result with exponent `11/50`. It is complete in itself and is the base for the journal version and for the separate project on random inputs. It contains what the rebuilt paper leaves out:

- Theorem 1.1 with exponent `7/32` (proof gives `0.2186`) as the headline;
- Theorem 1.2, the trade-off `O*(2^(n/2)/S)` for `S ≤ 2^(n/4)`, and Corollary 4.4 for general `S`, both with the plain table (`d = 0`);
- Theorem 1.4 and Section 6, random inputs in `O*(2^(n/5))` with success probability `1-o(1)`;
- Proposition 4.3, the sampler with cyclic windows of every length and a lower bound `Φ` for `F`, in the main text;
- Lemma 5.2 with the bound `F > M²/(48nN)` in the main text.

The sources are in `manuscript/` (they build with the `frame.tex` / `frame-icalp.tex` switch of that commit), both PDFs in `build/`, the check records in `checks/`.
