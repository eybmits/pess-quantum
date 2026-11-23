# Twenty pages, LIPIcs template — 22 November 2026

The author asked for at most 20 pages if possible and for the correct template in the ICALP version.

## Result

| Build | Class | Pages, everything included |
|---|---|---|
| `build/PESS_ICALP.pdf` | `lipics-v2021`, release v2021.1.3, anonymous, line numbers | 19 |
| `build/PESS_arXiv.pdf` | `article`, 11 pt, named | 19 |

Without title page and bibliography the ICALP build has at most 17 pages. All four theorems have their previous wording and are proved in the paper; there is no appendix. The class file is byte-identical to the one in the publisher's repository, compared by SHA-256 on 22 November.

## Rules, as read on 22 November

- The posted ICALP 2027 call (headed "for Track B"; no Track A page exists yet) sets no page limit, recommends LIPIcs, asks for a title page, and reads ten pages after it for sure.
- Dagstuhl's author instructions recommend 20 main-text pages, not counting title page and bibliography, and leave the limit to the volume's editors.

## How the proofs became shorter

- **One sampler.** The sampler with windows now allows every window length. Length 0 is the plain sampler. With a plain table of `S` cells it solves the modular problem in time `O*(S+√(M/S))` for every `F`. The separate sampler, the case distinction by `F` and the modular use of collision search in bins are no longer needed.
- **One collision procedure.** The procedure for many collisions now allows a plain table (`d=0`) and then replaces the procedure for large `F` and its three lemmas.
- **An elementary structural lemma without the promise.** It loses a factor `n` and replaces Theorem 7.1 in the proof of Theorem 1.1, so the reduction gives `F>M²/(48nN)`. Running times change by polynomial factors only.

## What is no longer in the paper

The structural property with the constant 21 and its conjecture; the black-box lower bound; groups and short integer solutions; the running time in terms of `A`; both figures; the appendix on programs; some comparison and exposition. All of it is in [the archived version](../history/2026-11-22-36-page-version/README.md).

## Checks of the rewritten proofs

Two AI readers that had not seen the rewrite were asked to refute it, each with a scope of its own.

- **Table, sampler with windows, collision procedure, preliminaries.** No false statement, wrong exponent or missing condition. Two gaps in the compressed preliminaries: the lemma on ranking has to give one table for all residues, and the bound on the effect of finite precision was too weak for success probability `1−o(1)`. Three unclear points: primes uniformly random, caps in terms of known quantities, the search without measurements. All fixed. The reader also ran exact state-vector tests of the sampler on 16,972 small configurations, for every window length.
- **Integer sums, random inputs, introduction and techniques.** No theorem or lemma refuted. Three false sentences in the overview (a missing Fourier transform, "list" for a residue class that is only searched, an overstated moment bound), six gaps (two definitions, one line in a trivial case, the precision bound, two attributions) and unclear passages. All fixed. The reader tested the three structural lemmas on 2.35 million lists.
- **Confirmation.** The first reader then checked every changed sentence of the correction. No error or gap; two undefined terms, both fixed afterwards, as was one ambiguous reference to a part of a proposition.
- **Finite checks of the author tool.** 344,550 lists for the structural lemma, 56,489 cases of the new bound for the reduction for small `A`, without a failure; `supplement/exponent_7_32/finite_checks.py` now tests the present statements and runs in `make check`.
- **Sources.** The attribution of the modular question and of the assumption on prefix sums were checked in the text of Jin and Wu; the bound and the memory model of Chukhin et al. in their full text.

All readers and the tool that wrote the proofs are Claude models.

No human has read the rewritten proofs. The earlier AI readings of 20 November apply to the previous proofs, not to these.
