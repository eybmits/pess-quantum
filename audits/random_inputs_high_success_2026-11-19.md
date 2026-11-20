# Random inputs with high success probability — 19 November 2026

**Note, 20 November 2026.** The "compact paper" below is now the only paper, the same for the ICALP submission and for arXiv ([record](one_paper_two_builds_2026-11-20.md)); the LIPIcs version without this theorem is archived.

The author supplied a six-page draft, preserved in [reference/2026-11-19](../reference/2026-11-19/README.md), and asked for its result to become the fourth main result of the paper, told as a light story. This record states what the paper now claims, how the proof was checked, and what remains open. The compact paper that contains it is covered by [its own record](arxiv_article_2026-11-19.md).

## The claim

**Theorem 1.6 (random inputs), compact paper only.** Fix `κ≥1` and let `2^n/κ ≤ U ≤ κ2^n`. For `a_1,…,a_n` independent and uniform on `{1,…,U}`, a quantum algorithm outputs two distinct subsets with the same sum with probability `1−o(1)`, over the input and its own randomness. On every input it takes time `O*(2^(n/5))`, uses `O*(2^(n/5))` cells of QRACM and polynomially many qubits, and never outputs a wrong pair.

- This strengthens the theorem of 17 November, which had success probability `Ω(n^{-2})` and is kept in the [draft note](../notes/random-inputs/README.md).
- The comparison is Bhati et al., Theorem 1.3: classical time `O*(2^(n/4))` with success `Ω(n^{-2})` in the same model.
- Remark 6.3 states the scope: an average-case result, nothing for a fixed input. It also notes that uniform numbers up to `⌊(2^n−2)/n⌋` are PESS instances, so that this product distribution on PESS instances is solved in time `O*(2^(n/5))`.
- The worst case stays at exponent `1/4`. The LIPIcs version in `manuscript/` does not contain this theorem.

## What changed against the earlier proof

| | 17 November note | Now |
|---|---|---|
| Filter primes | about `t=2^(n/5)` | about `t/n^3`, so that about `n^11` collisions are expected |
| Middle pattern `z` | one, fixed | `⌈log2 n⌉` independent random balanced patterns |
| Equal sums given the filters | bounded through a third modulus `ρ` | local limit estimate, exact up to `1+o(1)` (Lemma 6.4) |
| Second moment | `O(1)` times the first moment squared, with a lost factor `n^2` | `(1+o(1))` times the first moment squared for independent patterns |
| Conclusion | `Ω(n^{-2})` | `1−o(1)` |

## How the proof was checked

The draft is a sketch that refers to the earlier note for the algorithm. The paper does not copy it: Section 6 gives a complete proof in the paper's notation, written out step by step while checking each claim. Points where the written proof says more than the draft:

- **Local estimate (Lemma 6.4).** Explicit hypotheses (`ρ≥n`, eigenvalues of the Gram matrix at least `γ`, `γn` unit columns per coordinate), and three explicit bounds on the Fourier factor: `|f(s)| ≤ e^{−ρ²s²/2}` for `|s|≤1/(2ρ)`, and `|f(s)| ≤ min{1/√2, 1/(2ρ|s|)}` beyond. The draft's constant `0.8` on the middle range is replaced by the proved `1/√2`.
- **Typical pairs.** Defined by explicit thresholds, and the number of pairs that are not typical is bounded directly by Hoeffding's inequality, so no conditioning on balance is needed.
- **Second moment for any two patterns.** The Gram determinant is `(1−4g²)/4` with `|g|≤1/20` for all balanced `z, z'`, which gives claim (2) for `z=z'` and claim (3) for independent patterns from one computation.
- **Counting.** The bound `t^(a+b+v+3d)` on the number of pairs of pairs with given spans is proved for two different middle patterns, with the cases `d=2` and `d=1` separate.
- **Truncation.** The bucket of a counted pair is bounded by conditioning on the modular event, as in the draft; the lost expectation is `O(μ/n^5)`.
- **Algorithm.** The search is repeated `n` times per pattern, and drawing a balanced pattern is made explicit.

Finite checks, in [moment_checks.py](../supplement/random_inputs/moment_checks.py), run by `make check` and shipped with the arXiv ancillary files:

- the counting inequalities `α²β²m ≤ 2^(a+b+v+3d)` and `a+b+v−2d ≤ 7` outside the full class, exhaustively over all 117 subspaces of `Q^4` spanned by 0/1 vectors: 10,002 admissible pairs of spaces, no violation, and the bound is attained;
- the local estimate against exact probabilities: for `d=1` the ratio is 0.988 to 0.999 at `n=240, ρ=256`, and for `d=2` it is 0.966 to 0.977 at `n=ρ=32`, approaching 1 as `n` grows.

## Independent check

A second AI check read the supplied draft on its own, completed every sketched step and tested the steps numerically. Its verdict: correct, with no real gap, and three places where the draft leaves a hypothesis or a definition unstated. All three are stated in the paper's proof:

- **Size of `ρ` in the local estimate.** The draft's estimate is false for small `ρ` (ratio 0.39 at `ρ=101`, `n≈800`, `u=n`). Lemma 6.4 assumes `ρ≥n`, which is what its proof uses; in the application `ρ` is exponential in `n`.
- **Non-zero difference rows.** The case `d=1` of the counting bound needs both difference rows to be non-zero; otherwise the bound fails (`8192 > 4096` for one pair of spaces). Admissibility gives this, and the proof now says so. This sentence was added after the check.
- **Typical pairs.** The draft never defines them. The paper does, and states claim (3) as an average over independent patterns, which is all that holds.

The check also confirmed numerically:

- the three bounds on the Fourier factor for `ρ` from 3 to 100003;
- the local estimate (`d=1`: ratio 0.9993 at `n≈400`; `d=2`: within 0.5% for `n` from 160 to 640);
- the counting inequalities over the 117 subspaces, with the stated worst cases 512, 1152 and 2592;
- the Gram limits `1/2`, `1/20` and `0` by sampling;
- the first moment by Monte Carlo at `n=10` and `n=20` (4.02 observed against 4.03 predicted).

It did not check the citation of Bhati et al. or the two tools taken from the literature (capped search, ranking of residue bins); the citation was verified on 17 November and the tools are proved in the paper (search with a cap, residue bins).

## AI disclosure

The appendix on AI tools says: the algorithm and the `Ω(n^{-2})` proof come from a conversation with ChatGPT (OpenAI); the strengthening to `1−o(1)` was drafted with Codex (OpenAI); Claude checked both, rewrote the proof and wrote the check program. The attribution to Codex rests on the folder the draft was supplied from; the author should confirm it. **Correction, 20 November 2026:** the author stated that the draft was produced with Claude Opus 5.5. The paper's declaration and its appendix on AI tools now say so.

## Still open

- No human has checked this proof. It is the newest and least tested part of the paper, and the second-moment argument is delicate. An expert reading of Section 6.3 is the most valuable next step before the paper is posted or submitted.
- The finite checks cover the combinatorial inequalities and the shape of the local estimate. They do not test the asymptotic statement or simulate the algorithm at meaningful sizes: with primes of size `t/n^3` the algorithm only makes sense for very large `n`.
