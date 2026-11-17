# Random-inputs theorem — 17 November 2026

## Source and decision

The author supplied a 12-page German note ([reference/2026-11-17](../reference/2026-11-17/README.md)) proving that for `n` numbers drawn uniformly from `{1,…,U}`, `U=Θ(2^n)`, a quantum algorithm finds two subsets with equal sums with probability `Ω(n^{-2})` in time `O*(2^{n/5})` with `O*(2^{n/5})` QRACM records, together with an outside review proposing how to integrate it. At the author's request it is now **Theorem 1.3** of the paper, kept separate from the worst-case line: overview §2.9, proof section §8, proofs of the moment bounds in Appendix D. Stability and the black-box barrier became Theorem 1.4 and Proposition 1.5 by automatic renumbering.

## Proof check

Every step of the note was checked against its statements (AI-assisted, not independent human review): the algorithm and its resource bounds on every input; the conditioning on `a_i≤U₀=p₁p₂ρ` and the CRT and digit descriptions; the exact counting probability `p₁^{-4}p₂^{-2}ρ^{-1}` and `μ₀=Θ(1)`; the small-shift lemma (Chebyshev, Cauchy–Schwarz, Lipschitz convolution, `ρ≥8n^{3/2}`); the balanced-pair count via Vandermonde and the exclusions; the first moment; the second-moment rank analysis (ranks as dimensions of pattern spans, rank preservation for primes above 24, the `d_δ=1,2` cases, the six-pattern hyperplanes and the four-row table, the bound on the number of subspace pairs); the conditional fibre-size lemma and truncation; Paley–Zygmund, the size test, the final assembly and the reduction to `n'=10⌊n/10⌋`. **No gap was found.** The optional corollary for smaller `U` (Remark 8.5, time `O*(U^{1/5})`, PESS instances when `nU<2^n−1`) follows from the same prefix argument and was checked separately.

## Finite checks

The note's program `exact_audit.py` was not supplied. [supplement/random_inputs/exact_audit.py](../supplement/random_inputs/exact_audit.py) was written independently from the note's text and reproduces every reported count in exact arithmetic: 117 Boolean-spanned subspaces of `Q⁴` with dimensions `1, 15, 55, 45, 1`; 13,066 subspace pairs with both difference rows non-zero (288 with `d_δ=1`, 12,778 with `d_δ=2`) and no violation of inequality (22), including the 10,002 pairs the proof needs; the two six-pattern hyperplanes; 48,620 balanced and 30,024 admissible balanced pairs for `k=2`. [algorithm2_sim.py](../supplement/random_inputs/algorithm2_sim.py) runs Algorithm 2 classically with exhaustive instead of quantum search; with fixed seed it finds a verified pair in 7.2% of 2000 trials at `n=20` and 7.0% of 300 trials at `n=30`. Both run in `make check` and in the hosted workflow. Finite checks do not prove the theorem.

## Literature

A search up to November 2026 found no paper stating a quantum algorithm for random Equal Subset Sum. The exponent `1/5` coincides with that of the quantum `k`-sum algorithm of Naya-Plasencia and Schrottenloher (EUROCRYPT 2020) for `k=8` with many solutions, as `1/4` of Bhati et al. coincides with Wagner's algorithm for eight lists; those algorithms assume independent lists of unbounded length, which subset sums of blocks are not. Section 8.1 states this comparison. For random Subset Sum with a target, the best QRACM bound is `2^{0.236n}` (Bonnetain–Bricout–Schrottenloher–Shen, ASIACRYPT 2020). A heuristic QRAQM bound `2^{0.1843n}` for random Subset Sum (Y. Li, *Information* 16:887, 2025) concerns a different problem and model and is not cited.

## Integration

The note's notation was renamed to avoid clashes with the paper (blocks `L, R, T`, `L⁺=L∪T`; families `𝓛_z, 𝓡, 𝓛⁺`; primes `p₁, p₂`, `P=p₁p₂`, auxiliary modulus `ρ`; event `Ω₀`; digits `a_i^lo, a_i^hi`; fibre size `fib`; dimensions `d_{L⁺}, d_R, d_V, d_δ`; shift variables `ξ, ζ`; range `U` and `κ`). Its computation model and search lemma were replaced by references to Section 3, Lemma 5.4 and Lemma 3.1. Abstract, Table 1 (new random-inputs block), §1.2 (Idea 3), §1.3, §1.4, "Why not faster?", the notation table, the discussion (random inputs, open problems 1 and 4), the tests table and the AI-use appendix were updated. Self-imposed editorial page and abstract targets were raised; ICALP 2027 Track A sets no such limits. The paper now has 38 pages.

## AI disclosure

The author confirmed that the note was produced in a conversation with ChatGPT (OpenAI); Appendix F says so, and that Claude (Anthropic) checked the proof, wrote the two programs and integrated the section.
