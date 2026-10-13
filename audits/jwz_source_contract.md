# JWZ source contract and reduction audit

Date: 2026-10-14. Scope: reviewer concern 1, plus the reduction boundary and the exponent limitation in concern 3. This is a source and mathematical argument check, not an independent human referee report, a Lean proof of the imported algorithm, or an end-to-end quantum implementation.

## Primary sources checked

- Jin, Williams, and Zhang, *New Algorithms for Pigeonhole Equal Subset Sum*, ESA 2025, DOI [10.4230/LIPIcs.ESA.2025.86](https://doi.org/10.4230/LIPIcs.ESA.2025.86), published version, article pages 86:1–86:12. [Primary PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.86/LIPIcs.ESA.2025.86.pdf).
- Jin and Wu, *A Faster Algorithm for Pigeonhole Equal Sums*, ICALP 2024, DOI [10.4230/LIPIcs.ICALP.2024.94](https://doi.org/10.4230/LIPIcs.ICALP.2024.94), published version, article pages 94:1–94:11. [Primary PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.94/LIPIcs.ICALP.2024.94.pdf).

Both complete primary PDFs were opened and their relevant statements and proofs read on the audit date. The manuscript's attributions refer to these proceedings versions, not to potentially different preprint numbering. Restatements use this paper's notation; they are not presented as verbatim prose quotations.

## Exact source locations

| Contract | JWZ25 location | Original Jin–Wu location |
|---|---|---|
| Excess definition | Definition 3, p. 86:3 | Equation (3), p. 94:4 (`d`) |
| Proper-prefix condition | Equation (1), pp. 86:3–4 | Equation (1), p. 94:3 |
| Structural estimate | Lemma 4 and equation (2), p. 86:4; proof Appendix A, pp. 86:11–12 | Equation (8), p. 94:5 |
| Deterministic small-excess routine | Lemma 5, p. 86:4 | Lemma 4, p. 94:4; proof Section 3.1, pp. 94:4–5 |
| Enumerating high-index pairs | Lemma 9, pp. 86:5–6 | Not imported from the older paper |
| Transferring excess to a signed list | Lemma 10 and Claim 11, pp. 86:6–8 | Not imported from the older paper |

## Notation and hypotheses

The identities used are

\[
F_{\rm paper}=F_{\rm JWZ}=d_{\rm JW}
=\sum_{t\in\mathbb Z}\max\{f_t-1,0\},
\qquad f_t=|\{S\subseteq[n]:w(S)=t\}|.
\]

Our `D` is the upper-bound parameter called `Delta` in both source small-excess statements. It is unrelated to the lower-bound parameter `Delta` of our uniform quantum excess theorem. The source's admissible range is exactly

\[
1\le D\le 2^n/(3n^2),\qquad F\le D.
\]

The source's structural conclusion is exactly

\[
-iF\le w_i-2^{i-1}\le F\quad (i\in[n]).
\]

For both imported conclusions, the active manuscript establishes all input hypotheses: positive integers, strict increasing order, total sum below `2^n-1`, and every proper-prefix sum at least `2^i-1`. Repeated weights yield an immediate valid singleton collision before applying the contract. Selecting the shortest prefix satisfying PESS establishes the proper-prefix inequalities. Subsequent `n` and `F` refer to that retained prefix. They need not equal the original input's parameters; its witnesses nevertheless lift by retaining the corresponding original indices. Its size does not exceed the original size.

The manuscript now includes these explicit identifications, separate exact lemma references, and the short missing-subset-sum argument proving the structural estimate. The small-excess algorithm remains an attributed input, with its complete preconditions and original proof location exposed to the reader.

## Checking the actual supplied budget

The implementation in the proof chooses

\[
k_0=\lfloor6n/11\rfloor,\quad D=2^{k_0+1},
\]

and treats `n<64` exhaustively. On the remaining inputs,

\[
D\le2^{6n/11+1}\le2^n/(3n^2).
\]

The second inequality follows for every `n>=64`, not merely an asymptotic tail. Raising it to the eleventh power reduces it to `2^(5n-11)>=3^11 n^22`. It holds at 64, and the left-to-right ratio increases with `n`: the one-step multiplier is `32(n/(n+1))^22`, at least `32(64/65)^22>1`. These two integer inequalities were evaluated exactly. As an additional arithmetic check, the actual floored budget was checked with integer arithmetic for `64<=n<=1000`.

A polynomial clock multiplier can be fixed from the cited deterministic algorithm. Positivity and the PESS total bound give `O(n)`-bit weights. Consequently its promised-input runtime is bounded by `q(n) ceil(sqrt(D))` for a single fixed polynomial. The manuscript caps that many steps even if `F>D`, and checks any proposed witness. Hence an incorrect promise cannot invalidate either the runtime guarantee or soundness. Exhaustive search for finitely many sizes below 64 is covered by the asymptotic bound after increasing its constant.

## Remaining reduction interfaces checked

The proof's pair enumeration is fixed before relying on the excess guess. Its ternary template has at most `ceil(log2(6n^2))` free coordinates, so its polynomial work bound holds on wrong guesses too. On the correct guess `2^k<=F<2^(k+1)`, the structural estimate ensures that every disjoint close pair occurs in the template. Removing an intersection changes neither the signed difference nor the reduced list. The diagonal case appends no dummy zero. A zero difference for distinct disjoint high-index sets is a genuine original collision.

The averaging calculation keeps the same multiplicities as the source's Claim 11. In particular, the two sides of an appended signed coordinate represent two independent families of subsets, so repeated reduced sums contribute correctly to excess.

For `F>D`, `k=floor(log2(F))` is in the loop `k0+1,...,n-1`. The upper endpoint follows from `F<2^n`. The promise sent to the uniform theorem is integral:

\[
\Delta_k=\left\lceil\frac{2^{2k-n}}{200n^5}\right\rceil.
\]

Since reduced excess is an integer, at least the ceiling is attained on one enumerated list. The supplied range is valid independently of whether the guess is correct. Indeed, `2k-n<=k-1`, and the divisor is at least one, so `1<=Delta_k<=2^(k-1)<2^m` for `m` equal to `k` or `k+1`. Actual loop endpoints were additionally checked exactly for `64<=n<=1000`; the displayed argument covers all sizes. Sequentially trying a polynomial number of false guesses preserves the fixed budget. Fresh randomness and witness verification preserve the success probability of the one correctly promised call.

## Exponent and limitation

Our own substitution into the uniform bound gives the certified envelope

\[
\max\{2^{k/2},2^{n/4},2^{(3n-2k)/7}\}.
\]

Equating `k/2=(3n-2k)/7` gives `k=6n/11` and exponent `3/11`. A faster small-excess branch changes the first term, but the current reduction and excess estimate still leave the middle term. Thus these estimates cannot establish a bound below exponent `1/4`. This is a limit of these upper-bound estimates, not a proved lower bound on PESS, on all algorithms using this reduction, or on quantum collision finding.

Outcome: no mismatch in either imported JWZ statement was found. The principal source-contract concern is addressed by explicit statements, notation correspondence, normalization checks, and a reproduced short structural argument. This audit does not remove the separate need to justify the quantum search and coherent implementation interfaces.
