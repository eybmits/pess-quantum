# Claims and assumptions

The uniform collision-excess theorem is the main algorithmic contribution; its principal application gives the sole PESS headline bound, `O*(2^(3n/11))`. This page describes results stated and conventionally proved in the manuscript. It does not upgrade the scope of the accompanying Lean checks. The [complete paper](../build/PESS_Complete_Paper.pdf) is the reference for definitions, proofs and theorem numbering.

## Problem and computational model

Pigeonhole Equal Subset Sum (PESS) takes positive integer weights $w_1,\ldots,w_n$ with

$$
\sum_{i=1}^{n}w_i<2^n-1.
$$

The goal is to return distinct subsets $A,B\subseteq[n]$ satisfying $\sum_{i\in A}w_i=\sum_{i\in B}w_i$. The promise guarantees a solution. Cancelling common elements produces disjoint witnesses; positivity ensures both remaining subsets are nonempty.

The complexity statements use **quantum random-access quantum memory (QRAQM)**, the standard random-access model used by the cited subset-sum and claw-search algorithms. [Allcock et al., §2.2, p. 9](https://arxiv.org/pdf/2111.07059v2#page=9) specifies coherent access to quantum memory with polylogarithmic overhead. Time includes gates, coherent memory accesses, input loading and initialization; space includes stored classical tables and quantum memory. The bounds allow exponential storage. The notation $O^*$ suppresses polynomial factors in input bit length. The published claw-search interface and Supplementary Information describe the required operations and costs.

## Theorem 1: the PESS bound

For every input satisfying the PESS promise, the manuscript gives a quantum algorithm returning a witness with probability at least $2/3$ using time and space

$$
O^*(2^{3n/11}).
$$

The named classical comparison is the $O^*(2^{n/3})$ algorithm of [Jin, Williams and Zhang, ESA 2025](https://doi.org/10.4230/LIPIcs.ESA.2025.86). The exponent decrease against this bound is $2/33$.

This comparison concerns algorithmic upper bounds. It establishes no lower bound against unrestricted classical algorithms, polynomial-space algorithm, or near-term hardware advantage.

## Theorem 2: uniform collision-excess search

For $m\ge1$ arbitrary integer weights, including signed weights, define

$$
N=2^m,\qquad f_t=|\{A\subseteq[m]:\sum_{i\in A}w_i=t\}|,\qquad F=\sum_t(f_t-1)_+.
$$

Thus $F=N-\#\{\text{distinct subset sums}\}$ counts representations beyond the first for each sum. It differs from the number of unordered colliding pairs, $\sum_t\binom{f_t}{2}$.

Given an integer $1\le\Delta<N$, the algorithm has a fixed time and space budget

$$
T(N,\Delta)=O^*\!\left(\max\left\{(N^2/\Delta)^{1/4},\ (N^4/\Delta^3)^{1/7}\right\}\right).
$$

If $F\ge\Delta$, success probability is at least $2/3$. On every input, including when that promise fails, the algorithm respects the budget and returns only an exactly verified collision or failure. This behavior permits PESS to try several candidate instances and guesses.

The theorem uses **the additive structure and access procedures for implicit subset sums**. It is not a bound for an arbitrary collision oracle with these numerical parameters. Modular counting and coherent indexing are part of its implementation and cost analysis.

## Consequence: the excess spectrum

For $0\le\beta<1$, a supplied $1\le\Delta\le F$ with $\Delta\ge2^{\beta m}$ gives signed ESS time and space

$$
O^*(2^{m g(\beta)}),\qquad
g(\beta)=\max\{(2-\beta)/4,(4-3\beta)/7\}.
$$

The two terms cross at $\beta=2/5$. The seventh-root term dominates below that point and the fourth-root term above it. A supplied $\Delta=\Omega(N)$ gives $O^*(N^{1/4})$ time and space without requiring the impossible literal promise $F\ge N$. This is a consequence of Theorem 2, using the same procedure and charged subset-sum access.

## Method and dependencies

The significance has three linked parts. First, useful bins must be small enough to search: the joint load/concentration lemma controls these properties simultaneously. Second, it yields a uniform, preprocessing-inclusive budget, including false supplied promises, at the reduced excess lower bound `Δ ≈ (N′)^(1/6)` actually needed by the PESS reduction. Third, composing with the existing reduction gives the full-promise worst-case `3/11` bound. Ordinary amplitude amplification, modular counting/unranking and the published single-claw algorithm are credited ingredients. The contribution is the joint guarantee and the uniform algorithm it makes possible.

| Source | Role in the manuscript |
| --- | --- |
| [Jin–Wu, ICALP 2024, Section 3.2](https://doi.org/10.4230/LIPIcs.ICALP.2024.94) | Collision excess, dyadic frequency groups and prime-modular filtering |
| [Allcock et al., arXiv:2111.07059v2](https://arxiv.org/abs/2111.07059v2) | Published claw search with one retained match, modular counting/unranking and amplitude amplification |
| [Jin–Williams–Zhang](https://doi.org/10.4230/LIPIcs.ESA.2025.86) | Structural reduction, small-excess subroutine and named classical benchmark |

Groups of $h$ equal values contribute quadratically many collision pairs, while disjoint-pair extraction retains only linearly many. A random coloring and four-wise-independent restriction retain a claw with constant probability; the published search theorem is then used with one match. The excess algorithm uses one table-size budget and the same residue-search procedure at every remaining multiplicity scale. It builds one counting table for each sampled prime, reuses it across those scales, and retains it throughout each amplitude-amplification call. The residue, color and sampling seeds lie inside the amplified trial; prime sampling and table construction lie outside it.

For $L$ selected sums with $h\le f_v<2h$ and integer $2\le P\le N/h$, the “Many useful bins” lemma controls the load encountered by selected values and their concentration across bins. With probability at least $1/2$ over a uniform prime in $[P,2P]$, at least $\min\{L,P\}/(16(\Gamma+1))$ residue bins have size at most $16(\Gamma+2)N/P$ and contain at least $K_0=\max\{1,\lfloor L/(8P)\rfloor\}$ selected values. This gives conditional fixed-prime trial success at least $\rho_0=\min\{1,L/P\}/(64(\Gamma+1))$. The selected values are analytical witnesses, not data the algorithm must identify.

The resulting scale cost is

$$
O^*\!\left(P+\max\left\{\left(\frac{N^2}{PLh^2}\right)^{1/3},\left(\frac{N^4}{PL^3h^4}\right)^{1/6}\right\}\right).
$$

Set $d=\max\{1,\Delta/(2m)\}$ and choose $P$ as the smallest power of two satisfying $N^2\le dP^4$ and $N^4\le d^3P^7$. Since $N=2^m$, we have $2\le P\le N$ and $N/P$ is integral. A capped preliminary whole-list call with one group of size $h_0=N/P+1$ finds a collision with constant probability if any value occurs more than $N/P$ times, at cost $O^*(P^{2/3})$. Its budget is unchanged when that promise fails.

When no such value exists, a correct dyadic scale has $h\le N/P$, precisely the binning lemma's admissibility condition. Try each such scale with $L=\lceil d/h\rceil$, skipping $Lh>N$, on each sampled prime's fixed table. Since $Lh\ge d$ and $h\ge1$, the two search terms are at most $(N^2/(Pd))^{1/3}\le P$ and $(N^4/(Pd^3))^{1/6}\le P$. Thus all scales fit the same $O^*(P)$ budget. Only the correct scale needs a good prime, so no simultaneous-prime guarantee is required. Prescribed repetitions, size caps, feasible supplied group counts and exact verification bound every branch, including incorrect guesses. The smallest dyadic $P$ is within a factor of two of the fourth/seventh-root envelope with $d$ in place of $\Delta$; these parameters differ by only a polynomial factor.

The complete discussion of related collision results is in [`manuscript/related.tex`](../manuscript/related.tex), with sources in [`manuscript/references.bib`](../manuscript/references.bib). These comparisons identify specific theorem interfaces; the repository does not certify an exhaustive novelty search.

## Internal comparison and concurrent work

Holding the structural reduction and small-excess algorithm fixed, the intermediate single-bin bound gives exponent 2/7 and the unified fixed-table residue search gives 3/11. Their difference is 1/77. The single-bin derivation and its required dense-bin estimate are retained in the comparison appendix, separate from the main uniform proof. This is an internal comparison of attained upper bounds; it does not establish optimality for single-bin methods or cite 2/7 as an independently published result.

The accepted FOCS 2026 paper by Bhati, Dutta, Joux, Rajasree and Węgrzycki is acknowledged. Public seminars announce a deterministic classical algorithm in the dense regime $M=2^{o(n)}$, where $M$ bounds one input weight, and an average-case algorithm. The inspected announcements state no quantum result. The announced dense bound is stronger on that restricted regime, while our quantum PESS theorem applies to every input satisfying the PESS promise. The full input distribution and success/resource guarantees of the average-case result are unavailable in the abstracts. No full manuscript was located in the public-source check dated 21 September 2026, so the complete theorem and technique comparison remains open. See the [source evidence and comparison boundary](../audits/concurrent_work_2026.md).

## Proof and evidence boundaries

| Evidence | What it supports |
| --- | --- |
| Main article and Supplementary Information | Conventional proofs of algorithmic claims and interfaces |
| Lean companion | 104 supplemental plus 236 historical checked component statements, 340 total; reused and superseded roles are distinguished in the scope report |
| Exact Python examples | Finite frequency examples and exponent calculations |
| Technical audit notes | Bounded, AI-assisted reviews of arguments and source compatibility |
| Build and release checks | Document/artifact consistency and recorded reproducibility evidence |

The full claw-restriction proof, fixed-table residue amplification, replacement many-useful-bins lemma and global-budget schedule have not been formalized. `SparseBinControl` covers the superseded isolation argument, not the replacement mass/concentration proof. Current real-valued exponent algebra remains checked, but it does not certify the global dyadic budget, high-multiplicity call or algorithmic cost derivation. Broader exponent-transfer statements preserved in the unchanged Lean inventories are historical components rather than additional claims of the current manuscript. Successful witness verification and exponent identities do not themselves prove the complete search algorithm's success probability and running time. The [verification guide](VERIFICATION.md) describes the formal boundary explicitly.
