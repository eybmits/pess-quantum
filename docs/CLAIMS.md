# Claims and assumptions

This page describes results stated and conventionally proved in the manuscript. It does not upgrade the scope of the accompanying Lean checks. The [complete paper](../build/PESS_Complete_Paper.pdf) is the reference for definitions, proofs and theorem numbering.

## Problem and computational model

Pigeonhole Equal Subset Sum (PESS) takes positive integer weights $w_1,\ldots,w_n$ with

$$
\sum_{i=1}^{n}w_i<2^n-1.
$$

The goal is to return distinct subsets $A,B\subseteq[n]$ satisfying $\sum_{i\in A}w_i=\sum_{i\in B}w_i$. The promise guarantees a solution. Cancelling common elements produces disjoint witnesses; positivity ensures both remaining subsets are nonempty.

The complexity statements use **quantum random-access quantum memory (QRAQM)**. Time includes gates and coherent memory accesses; space includes stored classical tables and quantum memory. The notation $O^*$ suppresses polynomial factors in input bit length. The published claw-search interface and Supplementary Information describe the required operations and costs.

## Theorem 1: the basic PESS bound

For every input satisfying the PESS promise, the manuscript gives a quantum algorithm returning a witness with probability at least $2/3$ using time and space

$$
O^*(2^{3n/11}).
$$

The named classical comparison is the $O^*(2^{n/3})$ algorithm of [Jin, Williams and Zhang, ESA 2025](https://doi.org/10.4230/LIPIcs.ESA.2025.86). The exponent decrease against this bound is $2/33$.

This comparison concerns algorithmic upper bounds. It establishes no lower bound against unrestricted classical algorithms, polynomial-space algorithm, or near-term hardware advantage. The basic theorem does not use the 7-SUM result needed for Theorem 3.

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

## Theorem 3: the separate 7-SUM refinement

The manuscript separately composes its method with Theorem 1.2 of [Chukhin, Kulikov, Levitskii and Mihajlin, arXiv:2608.07309v1](https://arxiv.org/abs/2608.07309v1). The stated PESS time and space bound is

$$
O^*(2^{cn}),\qquad c=\frac{3\log_2 3}{7(1+\log_2 3)}=0.262777368\ldots<0.262778.
$$

The external ingredient is a worst-case indexed-list 7-SUM search theorem. The compatibility argument addresses signed integer inputs, word sizes, modularization, padding, indexed witnesses and exact verification. Its version is pinned so that the dependency is identifiable.

The retained Lean exponent-transfer identities concern the previous cost envelope and its $0.269668680\ldots$ refinement. They do not check this revised exponent, the external 7-SUM algorithm or the complete reduction.

## Method and dependencies

| Source | Role in the manuscript |
| --- | --- |
| [Jin–Wu, ICALP 2024, Section 3.2](https://doi.org/10.4230/LIPIcs.ICALP.2024.94) | Collision excess, dyadic frequency groups and prime-modular filtering |
| [Allcock et al., arXiv:2111.07059v2](https://arxiv.org/abs/2111.07059v2) | Published claw search with one retained match, modular counting/unranking and amplitude amplification |
| [Jin–Williams–Zhang](https://doi.org/10.4230/LIPIcs.ESA.2025.86) | Structural reduction, small-excess subroutine and named classical benchmark |
| [Chukhin et al., v1](https://arxiv.org/abs/2608.07309v1) | Additional worst-case 7-SUM ingredient for Theorem 3 only |

Groups of $h$ equal values contribute quadratically many collision pairs, while disjoint-pair extraction retains only linearly many. A random coloring and four-wise-independent restriction retain a claw with constant probability; the published search theorem is then used with one match. In the sparse-excess regime, a counting table is built once for a fixed prime and reused while amplitude amplification searches its residues. Size-capped bins and exact verification provide a common trial budget and success flag. The dense-excess regime retains the previous modular-filtering bound.

The complete discussion of related collision results is in [`manuscript/related.tex`](../manuscript/related.tex), with sources in [`manuscript/references.tex`](../manuscript/references.tex). These comparisons identify specific theorem interfaces; the repository does not certify an exhaustive novelty search.

## Internal comparison and concurrent work

Holding the structural reduction and small-excess algorithm fixed, the intermediate single-bin bound gives exponent 2/7 and the fixed-table sparse-residue bound gives 3/11. Their difference is 1/77. This is an internal comparison of attained upper bounds; it does not establish optimality for single-bin methods or cite 2/7 as an independently published result.

The accepted FOCS 2026 paper by Bhati, Dutta, Joux, Rajasree and Węgrzycki is acknowledged. The public seminar announces algorithms in additional restricted and average-case regimes; these announcements do not supply a complete worst-case or technical comparison. No full manuscript was located in the 20 September 2026 public-source check. See the [source evidence and comparison boundary](../audits/concurrent_work_2026.md).

## Proof and evidence boundaries

| Evidence | What it supports |
| --- | --- |
| Main article and Supplementary Information | Conventional proofs of algorithmic claims and interfaces |
| Lean companion | 236 retained component statements in 18 modules from the previous proof; reused and historical roles are distinguished in the crosswalk |
| Exact Python examples | Finite frequency examples and exponent calculations |
| Technical audit notes | Bounded, AI-assisted reviews of arguments and source compatibility |
| Build and release checks | Document/artifact consistency and recorded reproducibility evidence |

The new claw-restriction proof, sparse-residue amplification and updated exponent formulas have not been formalized. Successful witness verification and historical exponent identities do not themselves prove the complete search algorithm's success probability and running time. The [verification guide](VERIFICATION.md) describes the formal boundary explicitly.
