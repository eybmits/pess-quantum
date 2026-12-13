# A deterministic classical algorithm for random legal PESS inputs

[Follow-up research](../README.md) · [Lean statement](lean/EndToEnd.lean) · [Algorithm](lean/Solver.lean) · [Kernel replay report](verification.json)

For each $n\ge 2$, draw one **ordered** list uniformly from

$$
\mathcal A_n=\left\{(a_1,\ldots,a_n)\in\mathbb Z_{>0}^n \ \middle|\ \sum_{i=1}^{n}a_i\le 2^n-2\right\}.
$$

Each legal list has the same probability. The coordinates are dependent, and equal weights at different positions remain distinct inputs to the subset search.

## Result

A deterministic algorithm finds two disjoint, distinct subsets of positions with equal sums in $O^\ast(2^{0.1998n})$ work and ordinary storage, with success probability tending to one over $\mathcal A_n$.

| Guarantee | Quantifier |
| --- | --- |
| Correctness | For every legal input, the algorithm either reports failure or returns a valid pair on that same input. |
| Success | The fraction of lists in $\mathcal A_n$ on which the algorithm succeeds tends to one as $n$ tends to infinity. |
| Work and storage | One constant $C>0$ bounds both counters by $C(n+1)^{303}2^{0.1998n}$ on every legal input, including aborted searches. |

Only success is averaged over inputs. This leaves open a worst-case success guarantee and a proof for independent uniform weights. The large constants and polynomial factors make this an asymptotic result.

The [final declaration](lean/EndToEnd.lean) is `PESS.ClassicalBridge.Matrices.Search.theorem_4_4`. The name and references to Appendix F in source comments come from an earlier working draft. This result is independent of the [submission](https://github.com/eybmits/pess-quantum/tree/c69018e5231c40ea01b13123ea73519781cae205).

## How the search works

For $n<16$ the algorithm searches directly. Otherwise it reserves six weights for the labels used in the search. Write $m=n-6$ and let $a$ be the first $m$ weights. A nonzero ternary vector $d$ with $a\cdot d=0$ gives the two subsets at once. The $+1$ entries select one subset and the $-1$ entries select the other.

1. **Represent a solution in many ways.** Write $d$ as a sum of sixteen sparse rows with entries in $\{-1,0,1\}$. Split each row into two halves. Generate the allowed halves and match their weights modulo a prime power.
2. **Join lists in a binary tree.** At each level, combine sibling blocks whose weights add to the required residue. Tests on the empirical entropy of two-row and four-row blocks keep the lists small. A binary trie retains every matching representation, even when keys repeat.
3. **Check the exact sum.** At the root, match opposite integer weights and accept only a nonzero ternary total. This last test yields an exact equality on the input. If a join exceeds its cap, the algorithm reports failure. The cap counts candidate pairs before filtering.
4. **Get the labels from the input.** The residue labels at each of the four levels must sum to zero. This leaves $15+7+3+1=26$ free labels. Mixed-radix decoding of the final six weights supplies them deterministically.

[Small inputs and reduction](lean/AllLengths.lean) · [Label decoding](lean/DecodeCost.lean) · [Sparse generation](lean/SparseGenerate.lean) · [Indexed joins](lean/IndexedTree.lean)

## Why solutions survive

Many representations can share the same residue labels. Counting the expected number of survivors alone could hide a search that usually fails and occasionally finds a huge number of matches. The proof controls this dependence through a second moment.

**Before filtering.** Weight the representations so their sum has the law of the difference of two independent uniform subsets. Concentration of subset sums then supplies a lower bound on solution mass for most legal lists. The proof bounds the mass lost to the sparsity and entropy tests and the probability that any join exceeds its cap.

[Solution mass](lean/Mass.lean) · [Entropy estimates](lean/PopulationRates.lean) · [Discarded mass](lean/TypicalWaste.lean) · [Overflows](lean/Overflow.lean)

**Shared labels.** Expand the variance over pairs of representations. For full-rank pairs, translate the weights while preserving both exact equalities and varying the residues. This cancels the leading contribution up to a boundary error. For lower-rank pairs, fewer independent residue tests survive, but the missing equations also constrain the representations. The entropy count pays for this loss in all 539 exceptional rank profiles. When the total signed word is already fixed, a conditional entropy bound supplies the remaining margin.

[Pair expansion](lean/PairExpansion.lean) · [Translations](lean/Translate.lean) · [Boundary loss](lean/Boundary.lean) · [Rank analysis](lean/RankProduct.lean) · [Second moment](lean/PairEstimate.lean)

**Deterministic labels.** Inside a full rectangular box of input lists, the decoded labels are uniform and independent of the search weights. The fraction affected by boxes crossing the total-sum boundary vanishes. This transfers the estimate to the uniform law on $\mathcal A_n$.

[Uniform labels](lean/Seed.lean) · [Transfer to legal lists](lean/Transfer.lean) · [Success theorem](lean/Success.lean)

The [sparse-list note, ``7C–7H](../notes/sparse-lists/targets.pdf) gives the underlying calculations. It also discusses other distributions and quantum algorithms. The Lean theorem here covers only the ordered legal distribution above.

## What the counters measure

[Setup](lean/Setup.lean) treats four fixed primes as program constants and charges the search for the required powers. [Work accounting](lean/IndexedCost.lean) covers generation, index paths, keys, scans, matches and filter calls. [Storage accounting](lean/IndexedSpace.lean) charges allocations cumulatively, including failed branches. This upper-bounds peak live storage even without recycling.

The formal units are integer operations and indexed record cells. [Arithmetic widths](lean/SetupRange.lean) are polynomially bounded. Each record contains at most sixteen rows or a bounded number of keys, indices and links. Implementing these units with ordinary words costs polynomial factors, which $O^\ast$ suppresses. The theorem concerns the counted algorithm. It gives no benchmark for Lean's runtime or a particular machine.

## Reproduce the proof

Use a repository checkout, Python 3.9 or later, Git, Lean 4.35.0 and the [pinned mathlib setup](../../README.md#reproduce-the-main-check). Set `MATHLIB` to the absolute path of the built checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, run

```sh
python3 research/classical/lean/check.py --mathlib "$MATHLIB" \
  --jobs 2 --replay-closure --report /tmp/pess-classical-verification.json
```

The [checker](lean/check.py) compiles the modules in a fresh temporary directory, audits the named declarations, then uses the shared [kernel replay driver](../../supplement/lean_without_qracm/KernelReplayClosure.lean). Use `--jobs 1` to reduce peak memory. The [recorded run](verification.json) replayed **3,058 declarations in 88 modules** and audited **422 declarations**. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Two independent Python checks run afterward. [rates.py](lean/rates.py) uses rational bounds and enumerates the rank profiles. [trials.py](lean/trials.py) compares small joins with direct enumeration. The Lean proof uses neither script as a premise.
