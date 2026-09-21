# 25-minute author video outline

Prepared 21 September 2026 for **A Faster Quantum Algorithm for Pigeonhole Equal Subset Sum**. This is a timed speaking plan with draft narration and board cues, not a recording. A listed author should adapt the language to their own explanation and rehearse against the final submitted PDF.

The [STOC call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) supplies the binding video instructions; the exact upload channel and deadline remain pending. The outline targets 25 minutes, leaving room within the announced range. It follows claims already in the paper. If a rehearsal exposes a missing argument, repair the paper before its freeze; do not use the video as a correction or substitute proof.

Use twelve slides or board frames. Keep the exponent formulas readable, give equations time to appear, and pause at each derivation. The time budget includes writing, pointing and short silent reading intervals; this is not a 25-minute verbatim transcript. At rehearsal, cut explanatory repetitions rather than accelerating the equations. If the final paper changes, update the mathematical content here before recording.

| Time | Frame | Purpose |
|---|---|---|
| 00:00–01:30 | 1. Problem and result | State the promise, witness and 3/11 guarantee |
| 01:30–03:00 | 2. Prior work and scope | Name comparisons and imported ingredients |
| 03:00–05:00 | 3. The uniform theorem | Define excess and explain the false-promise guarantee |
| 05:00–07:00 | 4. Multiplicity search | Explain the reduction to published claw finding |
| 07:00–10:00 | 5. Many useful bins | Control load and concentration; discard and count |
| 10:00–13:00 | 6. One table, one residue trial | Derive the common padded trial and success bound |
| 13:00–15:00 | 7. One global budget | Choose dyadic `P`; handle very high multiplicities |
| 15:00–17:00 | 8. One search across all scales | Explain the bound's envelope and reduced beta = 1/6 |
| 17:00–20:00 | 9. PESS composition | Derive 3/11; locate the single-bin comparison in its appendix |
| 20:00–22:00 | 10. Excess spectrum | Explain the direct consequences of the uniform theorem |
| 22:00–24:00 | 11. Contracts and verification | Explain caps, memory and proof-artifact scope |
| 24:00–25:00 | 12. Takeaway | Restate the methodological contribution and limits |

## 1. Problem and result — 00:00–01:30

**Show:** Positive integers `w_1,...,w_n`, total `< 2^n−1`; distinct subsets `A,B` with `w(A)=w(B)`. Beside it, one result box: `O*(2^(3n/11))` time and space, with success at least `2/3` on every promised input.

**Draft narration:**

“Pigeonhole Equal Subset Sum asks us to find two different subsets with exactly the same sum. The input is a list of positive integers whose total is less than two to the n minus one. There are two to the n subsets but too few possible sum values, so a collision exists. The challenge is to find one without listing all subsets.

“We give an algorithm with exponent three elevenths, approximately 0.272727, in both time and space. It uses the quantum random-access quantum-memory model, the standard access model of the cited subset-sum and claw-search algorithms. Gates, coherent accesses, loading and storage are included in our resource bounds.

“There is a concrete obstacle: the bins that contain collisions can be too large to search cheaply. We prove a joint guarantee giving enough bins that are both useful and small, then search them while retaining one counting table. This yields a uniform theorem reaching the sparse regime needed by the reduction and a smaller worst-case PESS exponent. Constructing coherent access is included in the bound.”

**Pause:** Point to the time, space and success guarantees. State that `O*` hides polynomial factors in input bit length, and that exponential memory is allowed.

## 2. Prior work and scope — 01:30–03:00

**Show:** The chain `multiplicity scale → many useful bins → one fixed-table search → uniform excess bound → PESS improvement`, with imported ingredients in a separate color and source citation keys beside them. Beside the named classical comparison, show `1/3 → 3/11`, an **18.2% reduction in the exponent**, and `2^(3n/11) = (2^(n/3))^(9/11)`.

**Draft narration:**

“The named classical comparison is the two-to-the-n-over-three algorithm of Jin, Williams and Zhang. Three elevenths reduces that exponent by about eighteen percent; this is not an eighteen-percent runtime saving. Their structural reduction and small-excess routine remain ingredients. Allcock, Hamoudi, Joux, Klingelhöfer and Santha already combine modular dynamic programming, collision search and amplitude amplification.

“The advance is a smaller worst-case upper bound in QRAQM, with preprocessing charged; it is not a classical lower-bound separation. One binning estimate controls both the sizes of useful bins and how many are available. It supports the same search schedule at every excess scale, with a fixed budget even for false promises.

“The manuscript also discusses the accepted concurrent FOCS work of Bhati, Dutta, Joux, Rajasree and Węgrzycki. The inspected announcements describe a deterministic classical dense-regime algorithm and an average-case algorithm; they state no quantum result. Our quantum theorem covers every input satisfying the PESS promise. The complete theorem and technique comparison awaits a full manuscript, which was not located in our dated public-source check.”

**Before recording:** Update that last sentence and the comparison slide if a full concurrent manuscript becomes available; do not recite an obsolete availability qualification.

## 3. The uniform theorem — 03:00–05:00

**Write slowly:**

\[
N=2^m,\qquad f_t=\#\{A:w(A)=t\},\qquad
F=\sum_t(f_t-1)_+=N-\#\{w(A)\}.
\]

\[
T(N,\Delta)=O^*\!\left(\max\{(N^2/\Delta)^{1/4},
(N^4/\Delta^3)^{1/7}\}\right).
\]

**Draft narration:**

“Here is the reusable theorem, before we specialize to the PESS promise. Take arbitrary signed integer weights on m coordinates and let N be the number of their subsets. If a sum value has f representations, it contributes f minus one to excess. This is different from the number of colliding pairs: a very heavy value creates quadratically many pairs but only linearly much excess.

“Given a lower-bound guess Delta, the algorithm has this prescribed time and space budget. If the actual excess is at least Delta, it returns a collision with probability at least two thirds. If the guess is wrong, it still respects the same budget and returns either an exactly verified witness or failure.

“That last sentence is essential for composition. We will make several excess guesses on several reduced lists. We cannot assume every guess is valid. A success promise can justify probability of finding a witness; it cannot justify an unbounded runtime on the other calls.

“The theorem concerns implicit subset sums with access built from the input weights. It does not assert that an arbitrary collision oracle automatically comes with cheap modular counting or unranking.”

**Board exercise:** A single value of frequency four contributes excess three and six colliding pairs. Use this to make the parameter distinction concrete.

## 4. Multiplicity search — 05:00–07:00

**Show:** A bin with B indexed entries, K disjoint groups of h equal values, and the target cost `O*((B²/(K h²))^(1/3))`. Mark “published single-claw search” separately from “sampling reduction”.

**Draft narration:**

“We first isolate a bin-search statement. Suppose a list contains K disjoint groups, each consisting of h entries with one common value. A short random coloring separates many equal pairs across two sides. Four-wise independent sampling then gives short indexed sample lists that contain a cross-side equality with constant probability at the chosen scale. We apply the published single-claw algorithm to those lists.

“The resulting cost depends on the available multiplicity through K times h squared. This is useful even when the witness groups are highly uneven in the original instance. We never need to know their identities; they are objects in the analysis.

“To handle arbitrary multiplicities, place repeated values into dyadic frequency classes. Some class carries enough of the excess. Set d to the larger of one and Delta over two m, and at scale h supply L equal to the ceiling of d over h. Skip a scale if L h exceeds N. For a correct scale there are at least L distinct values with between h and two h minus one representations. We select those values only in the analysis; the algorithm never identifies them. After a cheap whole-list call handles very high multiplicities, these remaining scales all use the same table-size budget, as we show next.

“Two interface details matter. All samples retain their original indices, so repeated values are not confused with repeated addresses. Wide signed values are mapped through one shared output hash of range proportional to the square of the list length, followed by exact verification. Independent hashes on the two sides would destroy the equality we are searching for.”

**Pacing:** Do not reproduce the full second-moment expansion. Point to the complete sampling proof in the submitted paper and spend the remaining time illustrating one colored group.

## 5. Many useful bins — 07:00–10:00

**Write:** `L` distinct selected values with `h ≤ f_v < 2h`, and an integer prime scale `2 ≤ P ≤ N/h`. Let `Y_a` count selected values in residue `a`, and `B_a` count all indexed subset representations there. Set `G=Γ+1`.

\[
C_p=\sum_aY_aB_a,\qquad M_p=\sum_aY_a^2.
\]
\[
\mathbb EC_p\le(\Gamma+2)LN/P,
\qquad \mathbb EM_p\le L+\Gamma L^2/P.
\]

With probability at least `1/2`, both quantities are at most four times these bounds. On such a prime, retain bins satisfying

\[
B_a\le16(\Gamma+2)N/P,\qquad
Y_a\ge K_0=\max\{1,\lfloor L/(8P)\rfloor\}.
\]

There are at least `min{L,P}/(16G)` retained bins.

**Draft narration:**

“Useful residues can be rare, and an average-size bound over all residues need not control the bins containing collisions. Allcock and coauthors already recognize this obstruction in their Shifted-Sums analysis and give a fixed-target load estimate in the proof of Theorem 4.1. Jin and Wu provide concentration-based bin counting. Our task here is the joint guarantee of enough searchable bins throughout the feasible modulus range.

“Consider two quantities for a sampled prime. The first measures how much bin load is encountered by the selected values: each selected value pays the total size of its containing bin. The second measures how strongly selected values concentrate together: a bin containing Y selected values contributes Y squared.

“The prime-divisor estimate bounds the chance that two distinct values share a residue by Gamma over P. A selected value has fewer than two h representations, and P is at most N over h. These facts give the first expectation bound. Expanding the square of Y gives the second: the diagonal contributes L, and the off-diagonal contributes at most Gamma L squared over P.

“Apply Markov's inequality to each quantity with a factor of four. With probability at least one half, both bounds hold. No independence is assumed.

“Now discard oversized bins. The bound on total encountered load shows that these bins contain at most one quarter of the selected values. Next discard bins with fewer than K-zero selected values. Integer occupancy bounds their total mass by p times the quantity K-zero minus one, at most p L over eight P, hence at most L over four. This also covers K-zero equal to one. At least half the selected values remain in acceptable bins.

“To count those bins, use Cauchy–Schwarz: their number is at least the square of their retained selected mass divided by the sum of squared occupancies. Substituting our bounds gives at least L over sixteen times one plus Gamma L over P, and hence the displayed minimum of L and P over sixteen G.

“This statement covers both many selected values per useful bin and few selected values per useful bin. Each retained bin has controlled size and enough disjoint h-groups. The selected values and these discards describe the proof; the algorithm only tests exact bin sizes.”

**Derive on board:** Reserve about 40 seconds for

\[
\#\text{useful bins}\ge
\frac{(L/2)^2}{4L(1+\Gamma L/P)}
\ge\frac{\min\{L,P\}}{16G}.
\]

Point back to both explicit assumptions, especially the upper multiplicity bound and `P ≤ N/h`.

## 6. One table, one residue trial — 10:00–13:00

**Show:** A stationary box “prime p + counting table”; an inner reversible loop “residue, seeds, capped bin search, exact verification, inverse”. The prime and table remain fixed throughout amplification.

\[
C_{i,a}=C_{i-1,a}+C_{i-1,(a-w_i)\bmod p},
\qquad K_0=\max\{1,\lfloor L/(8P)\rfloor\},
\]
\[
B_{\max}=\min\{N,\lfloor16(\Gamma+2)N/P\rfloor\},
\qquad \rho_0=\frac{\min\{1,L/P\}}{64G}.
\]
\[
T_{\rm trial}=O^*\!\left((B_{\max}^2/(K_0h^2))^{1/3}\right),
\qquad O^*\!\left(P+T_{\rm trial}/\sqrt{\rho_0}\right).
\]

**Draft narration:**

“The counting table records exact subset counts by prefix and residue. Constructing, storing and loading it costs order P up to polynomial factors. Its recurrence also lets us turn a rank in a bin into its subset coherently, evaluate the exact signed sum, and erase the temporary work. The bin is never materialized.

“Prepare a uniform residue and inspect its size B. Reject if B is smaller than K-zero times h, or exceeds the common bin cap. For every other branch, use a list of exactly B-max positions. The real positions come from clean unranking; padding positions receive distinct invalid records. Run multiplicity search with the same supplied K-zero and h. Every branch has the same prescribed clock.

“Each useful bin from the lemma contains at least K-zero disjoint h-groups. The multiplicity routine can be repeated a constant number of times to succeed there with probability at least one half. A good prime has at least the minimum of L and P over sixteen G such bins, among at most two P residues. Therefore the complete residue trial has success probability at least rho-zero, including its internal randomness.

“All color, sampling and shared-hash seeds lie inside that reversible trial. Its success flag requires distinct valid subset masks with exactly equal integer sums. The prime and its counting table remain fixed during amplification; residue preparation and all trial-specific randomness are included inside the amplified trial.

“The bounded amplification interface gives the cost shown here without knowing the actual success probability. The table is built once per prime, outside amplification, and reused across the remaining multiplicity scales. Both the forward trial and its inverse read that same table. A bad prime or wrong multiplicity guess still receives only the prescribed budget.

“The published ingredients remain essential. AHJKS supplies modular access and the claw-search interface; its Shifted-Sums algorithm uses a different variable-time analysis. Our lemma supplies the bin-count and load guarantees used by this common fixed-table schedule.”

**Pacing:** Spend the final 40 seconds following one accepted branch and one rejected branch. Point separately to the table setup, padding, and randomness charged within the trial.

## 7. One global budget — 13:00–15:00

**Write step by step:** Set `d=max{1,Delta/(2m)}` and choose the smallest power of two `P` satisfying

\[
\boxed{N^2\le dP^4,\qquad N^4\le d^3P^7.}
\]
\[
2\le P\le N,\qquad h_0=N/P+1,\qquad
O^*((N/h_0)^{2/3})\le O^*(P^{2/3}).
\]

**Draft narration:**

“Choose the budget before choosing a multiplicity scale. These two inequalities determine one table size for the whole excess algorithm. Find the smallest suitable power of two by exact comparisons. Since N is a power of two, P lies between two and N and N over P is an integer.

“First run capped whole-list multiplicity search with one promised group of size N over P plus one. If any value has that many representations, constant repetition gives a collision with constant probability for at most order P to the two thirds. The prescribed clock is valid even if the promise is false.

“We do not test whether such a value exists. Execute this preliminary call regardless. If high multiplicity is absent, every relevant scale h is at most N over P, which is exactly the admissibility condition needed by the binning lemma.

“Now every prime is sampled from the same interval. Build its counting table once, and try all remaining dyadic scales with that table. The binning argument is needed only for one correct scale; it need not hold for all scales simultaneously.”

**Board derivation:** Explain why `P=N` satisfies both inequalities, why `P=1` fails, and why powers of two ensure that `N/P` is integral. Then point to `h≤N/P` in the binning lemma.

## 8. Two inequalities for every scale — 15:00–17:00

**Write:** With `L=ceil(d/h)`, skip `Lh>N`. The existing fixed-table bound is

\[
T_h(P)=O^*\!\left(P+\max\left\{
\left(\frac{N^2}{PLh^2}\right)^{1/3},
\left(\frac{N^4}{PL^3h^4}\right)^{1/6}
\right\}\right).
\]

Since `Lh≥d` and `h≥1`,

\[
\left(\frac{N^2}{PLh^2}\right)^{1/3}
\le\left(\frac{N^2}{Pd}\right)^{1/3}\le P,
\qquad
\left(\frac{N^4}{PL^3h^4}\right)^{1/6}
\le\left(\frac{N^4}{Pd^3}\right)^{1/6}\le P.
\]

**Draft narration:**

“The whole parameter calculation is now these two inequalities. L times h is at least d; any remaining factor h only helps. The last inequality in each chain is precisely how we chose P. Every scale therefore fits order P time and space. There are at most m scales, run sequentially, so the extra factor is polynomial.

“The smallest dyadic budget is within a factor of two of the maximum of the fourth and seventh roots. Replacing d by Delta changes only a polynomial factor. This gives the uniform excess theorem and the three-elevenths PESS exponent.

“Write Delta as N to the beta. The exponent per reduced coordinate is the maximum of the quantities two minus beta over four and four minus three beta over seven. They cross at beta two fifths. A change in the dominant term does not require a different algorithm.

“The earlier single-bin bound is proved only in the comparison appendix. It agrees with the uniform bound at larger excess and is weaker at smaller excess. The fixed-table method improves the corresponding internal PESS result from two sevenths to three elevenths.

“PESS supplies a guaranteed reduced excess parameter beta one sixth; actual excess may be larger. Jin and Wu's stated fast-excess theorem assumes a square-root lower bound, but their preceding analysis retains an N-over-Delta term. That threshold is not a hardness barrier. Our uniform quantum budget improves the parameter range that determines the PESS bound.”

**Check:** The endpoint beta one denotes a limiting rate, not the impossible literal promise `F ≥ N`. Do not compare an exponent measured per reduced m directly to `3/11` without converting to original n.

## 9. PESS composition — 17:00–20:00

**Write:** For a correct original-excess guess `F≈2^k`, the structural reduction gives `N'=O(2^k)` and a reduced excess lower bound `Ω*(2^(2k−n))`. Show the two complementary outer costs first:

\[
O^*(2^{k/2}),\qquad
O^*\!\left(\max\{2^{n/4},2^{(3n-2k)/7}\}\right).
\]
\[
\frac{k}{2}=\frac{3n-2k}{7}
\quad\Longrightarrow\quad k=\frac{6n}{11},
\qquad T=O^*(2^{3n/11}).
\]

**Draft narration:**

“The structural reduction supplies smaller signed instances whose dimension and excess depend on the guess k. Our excess bound becomes cheaper as k increases, while the complementary small-excess algorithm becomes more expensive. Their intersection determines the final exponent.

“For the correct guess, Jin, Williams and Zhang's reduction gives a reduced list of at most k plus one coordinates with the displayed excess lower bound. Substituting those parameters into our theorem yields the maximum of two to the n over four and two to the three n minus two k over seven. The complementary small-excess routine costs two to the k over two.

“Equating the increasing term with the decreasing term gives k equal to six n over eleven, and hence exponent three elevenths. The n-over-four floor lies below that crossing. The outer algorithm therefore uses the small-excess routine for smaller k and the reduction followed by our uniform excess routine for larger k. These two complementary outer routines remain; the inner excess algorithm has one schedule.

“The formal proof checks the parameter range of the small-excess routine, handles integer rounding and small inputs, and puts a prescribed clock on every guess. The structural enumeration has a polynomial cap even for an incorrect guess. A returned reduced witness is lifted using the stored reduction data, then checked against the original weights. In particular, the diagonal reduction list does not receive an artificial zero coordinate.

“For comparison, the appendix derives the older single-bin bound on the same reduction. Its intersection gives two sevenths. Keeping that calculation there identifies the contribution of residue amplification without putting a second excess proof into the main route. It is an achieved internal comparison, not a universal limit on single-bin algorithms.

“At our crossing, the reduced dimension is about six n over eleven and its guaranteed excess lower bound has exponent n over eleven. Their ratio is one sixth. That explains the relevance of controlling useful bins when excess is small.”

**Board derivation:** Reserve one minute for the displayed crossing and `[(2k−n)/k]=1/6`. Point to the appendix reference for the `2/7` comparison; do not reconstruct its different search schedule here.

## 10. Excess spectrum — 20:00–22:00

**Write:** For `0≤β<1` and a supplied `1≤Δ≤F` with `Δ≥2^(βm)`,

\[
T=O^*(2^{m g(\beta)}),\qquad
g(\beta)=\max\{(2-\beta)/4,(4-3\beta)/7\}.
\]

**Draft narration:**

“The uniform theorem has direct uses beyond the PESS composition. Suppose we are given a lower bound on collision excess for any signed integer input. Write that lower bound as two to the beta m. Substitution gives the maximum of these two affine exponents.

“They meet at beta two fifths, with exponent two fifths. Below that point the seventh-root term controls the bound; above it the fourth-root term controls the bound. This change is in the cost analysis. It does not require a different search procedure.

“For example, a supplied square-root excess lower bound gives exponent three eighths per input coordinate. A linear-in-N excess lower bound gives fourth-root time and space. Linear excess means a constant fraction of N; it does not mean the impossible promise that excess is at least N.

“These rates use m, the number of coordinates of the signed input. In the PESS application, m belongs to a reduced instance. The guaranteed excess rate there is one sixth, and converting its cost back to the original n gives three elevenths, as we just derived.

“Every use retains the same contract: preparation and coherent access are charged; the supplied budget is respected even when the excess guess is false; and every returned pair is checked against the original integer sums.”

**Board derivation:** Substitute `β=1/2` to obtain `max{3/8,5/14}=3/8`, then substitute `Δ=cN` for a fixed positive `c` to obtain `max{O(N^(1/4)),O(N^(1/7))}=O(N^(1/4))`. Keep the `m` and `n` labels visible.

## 11. Contracts and verification — 22:00–24:00

**Show:** Three boxes: conventional mathematical proof; imported source interfaces; scoped Lean companion. Under all three, put “exact witness verification; charged time and memory”.

**Optional board detail:** A complete prime attempt succeeds with probability at least `(3/4)(1/2)(3/16)=9/128≥1/16`. Thus `128q` attempts have ideal failure at most `exp(−8q)≤2^(−q)≤η/4`. The high-multiplicity preliminary call uses `(N,1,N/P+1)`; its prescribed repetitions give the same error target. Allocate output-probability error at most `η/4` across the full predetermined circuit; per-gate operator error at most `η/(8H)` suffices for an `H`-operation circuit.

**Draft narration:**

“QRAQM is the standard random-access model used by the cited subset-sum and claw-search algorithms; Allcock and coauthors state it in Section 2.2. Time includes gates and coherent memory accesses; space includes loaded tables, workspace and stored bits and qubits. Loading and initialization are charged. These asymptotic guarantees permit exponential memory.

“A capped prime sampler succeeds with probability at least three quarters; at least half the resulting primes satisfy our lemma; bounded amplification succeeds with probability at least three sixteenths on those primes. Their product exceeds one sixteenth. Prescribed repetitions and a total gate-precision allocation give the error bound.

“Invalid guesses cannot increase the scheduled budget. Checking every output against the original weights prevents false witnesses from hash or modular equalities. Trial randomness, inverses and controls are included in the time and precision budgets.

“The Lean companion checks its inventoried statements, including prior finite combinatorial arguments, exponent calculations and capped-sampling laws. The replacement many-useful-bins lemma and unified schedule are not covered. Prior isolation-based results remain historical checked components; their verification does not transfer to this replacement. Complete quantum circuit semantics, imported algorithms and the asymptotic PESS theorem also remain outside its scope.

“The source-interface audits were AI-assisted and are described that way. Kernel-checked components and successful local builds support the parts they actually check; they do not substitute for independent human review of the full argument.”

**Before recording:** Match any displayed theorem count or build status to the final release evidence; omit counts if they distract. No independent human review should be claimed unless it was actually obtained.

## 12. Takeaway — 24:00–25:00

**Show:** The fixed-table cost formula once more, then `uniform excess bound → O*(2^(3n/11))` PESS time and space.

**Draft narration:**

“The method resolves the joint requirement of finding collision-rich bins that remain small enough to search. Its guarantee lets us retain a paid counting table during residue search. Ordinary amplitude amplification and modular unranking are established ingredients; the contribution is the joint guarantee and the uniform, fully costed algorithm it enables.

“The uniform theorem reaches the reduced excess lower-bound parameter beta one sixth and respects its clock even on false promises. Those are the properties the structural reduction needs. Keeping that reduction fixed, our internal comparison improves from two sevenths to three elevenths; the final worst-case guarantee also improves the named classical one-third upper bound.

“The full proofs, exact imported interfaces, resource assumptions and the limited scope of the formal companion are in the submitted paper and its source package.”

**End:** Leave the final formula and resource model visible for a few seconds. Stop near 25:00; do not add new claims after the closing frame.
