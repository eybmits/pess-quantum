# 25-minute author video outline

Prepared 21 September 2026 for **Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. This is a timed speaking plan with draft narration and board cues, not a recording. A listed author should adapt the language to their own explanation and rehearse against the final submitted PDF.

The [STOC call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) supplies the binding video instructions; the exact upload channel and deadline remain pending. The outline targets 25 minutes, leaving room within the announced range. It follows claims already in the paper. If a rehearsal exposes a missing argument, repair the paper before its freeze; do not use the video as a correction or substitute proof.

Use twelve slides or board frames. Keep the exponent figure readable, give equations time to appear, and pause at each derivation. The time budget includes writing, pointing and short silent reading intervals; this is not a 25-minute verbatim transcript. At rehearsal, cut explanatory repetitions rather than accelerating the equations. If the final paper changes, update the mathematical content here before recording.

| Time | Frame | Purpose |
|---|---|---|
| 00:00–01:30 | 1. Problem and result | State the promise, witness and two guarantees |
| 01:30–03:00 | 2. Prior work and scope | Name comparisons and imported ingredients |
| 03:00–05:00 | 3. The uniform theorem | Define excess and explain the false-promise guarantee |
| 05:00–07:00 | 4. Multiplicity search | Explain the reduction to published claw finding |
| 07:00–10:00 | 5. Sparse-bin lemma | Derive isolation plus size control jointly |
| 10:00–13:00 | 6. One table, many residues | Derive the amplified fixed-table cost |
| 13:00–15:00 | 7. The seventh root | Balance setup and search; explain edge cases |
| 15:00–17:00 | 8. Dense excess and the figure | Explain the two regimes and the guaranteed beta = 1/6 |
| 17:00–20:00 | 9. PESS composition | Derive 2/7 versus 3/11 on the same reduction |
| 20:00–22:00 | 10. Optional 7-SUM branch | Explain the refined exponent and dependency |
| 22:00–24:00 | 11. Contracts and verification | Explain caps, memory and proof-artifact scope |
| 24:00–25:00 | 12. Takeaway | Restate the methodological contribution and limits |

## 1. Problem and result — 00:00–01:30

**Show:** Positive integers `w_1,...,w_n`, total `< 2^n−1`; distinct subsets `A,B` with `w(A)=w(B)`. Beside it, two result boxes: `0.262777368…` with imported 7-SUM, and `3/11` without that ingredient.

**Draft narration:**

“Pigeonhole Equal Subset Sum asks us to find two different subsets with exactly the same sum. The input is a list of positive integers whose total is less than two to the n minus one. There are two to the n subsets but too few possible sum values, so a collision exists. The challenge is to find one without listing all subsets.

“Our strongest bound is exponential with exponent approximately 0.262777368, in both time and space, in the quantum random-access quantum-memory model. This bound combines the new excess algorithm with an imported worst-case 7-SUM algorithm. There is also a simpler route with exponent three elevenths, approximately 0.272727, that does not use 7-SUM.

“The significance is that sparse collision excess becomes usable in the regime that determines the worst-case PESS improvement. We prove that a constant fraction of primes give many small, useful bins, then search those bins with one counting table. Constructing coherent access is included in the bound.”

**Pause:** Point to the separate dependency labels. State that `O*` hides polynomial factors in input bit length, and that exponential memory is allowed.

## 2. Prior work and scope — 01:30–03:00

**Show:** The chain `joint good-bin guarantee → fixed-table residue search → uniform sparse-excess bound → PESS improvement`, with published ingredients in a separate color and source citation keys beside them. Beside the named classical comparison, show `1/3 → 3/11`, an **18.2% reduction in the exponent**, and `2^(3n/11) = (2^(n/3))^(9/11)`.

**Draft narration:**

“The named classical comparison is the two-to-the-n-over-three algorithm of Jin, Williams and Zhang. Three elevenths reduces that exponent by about eighteen percent; this is not an eighteen-percent runtime saving. Their structural reduction and small-excess routine remain ingredients. Allcock, Hamoudi, Joux, Kachigar and Santha already combine modular dynamic programming, collision search and amplitude amplification. The optional refinement uses the 7-SUM result of Chukhin, Kulikov, Levitskii and Mihajlin.

“The advance is a smaller worst-case upper bound in QRAQM, with preprocessing charged; it is not a classical lower-bound separation. Our multiplicity-scale guarantee supports many small useful bins under one fixed prime, yielding an excess-sensitive bound with a fixed budget even for false promises.

“The manuscript also discusses the accepted concurrent FOCS work of Bhati, Dutta, Joux, Rajasree and Węgrzycki. The comparison is limited to the primary statements actually available at our dated literature check.”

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

“To handle arbitrary multiplicities, place repeated values into dyadic frequency classes. Some class carries enough of the excess. We try the polynomially many possible classes, with explicit resource caps on each one. For a correct class we can reason about L values with between h and twice h representations.

“Two interface details matter. All samples retain their original indices, so repeated values are not confused with repeated addresses. Wide signed values are mapped through one shared output hash of range proportional to the square of the list length, followed by exact verification. Independent hashes on the two sides would destroy the equality we are searching for.”

**Pacing:** Do not reproduce the full second-moment expansion. Point to the complete sampling proof in the submitted paper and spend the remaining time illustrating one colored group.

## 5. Sparse-bin lemma — 07:00–10:00

**Write:** `L` values, frequencies in `[h,2h)`, prime scale `4ΓL ≤ P ≤ N/h`. For a fixed selected value v:

\[
\Pr[\text{another selected value shares its residue}]\le1/4,
\]
\[
\mathbb E[\text{size of v's bin}]\le(\Gamma+2)N/P,
\quad
\Pr[\text{bin size}>4(\Gamma+2)N/P]\le1/4.
\]

Then `E[J] ≥ L/2`, `0 ≤ J ≤ L`, hence `Pr[J ≥ L/4] ≥ 1/3`.

**Draft narration:**

“Allcock and coauthors already identify this obstruction and use variable-time amplification for Shifted-Sums: useful bins can be rare, so average-size estimates may fail on every useful bin. Here their probability is on the scale L over P. We need a joint guarantee at each multiplicity scale to support one fixed table and an excess-sensitive budget.

“We instead control size at the residue of a selected repeated value, jointly with its isolation. A nonzero difference has only a bounded number of prime divisors in the scale-P interval, giving collision probability at most Gamma over P. Gamma is polynomial in input bit length.

“Fix one of the L selected values. A union bound says that it shares its residue with another selected value with probability at most one quarter, once P is large enough. Separately, its expected containing-bin size is at most a constant, including Gamma, times N over P. Markov’s inequality makes its oversize probability at most one quarter.

“We do not assume these events are independent. Subtracting their two failure probabilities shows that each selected value is both isolated and in a small bin with probability at least one half.

“Let J count the values satisfying both conditions for the sampled prime. Its expectation is at least L over two and it never exceeds L. A simple bounded-variable estimate then gives probability at least one third of seeing at least L over four good values. Their bins are distinct because we required isolation among the selected values.

“Thus a constant fraction of primes support order L distinct bins that are both small and useful. This multiplicity-scale guarantee makes keeping one table fixed productive even when useful residues form a very small fraction of all residues.”

**Derive on board:** If q is the probability of `J ≥ L/4`, then `E[J] ≤ qL+(1−q)L/4`; combine with `E[J]≥L/2` to obtain `q≥1/3`. Reserve about 35 seconds for this calculation.

## 6. One table, many residues — 10:00–13:00

**Show:** A large stationary box “prime p + counting table”; a smaller loop “residue, seeds, capped bin search, exact verification, inverse”. Above it, compare `(P+C)/√q` with `P+C/√q` as a schematic fixed-cost example. These expressions neither describe AHJKS’s actual variable-time analysis nor give a lower bound on prior approaches.

\[
C_{i,a}=C_{i-1,a}+C_{i-1,(a-w_i)\bmod p},
\quad
T_h=O^*((N/(Ph))^{2/3}).
\]

\[
O^*\left(P+\sqrt{P/L}\,T_h\right).
\]

**Draft narration:**

“The counting table records the number of subsets of each prefix in each residue. It has polynomially many bits per entry and order P entries up to polynomial factors. Constructing and loading it costs order P in our notation. Given a rank in a residue bin, the recurrence lets us unrank the corresponding subset coherently and evaluate its exact signed sum.

“For one fixed prime, prepare a residue in superposition and inspect its bin size. Reject bins that are too large or too small to meet the current scale. On the remaining bins, run the capped multiplicity search and verify its output. Pad all branches to a common duration. Random seeds that vary with the trial are included in the reversible trial, together with its failure flags.

“On a good prime, a fraction proportional to L over P of the residues lead to a useful bin. Each such bin has size order N over P and contains an h-group, so its collision-search cost is order N over P h, raised to the two thirds.

“AHJKS’s Algorithm 4 is for Shifted-Sums; its variable-time amplified branch includes table construction. The fixed-cost comparison on the slide only illustrates setup accounting. Our multiplicity-scale guarantee supports residue amplification with one unchanged table and a fixed budget even for false excess promises. Amplification contributes the square root of P over L; its trial and inverse preserve the table. We pay P once plus the amplified search term.

“We use a bounded schedule based on a supplied success lower bound; the actual success probability need not be known. A bad prime or an incorrect scale still receives only the prescribed number of iterations.”

**Pacing:** Spend the final 40 seconds tracing which registers are restored and pointing separately to the setup term and amplification factor. Avoid suggesting that loading a new table inside every trial would have the same cost.

## 7. The seventh root — 13:00–15:00

**Write step by step:**

\[
P+\frac{N^{2/3}}{L^{1/2}h^{2/3}P^{1/6}},
\qquad
P\asymp\left(\frac{N^4}{L^3h^4}\right)^{1/7}.
\]

With `Lh ≥ d`, this is at most `O*((N⁴/d³)^(1/7))`.

**Draft narration:**

“The new exponent comes from balancing the one-time table construction against residue search. Multiplying the balance by P to the one sixth gives P to the seven sixths. Raising to the sixth power gives the seventh root displayed here.

“At the useful dyadic scale, L h is at least d, where d is Delta divided by a polynomial factor. Thus L cubed times h to the fourth is at least d cubed times h. Dropping that final helpful factor gives the sparse bound N to the fourth over d cubed, all to the one seventh.

“The formal proof also checks the allowed interval for P. We enlarge the chosen scale by a polynomial factor to ensure selected values isolate. If the resulting prime scale would exceed N over h, we use a whole-list single-group search instead, which is already within the same budget. There is no assumption that an infeasible optimizer can be used.

“Every frequency scale is scheduled from the supplied parameters, including wrong scales. Polynomially many sequential trials and repetitions alter only the factors hidden by O-star.”

**Pacing:** Use at least 30 seconds to perform the balancing algebra visibly rather than displaying only its answer.

## 8. Dense excess and the figure — 15:00–17:00

**Show:** The paper’s actual vector exponent figure, including the faint single-bin curve, the branch change at `beta=2/5`, and the marked basic PESS lower-bound parameter `beta=1/6`.

**Draft narration:**

“For dense excess, a single random bin retains enough of the selected multiplicity groups. A joint bound again controls both available collisions and total bin size. Balancing table construction and within-bin search gives the fourth-root term. Combining the dense and sparse schedules gives the maximum in our theorem.

“To read the figure, write Delta as N to the beta and N as two to the m. The vertical axis is an exponent per reduced coordinate m. The two pieces are four minus three beta over seven in the sparse regime, and two minus beta over four in the dense regime. They meet at beta two fifths.

“The faint curve is our intermediate single-bin construction: it agrees in the dense regime and is worse in the sparse regime. Basic PESS supplies only an excess lower bound at beta one sixth; actual excess can be larger. The cited classical fast-excess theorem requires a square-root lower bound. Our sparse guarantee therefore applies in the regime that actually determines the improved worst-case bound, outside that theorem’s stated range.

“The optional generic signed-ESS routine gives another available horizontal bound. Choosing that routine is a separate algorithmic branch. At the endpoint beta one, the figure denotes a limiting rate; the theorem does not require the impossible literal excess promise F at least N.”

**Check:** Do not compare the plotted ordinate directly to `3/11` without converting from reduced m to original n.

## 9. PESS composition and the internal comparison — 17:00–20:00

**Write:** For a correct original-excess guess `F≈2^k`, structural reduction gives `N'=O(2^k)` and `d=Ω*(2^(2k−n))`.

| Route | Reduced-call cost, up to polynomial factors |
|---|---|
| Single bin | `max{2^(n/4), 2^(2(n−k)/3)}` |
| Fixed-table residues | `max{2^(n/4), 2^((3n−2k)/7)}` |
| Small-excess branch | `2^(k/2)` |

**Draft narration:**

“Now keep the classical structural reduction fixed and compare just the two excess algorithms. If the original excess is around two to the k, the reduction supplies short signed lists with the size and excess bounds shown here. Substitute those quantities into the intermediate single-bin bound. Its two terms become two to the n over four and two to the two n minus two k over three.

“The improved sparse theorem instead gives the same n-over-four term and two to the three n minus two k over seven. Meanwhile the classical small-excess branch costs two to the k over two and handles smaller k.

“For the single-bin construction, equating k over two with two n minus two k over three gives k equal to four n over seven and final exponent two sevenths. For the new schedule, equating k over two with three n minus two k over seven gives k equal to six n over eleven and exponent three elevenths. The n-over-four floor is below both intersections.

“This comparison holds the other ingredients fixed. It shows exactly what the sparse-bin schedule contributes: one seventy-seventh in the original-input exponent. It is an achieved internal baseline, not a claim that every conceivable single-bin algorithm must stop at two sevenths.

“At the new crossing, the reduced dimension is approximately six n over eleven, while the guaranteed excess lower bound has exponent n over eleven. Their ratio is one sixth, explaining the marked point; actual excess may be larger.”

**Board derivation:** Reserve one minute for the two linear equations and the ratio `[(2k−n)/k] = 1/6`. Say explicitly that all output witnesses are checked and lifted through the structural reduction.

## 10. Optional 7-SUM branch — 20:00–22:00

**Show:** A separate branch, `signed ESS exponent a → c(a)=3a/(2+7a)`, with `a=2 log₂(3)/7`.

**Draft narration:**

“The final refinement replaces the small-excess branch by a generic signed equal-subset-sum algorithm on the reduced lists. Any fixed-budget algorithm of exponent a in the stated interval gives the transfer formula three a over two plus seven a.

“To instantiate it, fix a nonzero ternary coefficient as a pivot and divide the remaining coordinates into seven blocks. Enumerate the labeled ternary sums in each block. The pivot rules out the all-zero relation. The imported indexed-list 7-SUM theorem searches for one entry from each list meeting the target, in time nearly quadratic in list length. This yields signed ESS time three to the two m over seven.

“The wrapper matters: list entries carry reconstruction labels, repetitions and padding preserve valid choices, and all construction and loading costs are charged. Wide signed inputs are reduced to the imported theorem’s bounded-word interface with an explicitly budgeted random-prime step and exact final verification.

“Substituting a equal to two log base two of three over seven into the transfer formula gives approximately 0.262777368. This is the strongest bound in the paper. Its dependence on the imported worst-case 7-SUM result is explicit; the three-elevenths theorem stands without it.”

**Pacing:** Show the symbolic substitution and let the audience read the resulting exponent. Do not imply that the imported 7-SUM algorithm is newly proved here.

## 11. Contracts and verification — 22:00–24:00

**Show:** Three boxes: conventional mathematical proof; imported published interfaces; scoped Lean companion. Under all three, put “exact witness verification; charged time and memory”.

**Draft narration:**

“The resource model is quantum random-access quantum memory. Time includes gates and coherent memory accesses. Space includes loaded classical tables, workspace and all stored bits and qubits. These are asymptotic algorithmic guarantees with potentially exponential memory, not a claim about near-term hardware.

“The construction has fixed clocks for rejection sampling, residue trials, claw calls and amplification. It charges all randomness used by a coherent trial. Invalid guesses can reduce success but cannot increase the scheduled budget. Every reported result is checked using the original integer weights, so accidental hash or modular equalities do not become false witnesses.

“The separate reproducibility package contains exact finite examples, reproduction tooling, and a Lean companion. The Lean results cover explicitly inventoried finite combinatorial, probabilistic and composition statements. For example, the companion checks the finite joint-good-bin counting argument and actual recursive capped-sampling laws. It does not formalize the complete quantum circuit semantics, the imported algorithms, or the entire asymptotic PESS theorem.

“The source-interface audits were AI-assisted and are described that way. Kernel-checked components and successful local builds support the parts they actually check; they do not substitute for independent human review of the full argument.”

**Before recording:** Match any displayed theorem count or build status to the final release evidence; omit counts if they distract. No independent human review should be claimed unless it was actually obtained.

## 12. Takeaway — 24:00–25:00

**Show:** The fixed-table cost formula once more, then the two PESS exponents and their dependency labels.

**Draft narration:**

“The contribution makes sparse collision excess algorithmically useful while charging for coherent access. A joint isolation-and-size guarantee puts many useful small bins under a constant fraction of primes. One table then supports amplified residue search, changing the setup–search tradeoff and producing the seventh-root term.

“The essential application supplies reduced excess only at lower-bound parameter beta one sixth. The new schedule improves our internal PESS comparison from two sevenths to three elevenths, independently improving the named classical one-third upper bound. A separately attributed 7-SUM ingredient sharpens the exponent to approximately 0.262777368.

“The full proofs, exact imported interfaces, resource assumptions and the limited scope of the formal companion are in the submitted paper and its source package.”

**End:** Leave the final formula and dependency labels visible for a few seconds. Stop near 25:00; do not add new claims after the closing frame.
