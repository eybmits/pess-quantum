# Concurrent PESS work: source and comparison audit

Public-source check refreshed 21 September 2026, Europe/Berlin. No authors were contacted.
The attached review was treated as material to verify, not as evidence
for mathematical claims.

**Result:** acceptance and announced dense/average-case bounds are confirmed.
A full manuscript was not located. Consequently, the full theorem and
technique comparison remains unresolved; this audit does not certify
priority, non-overlap, or superiority over all results in that paper.

## Primary sources and what they establish

| Source | Evidence obtained | Limit |
|---|---|---|
| [Official FOCS 2026 accepted-papers list](https://focs.computer.org/2026/accepted-papers/) | *Pigeonhole Equal Subset Sum: Subexponential Algorithm, Tight Lower Bounds, and Average-Case Analysis*, by Deepak Bhati, Pranjal Dutta, Antoine Joux, Mahesh Sreekumar Rajasree and Karol Węgrzycki | Acceptance metadata; no linked theorem statement or manuscript |
| [Dutta's publications](https://sites.google.com/view/pduttashomepage/publications) | The same accepted paper is entry P26 | Fresh HTML inspection confirms that its `[pdf]` text is a plain `span`, not a download link |
| [Rajasree's publications](https://mahe94.github.io/publications/) | The same paper is entry `bhati2026AvgPHES` | Fresh HTML inspection confirms an empty links container for that entry |
| [NTU seminar, 24 August 2026](https://www.ntu.edu.sg/computing/news-events/events/detail/2026/08/24/default-calendar/finding-equal-subset-sums-in-the-pigeonhole-regime-by-prof-pranjal-dutta) | Positive inputs individually bounded by M, total sum below 2^n−1; deterministic poly(n) M^{o(1)} time for M=2^{o(n)} | Abstract-level statement; no theorem numbers, complete quantifiers, space bound, or formal access model |
| [IIT Delhi seminar, 5 August 2026](https://homecse.iitd.ac.in/event/finding-equal-subset-sums-in-the-pigeonhole-regime-by-dr-pranjal-dutta/) | Corroborates the dense algorithm and announces average-case poly(n) M^{1/4} time plus a conditional lattice lower bound; attributes the talk to joint work accepted at FOCS 2026 | Does not identify the average-case distribution, success probability, expectation/tail convention, lattice hypothesis, or approximation parameters |
| [Ulm seminar, 22 June 2026](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui2/nachrichten-kalender/dokumente/Ank.-Dutta-4.pdf) | Describes the same broad research programme, explicitly based on **two submitted papers** | Cannot assign every talk technique or result to the FOCS paper from this source alone |

Both author publication pages also list the distinct *Weak Pigeonhole
Equal-Sums made Simpler and Faster*, by the same five authors, as submitted.
The FOCS entry and this separate work must not be conflated. The talks
mention birthday sampling, Karmarkar–Karp differencing, block merging and
modular pruning, but they do not supply the proofs needed to compare these
techniques with fixed-table residue amplification.

## Classical and quantum scope

The refreshed NTU and IIT Delhi announcements explicitly describe the dense
algorithm as deterministic. This and the described block-merging/pruning
methods support its conventional classical-algorithm interpretation. The
average-case runtime is stated without a formal computational model. Neither
announcement states a quantum algorithm. These sources therefore support a
clear contrast between the announced dense/average-case guarantees and our
quantum worst-case theorem. They do not prove that the complete FOCS paper has
no quantum result or technical overlap: a full manuscript is still not located.
Classical work on the same problem remains relevant prior and concurrent work.
The active paper now contains only the 3/11 PESS endpoint; the earlier 7-SUM
comparison row has been retired with that optional extension.

## Comparison at the level presently supported

Here M means an upper bound on **one positive input weight**, not the
number N=2^n of subset representations. The following rows distinguish
announcements from the actual statements of our manuscript.

| Result | Input and quantifiers | Time and model | Does it imply our guarantees? |
|---|---|---|---|
| Announced dense algorithm | Ordinary positive-weight PESS, with the additional asymptotic restriction M=2^{o(n)}; described as deterministic | poly(n) M^{o(1)} time. Formal bit/RAM/access model and space bound not specified by the abstracts | The announced time is stronger than our fixed exponential-in-n PESS bound on this regime. The restriction excludes some ordinary PESS inputs, so the announcement alone does not imply our unrestricted theorem |
| Announced average-case algorithm | Positive-weight PESS context; distribution, dependence between weights, conditioning on the PESS promise, and success quantifiers unspecified | poly(n) M^{1/4} time. Worst-case versus expected running time and memory/access assumptions unspecified | A guarantee on random inputs alone cannot establish our per-input success and budget guarantees. No reduction from arbitrary promised inputs is given in the checked sources |
| Our basic PESS theorem (`thm:main`) | Every positive input with sum <2^n−1; success probability at least 2/3 | O*(2^{3n/11}) time **and space**, with gates and coherent memory accesses counted in QRAQM | Covers the entire stated promise; no claim that this is the best bound on the concurrent dense or average-case regimes |
| Our uniform excess theorem (`thm:ess`) | Arbitrary signed m-weight lists, N=2^m; success at least 2/3 when collision excess F≥Δ; fixed budget and only verified output/failure even when the guess is false | O*(max{(N²/Δ)^{1/4}, (N⁴/Δ³)^{1/7}}) time and space, including construction and use of implicit-list access | The checked announcements state no corresponding excess-parameter or false-promise interface. Whether the full paper implies one is unassessed |

The strict promise distinction is elementary, not a hardness argument:
for n≥4 the list `(2^{n−2},1,…,1)` satisfies the ordinary PESS sum promise
and has an exponentially large maximum weight. Thus that promise does
not imply M=2^{o(n)}. Conversely, the announced average-case exponent
1/4 must not be compared directly with 3/11 without matching input
quantifiers and parameter meanings. Nor does a conditional lattice lower
bound, without its hypothesis and target computational model, establish
a lower bound against classical computation that separates our quantum
algorithm.

## Search coverage and access limits

The fresh search used exact titles, title fragments, author combinations,
PDF and slides queries, and domain-restricted searches of arXiv, ePrint,
CISPA, MPI, HAL and IEEE. The routes inspected were:

- Dutta's and Rajasree's publication pages above, including the relevant
  HTML link containers. Neither contained a manuscript link for this entry.
- [Bhati's CISPA profile](https://cispa.de/en/people/c01debh) and
  [publication listing](https://profiles.cispa.de/c01debh/publications),
  [Joux's CISPA profile](https://cispa.de/en/people/c01anjo) and
  [publication listing](https://profiles.cispa.de/c01anjo/publications),
  and his [older IMJ publications page](https://webusers.imj-prg.fr/~antoine.joux/publications.php).
  No matching new manuscript link was found on these inspected pages.
- [Węgrzycki's MPI profile](https://people.mpi-inf.mpg.de/~kwegrzyc/),
  which redirects to the institutional profile, and the
  [MPI algorithms group's current-year publication list](https://www.mpi-inf.mpg.de/departments/algorithms-complexity/publications/current-year).
  No matching paper entry was found in the latter list.
- The direct [arXiv all-fields query](https://arxiv.org/search/?abstracts=show&order=-announced_date_first&query=Pigeonhole+Equal+Subset+Sum&searchtype=all&size=50)
  returned two older papers, by Jin–Wu and by Allcock–Hamoudi–Joux–Klingelhöfer–Santha.
  The new title was not among them. This is a query result, not a proof
  that no differently titled or newly indexed version exists.
- The [FOCS conference site](https://focs.computer.org/2026/) linked the
  accepted list but no proceedings or full version for this item. Its
  posted camera-ready deadline is 1 October 2026, after this check.
- Direct access to [CISPA's publication repository](https://publications.cispa.de/)
  returned HTTP 403. ePrint access through the search tool was
  robots-blocked. Domain-restricted search yielded no matching copy,
  but neither repository's complete contents were inspected.

No theorem-level PDF or slide deck was located. Third-party public-version
indexes and social posts were used only as search leads, not as substitutes
for a paper. Negative searches do not prove global unavailability.

## Concrete acquisition and closure handoff

1. Revisit the two author publication entries above and the official FOCS
   page. Obtain the accepted/full manuscript and the separate weak-PESS
   manuscript if the former depends on it. Record exact version, URL,
   access date, and file hash before comparing theorem numbers.
2. If a direct request becomes necessary, the
   [public CISPA author profile](https://profiles.cispa.de/c01debh) provides
   a professional contact route. **No request has been sent.** A focused
   request would ask for the FOCS manuscript and theorem statements covering
   arbitrary promised inputs, the precise dense restriction, average-case
   distribution, and computational/space model.
3. With the text in hand, fill the currently unknown cells above: exact
   M/n dependence, deterministic/randomized/quantum model, bit and memory
   costs, worst-case versus expected time, success quantifiers, and lower-bound
   assumptions. Check whether any reduction extends a dense/average-case
   result to unrestricted PESS or to signed excess instances.
4. Reconstruct any implication using the same promise, signed witness
   requirements, QRAQM interface and loaded-space accounting as our theorems.
   Inspect technical overlap in sampling, modular pruning and reuse of
   preprocessing. Only then replace the bounded statement in `related.tex`
   by a full theorem-level comparison.

Until these steps are complete, retain the precise wording that a full
manuscript **was not located in the dated public-source check**, and that
comparison remains open. Do not replace it with a claim of universal
novelty, superiority, or absence of a public manuscript.
