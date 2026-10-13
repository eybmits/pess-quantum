# Concurrent PESS literature: 14 October 2026 review

This is a dated, bounded public-source check prompted by the review. It
does not establish global unavailability, research priority, or absence of
technical overlap. No authors were contacted. The current paper's
theorems were compared with the information actually retrieved, rather
than with claims inferred from a title.

## Availability: the alleged full-version link was checked

The reviewer points to
[Pranjal Dutta's publications](https://sites.google.com/view/pduttashomepage/publications).
Both relevant entries are present, but their displayed `[pdf]` text is
**not a hyperlink** in the HTML fetched on 14 October:

- P26: the FOCS 2026 paper *Pigeonhole Equal Subset Sum: Subexponential
  Algorithm, Tight Lower Bounds, and Average-Case Analysis*.
- P29: the separate *Weak Pigeonhole Equal-Sums made Simpler and Faster*,
  listed as submitted.

The title and `[pdf]` text are ordinary `span` elements. The corresponding
entries at
[Mahesh Sreekumar Rajasree's publications](https://mahe94.github.io/publications/)
have identifiers `bhati2026AvgPHES` and `bhati2026WPHES`; each has an empty
`div.links`. Links to authors elsewhere within those entries are not
manuscript links.

The [official FOCS accepted-papers list](https://focs.computer.org/2026/accepted-papers/)
confirms the title, five authors, and acceptance. It does not link the
manuscript for this entry. A third-party
[FOCS public-version index](https://yuvalfilmus.github.io/FOCS-2026-Accepted-Papers/)
labels the item as a public version, but following its target returns
Dutta's publication list above. Thus that index label is not evidence
that a full text was available.

Raw HTML was downloaded separately from the web search index. Snapshot
SHA-256 values, for reproducibility of this check:

| Page | SHA-256 |
|---|---|
| Dutta publication list | `e75187f95921b71be1e6d2b051660759b1894d0a197fdfb01d8de3f7205bf3e9` |
| Rajasree publication list | `2f2b6eec82bb00077876382f399186eadf1922cd13d3f29adb12365cbd74fc2d` |
| arXiv all-fields search for Pigeonhole Equal Subset Sum | `b981df402d6096b086b417344b0ae791b9cee61a4d89a4dee2e841e4d11b0d50` |

The snapshots are temporary research material, not redistributed
third-party pages in the repository. Publication pages are mutable; a
future download need not have the same hash.

## What the public announcements support

The [NTU seminar announcement, 24 August 2026](https://www.ntu.edu.sg/computing/news-events/events/detail/2026/08/24/default-calendar/finding-equal-subset-sums-in-the-pigeonhole-regime-by-prof-pranjal-dutta)
describes positive weights individually bounded by M, a deterministic
poly(n) M^{o(1)} algorithm under M=2^{o(n)}, an average-case
poly(n) M^{1/4} algorithm, and a conditional connection to lattice
hardness. It also mentions birthday sampling, Karmarkar--Karp differencing,
block merging and modular pruning. Its quantum computational model,
space bounds, exact lower-bound hypothesis and average-case distribution
are not specified. The
[IIT Delhi seminar announcement, 5 August 2026](https://homecse.iitd.ac.in/event/finding-equal-subset-sums-in-the-pigeonhole-regime-by-dr-pranjal-dutta/)
corroborates these announcement-level claims.

The [Ulm seminar announcement, 22 June 2026](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui2/nachrichten-kalender/dokumente/Ank.-Dutta-4.pdf)
explicitly says the talk is based on **two** submitted papers. Consequently,
every technique mentioned in a talk cannot safely be assigned to the FOCS
paper alone. The separate weak-PESS work deserves its own bibliography
entry and an explicit acknowledgement.

The deterministic dense result is presented in the conventional classical
algorithm setting; none of the inspected announcements states a quantum
algorithm. This is narrower than asserting that the unseen complete
papers contain no quantum result. The latter assertion remains unjustified.

## Comparison and unresolved cells

Here M bounds an input weight, whereas N=2^m counts the subset
representations in our uniform excess theorem. They cannot be exchanged
when comparing exponents.

| Item | Supported comparison | Still unknown without a full text |
|---|---|---|
| Announced dense result | The additional restriction M=2^{o(n)} does not cover the full positive-weight PESS promise. Within that dense regime its announced bound can be much stronger than a fixed exponential-in-n bound. | Exact dependence outside that regime, computational and space model, all quantifiers, theorem numbers and proofs. |
| Announced average-case result | An average-case guarantee alone does not imply per-input success for every promised PESS instance. | Input distribution, independence and conditioning, success probability, expectation versus worst-case budget, and preprocessing cost. |
| Separate weak-PESS work | The first-party publication lists confirm a distinct submitted manuscript by the same five authors. | Definition of its weak promise, numerical bounds, reductions, all theorem statements and technical overlap. |
| Our PESS result | O*(2^{3n/11}) time and space for every input satisfying the positive-weight sum promise, in the stated QRAQM model. | This audit does not independently certify all of our proofs or establish priority over unseen concurrent texts. |
| Our uniform excess result | Signed weights, a bound parameter Delta, and cost O*(max{(N^2/Delta)^{1/4},(N^4/Delta^3)^{1/7}}), including a fixed budget for incorrect guesses. | No corresponding statement was retrieved from the concurrent work; absence of a retrieved statement does not prove non-overlap. |

For example, `(2^{n-2},1,...,1)` satisfies the ordinary PESS sum promise
for n>=4 but has exponential maximum weight. This demonstrates that the
dense restriction is additional; it is not a hardness example. Conversely,
an announced M^{1/4} average-case exponent cannot be ranked against 3/11
without matching the parameters and input quantifiers.

## Current classical and quantum baselines

[Jin--Williams--Zhang, ESA 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2025.86)
is a verified source for the general classical O*(2^{n/3}) upper bound.
No stronger unrestricted classical bound was located in this check.
This is a bounded literature conclusion, not proof that every relevant
new or unpublished result has been inspected.

[Allcock et al., ESA 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2022.6)
gives the prior dedicated quantum PESS bound O*(2^{2n/5}). The newer
[Chukhin et al., arXiv:2608.07309v1](https://arxiv.org/html/2608.07309v1)
states in its introduction that no PESS algorithm below exponent 1/3
was known, even quantumly, when that version was submitted on 7 August
2026. Its Theorem 4.2 gives O*(3^{2n/7}) for modular PESS, corresponding
to exponent 2 log_2(3)/7, approximately 0.45285. Ordinary PESS embeds by
using modulus one greater than the total weight, so this does not improve
the earlier 2/5 ordinary-PESS quantum exponent. Its O*(2^{2n/7})
Subset Sum bound concerns a different problem. None of this certifies
that the concurrent Bhati manuscripts lack additional results.

For the abstract, a robust comparison is: **the QRAQM algorithm has an
exponent below the classical 1/3 bound of Jin, Williams, and Zhang**.
This identifies the actual benchmark and computational model. An
unqualified claim that this is the first quantum algorithm below the
current best classical exponent goes beyond the completed coverage;
if used at all, it needs an explicit knowledge qualifier and the current
concurrent-work limitation. A model comparison is an upper-bound
comparison, not a proved quantum/classical complexity separation.

## Search coverage and limits

Checked the exact two titles, title fragments and author combinations;
PDF queries; and targeted searches on arXiv, ePrint, CISPA, MPI, HAL and
IEEE. Followed actual author-page links rather than treating `[pdf]`
text or a search-result label as a download. Additional primary pages:

- [Bhati's CISPA profile](https://cispa.de/en/people/c01debh): no matching
  manuscript link found. The separate profile-publications endpoint
  failed through the web tool, so its contents were not verified.
- [Joux's CISPA publications](https://profiles.cispa.de/c01anjo/publications):
  no new matching paper found; older quantum subset-sum work is listed.
- [Węgrzycki's institutional page](https://people.mpi-inf.mpg.de/~kwegrzyc/)
  and the linked
  [MPI current-year publication list](https://www.mpi-inf.mpg.de/departments/algorithms-complexity/publications/current-year):
  no matching new manuscript entry found.
- A fresh direct download of the arXiv all-fields query for
  `Pigeonhole Equal Subset Sum` returned two older entries:
  `2403.19117` and `2111.07059`. This query is not a complete enumeration
  of differently titled papers. A separate weak-PESS arXiv query failed
  through the web tool; no conclusion was drawn from that failure.

No full manuscript of either Bhati work was obtained, so no theorem/page
numbers, complete bit-density threshold, or exact weak promise can
honestly be supplied. Keep the dated no-full-text-located sentence and
state the remaining overlap comparison as open. Recheck before
submission and camera-ready; no automated monitoring or author contact
was initiated by this audit.

## Bibliography update recommended

Retain the FOCS entry as accepted-work metadata, update its access date,
and add a separate `@misc` entry:

```bibtex
@misc{bhati-weak,
  author = {Deepak Bhati and Pranjal Dutta and Antoine Joux and
            Mahesh Sreekumar Rajasree and Karol W{\k e}grzycki},
  title = {Weak Pigeonhole Equal-Sums made Simpler and Faster},
  howpublished = {Submitted manuscript, listed on the authors' publication pages},
  year = {2026},
  url = {https://mahe94.github.io/publications/\#bhati2026WPHES},
  note = {Listing accessed 14 October 2026; full text not located in that check}
}
```

The entry cites the public listing, not an inspected unpublished theorem.
The paper should distinguish the FOCS work, the separate weak-PESS work,
and the announcement-level guarantees, without suggesting an exhaustive
comparison has already been completed.
