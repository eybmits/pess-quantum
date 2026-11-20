# Tutorial revision — 20 November 2026

**Note.** Later the same day this version was replaced by a short version in the form of Bhati et al. ([record](short_version_2026-11-20.md)). The 29-page tutorial version is [archived](../history/2026-11-20-tutorial-version/README.md); the page, section and theorem numbers below describe it.

The author supplied a table with four rows (result, previous bound, new bound) and asked for the paper to be built around it and to read like a tutorial: a reader without background should understand the four results, the most important technique and how the parts build on each other, in simple and clear technical language. Both versions were to be delivered. This record describes what changed, how it was checked and what the author should know. The version before is [archived](../history/2026-11-20-before-tutorial-revision/README.md).

## What changed

No statement and no proof changed. A script compared all 60 theorem-like statements and proofs by label with the version before; all are identical. The text around them was rewritten.

| Part | Now |
|---|---|
| Abstract | The four results in four sentences, then the technique. 217 words. |
| 1 Introduction | "What was known"; **1.1 Four results** with Table 1 (result, previous bound, new bound, memory, theorem) and Theorems 1.1 to 1.4, each followed by one remark; **1.2 One technique** on the example `1,2,4,7`, with a figure of the plan of the paper; **1.3 Two facts about structure** (stability theorem, black-box barrier); 1.4 Related work, memory model and how to read the paper |
| 2 Background | Quantum states, measurement of one of two registers, the flag that turns a computed number into an amplitude; Tool 1 search, Tool 2 amplification, Tool 3 Fourier transform; QRACM; then the precise lemma |
| 3 Stage 1 | Goal; the idea in five steps (counts and surplus, a first attempt that fails, subtract one, the product formula with its reason, load–transform–measure with the cost `√F` derived); the sampler in general; polynomial space; summary |
| 4 Stage 2 | Goal; the idea (look-up search on the example, why a residue bin keeps its collisions, a figure of the bins, what changes modulo `q`); proofs with a sentence before each lemma; summary that hands the two results to Stage 3 in the form used there |
| 5 Stage 3 | Goal; the idea (three facts about the deviation, two cases with the cost of each); idea of the stability proof; blocks and carries; the kernel with the worked example; the cores; the algorithm; where `1/4` comes from; summary |
| 6 Random inputs | Goal; the idea in six steps with the count at each step, and why about `log n` tables are used; plan of the analysis; what the two tools of the proof do; summary |
| 7, appendices | One sentence on short integer solutions reworded; otherwise unchanged |

Three things were renumbered or removed:

- **Theorem numbers.** The random-inputs theorem moved from 1.6 to 1.4, so that the four main results are Theorems 1.1 to 1.4. The stability theorem is 1.5 and the black-box barrier Proposition 1.6.
- **The long table of bounds** (16 rows) gave way to the four-row table. The earlier bounds it listed are in the paragraph "What was known" and in the related work.
- **Repetitions** were cut where the new text says the same thing: the opening paragraphs of the old Sections 3 to 5, the third description of the reduction of Jin, Williams and Zhang, two repeated statements of `min{A^(1/3),2^(n/4)}`.

Lists are now set without extra space between items (2 pt in place of 8 pt); the space around lists, the type size and the margins are unchanged.

## Two departures from the supplied table

- **Integer sums, previous bound.** The supplied table gives `2^(2n/5)`. That is the fastest earlier quantum algorithm (Allcock et al.), but the classical algorithm of Jin, Williams and Zhang takes `2^(n/3)` and is faster, and the paper itself calls `2^(n/3)` the best bound known in any model. Table 1 therefore lists `2^(n/3)`, classical, first, and `2^(2n/5)`, quantum, below it. Listing only `2^(2n/5)` would overstate the improvement.
- **Random inputs, new bound.** The supplied table says "proposed, not yet verified". The paper contains a complete proof and states the bound as Theorem 1.4, so the table in the paper carries no such note. What remains true is recorded here and in the [audit of that theorem](random_inputs_high_success_2026-11-19.md): the proof was checked by AI tools and by finite computations, and no human expert has read it.

## Length

The paper has **29 pages** (24 before): title page, sections on pages 2–25, references on pages 25–26, appendices on pages 26–29. The five additional pages are the tutorial parts: about two and a half pages in the introduction, the background and Stage 1 together, about half a page in Stage 2, about a page and a half in Stage 3, and less than half a page in the random-inputs section. A first build had 30 pages; removing repetition and the notation table that had been added brought it to 28, and the fixes after the two readings below to 29. Pages 2–11, which ICALP reads for sure, hold the introduction, the background, Stage 1 in full and Stage 2 up to the start of the dense route.

## How it was checked

- **Statements and proofs:** identical by label, 60 of 60.
- **Correctness of the new explanations.** An independent AI check compared every new informal claim with the formal statements and recomputed what can be computed: both running examples by brute force, every cost formula in the four idea subsections, the kernel example from the definitions, the six-step count for random inputs against Algorithm 2 and by simulation, all cross-references, and the bounds in Table 1 against the bibliography and the citation audit. It found no claim that affects a result, two sentences that were wrong as written and fifteen that were imprecise. All were corrected. The two wrong ones:
  - "which is about `A²/N`" for the surplus of the best pair of blocks, where only a lower bound holds; now "more than `A²/(3N)`".
  - "a wrong guess costs no more than a right one" for the sampler; now the text says that all guesses up to a bound `B` cost about `√B` together.
- **Reading as a newcomer.** A second independent AI reading took the role of a reader without background in quantum computing, read the paper in order and listed where the text did not carry it. It could state the four results and what each stage adds, and it named three places where it had to use a proof or its own background. All three were closed:
  - Section 2 did not say how a computed number becomes an amplitude, which is the only costly step of the sampler; it now does.
  - The facts behind the cost `√F` were justified by a forward reference; they are now derived where they are used.
  - The text did not say that sums modulo `q` need a preparation in the dense route, nor why two neighbouring blocks of ranks form a short list; both are now explained.

  Further changes from this reading: the promise is named when it is introduced; the modular variant says that it has no promise and why a solution exists; every stage hands the next one what it needs; Section 6 has a summary like the other sections; twenty terms are defined at their first use; thirteen long sentences were split; figurative wording was replaced.
- **Not adopted from the readings:** renaming "the input" to "the instance" throughout Sections 3 to 5 (the inputs of a key are defined instead); a longer label for the random-inputs row of Table 1 (the table is as wide as the page; the remark after Theorem 1.4 says that these inputs need not satisfy the promise); dropping the acronym QRAQM (it is explained where it occurs); changes inside remarks and proofs, which were frozen.
- **Builds.** Both PDFs compile without warnings to 29 pages and differ in the author line only; validation and preflight pass; both source archives rebuild to the text of their PDF; `make check` passes. All 29 pages were inspected.

## For the author

- **Length** is the price of the tutorial form: 29 pages against 24. If that is too long, the cheapest cuts are the appendix on groups (about a page), the table that compares the two branches with the classical algorithms, and the four summaries.
- **The last sentence of the abstract**, "No background in quantum computing is assumed", is a statement about the exposition, not a result. Remove it if you prefer an abstract of results only.
- **Section 6.4** (the proof of the moment bounds; Section 6.3 before this revision) has not been read by a human expert.
- The points of the [earlier record of today](one_paper_two_builds_2026-11-20.md) on type size and document class still apply.
