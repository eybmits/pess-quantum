# Final bounded collision-reference audit

> Historical audit of baseline commit `f76d19d136a8a6606cfd22b29ea687c9bd6790e6`. Retained as provenance; it does not audit the revised three-elevenths proof. See [the revision audit](three_elevenths_revision.md) for the current scope.

Checked 9 September 2026 against primary sources. Scope: the collision-related entries and distinctions in `references.tex` and `related.tex`. This is a targeted citation audit, not an exhaustive priority survey or an independent proof of Theorem 3. No manuscript source was edited.

## Required/strongly recommended precision change

The Montanaro sentence is too compressed: not all frequency moments include the diagonal term N, and Lemma 4 is directly relevant methodological prior work for second-moment analysis of overlapping collision indicators. Replace its two current sentences with:

```tex
Montanaro's Lemma~4~\cite{montanaro} already analyzes overlapping
collision indicators through frequency moments. For the second moment,
$F_2=\sum_t f_t^2=N+2\sum_t\binom{f_t}{2}$; a constant-relative-error
estimate does not uniformly detect small collision excess. Our use of
these ideas additionally requires distinct input indices and charged
access to the implicit modular bin.
```

This recognizes overlap and limits the nonimplication claim to the relevant fixed-precision guarantee. Do not claim that moment methods as a whole cannot be adapted to collision search.

## Verified claims

| Reference | Primary evidence | Assessment |
|---|---|---|
| Allcock et al., v2, Theorem 2.8 | [Full text](https://arxiv.org/html/2111.07059v2), Theorem 2.8 assumes mutually disjoint pairs and charges function-evaluation time | Current direct-application distinction is correct. Groups of size h yield only Theta(Kh) mutually disjoint pairs. This does not itself establish novelty against all quantum-walk analyses. |
| Allcock et al., Theorem 3.5 | Same source; Theorem 3.5 gives rank access to a modular subset-sum bin after DP construction, in O(n^2) time | Current numbering and attribution correct. |
| Allcock et al., Theorem 5.5 | Same source; Definition 5.1 defines maximum solution ratio and Theorem 5.5 parameterizes it | Current maximum-support versus excess distinction correct. |
| Allcock et al., Theorem 6.3 | Same source; ordinary Pigeonhole Equal-Sums in tilde-O(2^(2n/5)) | Baseline and theorem numbering correct. |
| Montanaro | [v3 full text](https://arxiv.org/html/1505.00113v3), Lemma 4 and Theorem 5 | Exists; exact numbering correct. Lemma 4 samples indices with replacement and bounds collision moments. Use the precision change above. |
| Ebrahimi--Unruh | [Publisher PDF](https://www.rintonpress.com/xxqic18/qic-18-1516/1332-1349.pdf), pp. 1332--1349 | Title, authors, journal volume/pages/year correct. Independently distributed random-function outputs are the model, rather than arbitrary fixed subset-sum instances. |
| Peng--Xue | [Publisher full text](https://link.springer.com/article/10.1186/s42400-026-00568-5), Introduction and Limitations | Title, authors, Cybersecurity 9:162 (2026), DOI verified. Their explicit limitation states independent outputs sampled from one nonuniform distribution. Current distinction correct. |
| Bonnetain--Loyer--Schrottenloher--Shen | [v1 abstract](https://arxiv.org/abs/2509.13909v1) | Title, authors, identifier and 2025 date verified. The stated task is finding multiple collisions in random functions. Current modest model distinction supported. No detailed theorem-by-theorem analysis of all their techniques performed. |
| Le Gall--Ng | [Primary abstract](https://arxiv.org/abs/2204.02552), application theorem described there | Correct: the stated collision-counting application uses two injective functions. Avoid implying that their general Markov-chain counting theorem has this restriction; the current text already says "for their collision-counting application". |

## Optional bibliographic polish

Le Gall--Ng has a published reference: *Quantum Information and Computation* 22(15&16), 1261--1279 (2022), DOI [10.26421/QIC22.15-16-1](https://doi.org/10.26421/QIC22.15-16-1), according to the authors' arXiv metadata. It can replace the year-only entry while retaining the arXiv link. This is bibliographic completeness, not a correctness blocker.

## Framing conclusion

The sentence that these cited statements do not directly supply the combined implicit-list runtime and uniform promise is appropriately bounded. Preserve the paper's stated scope: quantum acceleration of a credited multiplicity/filtering framework, with a charged uniform excess guarantee and PESS composition. The checked sources do not justify a claim to have invented multiplicity-aware collision search or a claim of a completed exhaustive novelty survey.
