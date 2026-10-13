# Sampling proof simplification — 14 October 2026

This is an AI-assisted derivation and source review, not independent human review or end-to-end Lean verification.

## Applied changes

The collision-search interface and its original theorem label remain unchanged: a list with `K` disjoint groups of `h` equal entries permits bounded-time search in `O*((B^2/(K h^2))^(1/3))`, with success at least one half and the same duration on false promises. The quantum claw interface remains explicit, including multiple claws and its separate coherent-circuit appendix.

The main proof now states the sampling intuition before the interface. Its combinatorial second-moment calculation is a separate appendix lemma. For a bipartite graph with `C` selected edges and maximum degree `D`, two four-wise-independent samples of size `t` from a space of size `q` satisfy

`mu = t^2 C/q^2`,

`E[Z^2] <= mu^2 + mu (1 + 2 t D/q)`,

`Pr[Z > 0] >= mu/(mu + 1 + 2 t D/q)`.

Four distinct sampled slots give the squared-mean term, identical slot pairs the mean term, and pairs sharing one slot give the degree term. This argument is purely combinatorial. In the application, `C >= K h^2/16`, `D <= h`, `mu >= 1`, and `t h/q <= 5`, giving success at least `1/12`.

Binary-linear coloring replaces the stronger random-hash interface: for any distinct positions `i,j`, `r dot (i xor j)` is unbiased, so their edge is bichromatic with probability exactly one half. This is all the proof uses.

The final manuscript **retains the prime `Q` in `[B,2B]`** and cubic sampling over `GF(Q)`. It reuses the existing bounded prime-generation interface instead of introducing a separate field-construction algorithm. Conditional on the returned prime, the four uniform cubic coefficients give exact four-wise-independent samples by the Vandermonde argument. All evaluation points exist because `h sqrt(K) >= 16` gives `2t <= Q`. The appendix keeps capped prime-generation failure, modular arithmetic, seed preparation and dummy records explicit.

The former second-moment equation label is preserved in the new appendix. The newly numbered sampling lemma is appended after the existing appendices so that existing main-paper lemma numbers do not change. No improved exponent or new collision-search result is claimed.

## Proposal choices and scope

- **Dyadic field considered, not adopted.** Replacing `Q` by `q = 2^ceil(log2 B)` and sampling cubics over `GF(q)` is mathematically valid with a suitable finite-field construction. An exploratory version explicitly supplied bounded irreducible-polynomial sampling, its elementary density bound and a deterministic gcd test. That construction added proof obligations and text. Reusing the existing prime sampler makes the complete argument shorter, so the final version retains `Q` and omits the exploratory field-construction paragraphs.
- **Degree dependence for arbitrary graphs.** A star with `C` edges has center degree `C`; samples of size `Theta(q/sqrt(C))` hit that center with probability only `O(1/sqrt(C))`. Thus the proposed constant-success statement cannot hold for arbitrary selected graphs based solely on `C`. This is not an impossibility result for the full equality graph of a list, whose transitivity gives extra structure. The accepted appendix states the general degree-dependent estimate, and the existing `K,h` interface supplies the degree control needed here.
- **Coloring requires only edge separation.** Binary-linear coloring is not an unbiased pairwise-independent coloring of all individual positions: position zero always has color zero. The proof uses only the correct edge-separation property.
- **Dummies remain necessary.** In the accepted construction, positions in `[B,Q)` and wrong-color samples receive side-specific invalid records. Even the unused dyadic alternative would still require padding and wrong-color dummies. They cannot yield verified success.

## Validation scope

Earlier exploratory numerical sweeps checked the graph moment formula on 30 small configurations, the linear-coloring event on 1,196 group configurations, and dyadic-field parameter arithmetic on 578,106 choices. The last sweep concerns the alternative that was not adopted. These were exploratory local checks, not the final reproducible validation record.

The reproducible accepted-change checks are maintained in `checks/check_simplification.py` and its generated result record. They should be read together with the actual recorded execution results. The general conclusions follow from the displayed mathematical arguments; neither finite testing nor this audit constitutes new Lean or independent human verification.
