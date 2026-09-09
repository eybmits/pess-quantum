# Final revision notes

The technical audits under audits/ record a bounded review and suggested
repairs. The following recommendations have been incorporated in the delivered
LaTeX sources and PDFs:

- The outgoing reflection includes the edge label and every sampler work
  register in its zero projector (Supplementary Section S1).
- The memory-compression interface cites BLPS Theorem 9, rounds sparsity and
  pads the virtual address space, and uses its additional-failure guarantee.
- Output rank encodings are range-checked before unranking and exact validation.
- The prime-loss constant is G throughout the main hashing/excess proofs and
  supplement; executable precision can be given by a dyadic exponent.
- The signed-ESS wrapper explicitly credits Chukhin et al. Theorem 4.2 for
  ternary blocks and excluding the zero assignment.
- Related work credits Montanaro's overlapping collision-indicator analysis;
  the precision distinction is specifically about the second frequency moment.
- The artifact section and package use the checked 236 statements/18 modules
  and preserve the explicit end-to-end formalization boundary.
- All 236 statements have retained manuscript-label destinations.
- The final complete official-frontend run, axiom audit and controls passed.
- The paper and supplement compile without LaTeX warnings; the source archive
  was extracted into a separate directory and its document build reproduced.

These checks do not claim an exhaustive novelty search, independent human
expert review, or a complete Lean theorem for the quantum algorithm.
