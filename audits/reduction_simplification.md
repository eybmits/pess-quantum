# Signed-digit simplification of the structural reduction

The appendix proof of the JWZ reduction now separates signed-digit enumeration,
excess transfer through one anchor per sum, and witness lifting. No lemma
statement, normalization assumption, citation, or algorithmic bound changed.

For leading digit +1, the exact binary identity includes the residual `2^k`.
Consequently any lower weight at least `T = 6 n^2 2^k` must have digit -1;
the contradiction is `2^k + T > T`, including the threshold boundary. Only
`ceil(log_2(6 n^2))` low positions remain free. The algorithm enumerates those
positions before using any excess promise, preserving the unconditional
`200 n^5` candidate and polynomial construction bounds on incorrect guesses.
The proof explicitly derives the binary-difference bound from the existing
JWZ structural inequalities when the guess is correct.

For each attainable sum, one high part is an anchor. Its diagonal pays its own
excess; its pair with each other represented high part pays at least that part's
multiplicity. The sum of these contributions bounds the original excess.
Canceling intersections preserves the reduced list, including diagonal pairs,
so the same averaging argument yields `2^(2k-n)/(200 n^5)`.

Witness lifting remains explicit and unconditional. No appended zero is used
for the empty pair; a zero from distinct high parts is a genuine witness.
This is a source-level proof simplification, not a new end-to-end formal
verification or a change to the separately recorded Lean evidence.
