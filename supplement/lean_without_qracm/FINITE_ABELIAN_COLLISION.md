# Collision search for explicit finite abelian groups

[Corollary 2.3](Analysis/Submission.lean) covers a product of cyclic factors of any positive orders, including factors of order one. Each input is a tuple of indices into explicit lists of group elements. The sole size promise on the lists is that their product of lengths exceeds the group order. Distinct indices remain distinct even if two entries of a list have identical values.

## From input to answer

1. [Scan the lists](Analysis/FiniteAbelianCollisionPrefix.lean) to find the first prefix with more than `|G|` inputs. Replace each later list by its first entry. The reduced product `M` is at most `|G|` times the sum of the list lengths. This polynomial factor suffices for the stated exponent. Extending an index tuple preserves the group sum and is injective.
2. [Run the sampler](Analysis/FiniteAbelianCircuitSampler.lean) at powers of two through the last power at most `2M`. The [schedule proof](Analysis/FiniteAbelianCollisionSchedule.lean) bounds every guess. The [surplus bounds](Analysis/FiniteAbelianCollisionSolver.lean) guarantee one correct scale without computing the surplus.
3. [Decode the rank](Analysis/FiniteAbelianCollisionRadix.lean) with native quotient and remainder circuits. For each coordinate the [evaluator](Analysis/FiniteAbelianCollisionEvaluator.lean) scans the explicit list entries. The [equality circuit](Analysis/FiniteAbelianCollisionFlag.lean) compares the reduced tuple with the sampler output. The [control circuit](Analysis/FiniteAbelianCollisionControls.lean) rejects padded ranks, nonzero tags and the first rank during the second search. The [phase proof](Analysis/FiniteAbelianCollisionPhase.lean) computes the result bit, applies the phase and uncomputes the circuit. The [measurement proof](Analysis/FiniteAbelianCollisionMarker.lean) identifies both searches with the capped execution weights.
4. Conditional on a multiply attained value, the two searches succeed together with probability at least `1/16`. The correct-scale sampler returns such a value with probability at least `1/10`. Thus [one attempt](Analysis/FiniteAbelianCollisionSearch.lean) succeeds with probability at least `1/160`. Taking 320 fresh attempts at each scale and stopping at the first successful pair gives success at least `2/3`. Incorrect pairs have zero weight at every scale.

## What the resource theorem counts

The [attempt](Analysis/FiniteAbelianCollisionAttempt.lean) charges the supremum of the sampler and search costs over their internal tickets. Both searches are budgeted even when the first fails. The [loop](Analysis/FiniteAbelianCollisionLoop.lean) adds work across reached attempts and reuses their workspace. The [original-input execution](Analysis/FiniteAbelianCollisionCertified.lean) includes the prefix scan, the scale controller and lifting the witnesses back to the full input.

The two polynomial factors are fixed before the input is chosen. Every history takes at most a polynomial in the explicit input length times `√|G|` operations and uses polynomially many active bits, zero retained external records and zero coherent table reads. The proof uses the same explicit coordinate representation and public-rotation model as [Theorem 2.2](Analysis/FiniteAbelianComplexity.lean).

Run the focused checks with the pinned mathlib checkout.

```sh
python3 verify.py --mathlib /path/to/mathlib4 --finite-collision --jobs 1 --replay-closure
```

[Audit](AuditFiniteAbelianCollision.lean) · [Verification report](FINITE_COLLISION_VERIFICATION.json) · [All main statements](CHECKPOINT.md)
