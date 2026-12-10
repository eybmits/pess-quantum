# Explicit-list finite abelian collision components

For a group given as a product of cyclic factors, the evaluator takes one original index per explicit list and returns the canonical residue in each group coordinate. The predicate scans literal list entries, reduces coordinate sums, and compares the result with a target. Lean checks the signed-word range conditions, exact instruction counts and the result bit of the native lowering. [Evaluator](Analysis/FiniteAbelianCollisionEvaluator.lean) · [Native equality predicate](Analysis/FiniteAbelianCollisionPredicate.lean)

For the general form of Corollary 2.3, the remaining proof connects this marker to the mixed-radix search register, carries out the two searches with the first witness excluded from the second, and composes the trials and resource bounds across all surplus guesses. The separate modular and integer specializations are checked end to end.

Run the component and axiom checks using the pinned mathlib checkout.

```sh
python3 verify.py --mathlib /path/to/mathlib4 --finite-collision --jobs 1
```

Add `--replay-closure` for kernel replay over the component's dependency closure.
