module

public import PESS.SearchTrace

@[expose] public section

/-!
# Capped quantum search with the actual supplied rank/unrank bijection

The probabilistic analysis used a canonical finite enumeration. This module
shows that a concrete efficient ranker realizes exactly the same fixed-j and
capped output laws. The canonical enumeration occurs only in the proof's
basis permutation, never in the implemented predicate.
-/

namespace PESS.SearchReindex

open scoped BigOperators
open QuantumAmplification SearchExecution DenseBin DenseAlgorithmLaw

section Transport
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Amplification is equivariant under every explicitly given basis permutation. -/
theorem run_transport (e : X ≃ Y) (sx : State X) (sy : State Y)
    (mx : X → Bool) (my : Y → Bool)
    (hs : ∀ x, sy (e x) = sx x) (hm : ∀ x, my (e x) = mx x)
    (j : ℕ) (x : X) : run sy my j (e x) = run sx mx j x := by
  induction j generalizing x with
  | zero => exact hs x
  | succ j ih =>
    have hov : overlap sy (phaseFlip my (run sy my j)) =
        overlap sx (phaseFlip mx (run sx mx j)) := by
      unfold overlap
      rw [← e.sum_comp (fun y => star (sy y) * phaseFlip my (run sy my j) y)]
      apply Finset.sum_congr rfl
      intro z hz
      simp only [hs, phaseFlip, hm, ih]
    simp only [run, step, sourceReflect, hov, hs, phaseFlip, hm, ih]

end Transport

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The actual domain encoder is an explicit parameter. -/
def indexWith (rank : X ≃ Fin (Fintype.card X)) (x : X) : Fin (searchDimension X) :=
  ⟨(rank x).val, lt_of_lt_of_le (rank x).isLt searchDimension_bounds.1⟩

theorem indexWith_valid (rank : X ≃ Fin (Fintype.card X)) (x : X) :
    (indexWith rank x).val < Fintype.card X := (rank x).isLt

/-- The implemented predicate uses exactly the supplied decoder and literal tag validation. -/
def markWith (rank : X ≃ Fin (Fintype.card X)) (p : X → Bool) (x : SearchBasis X) : Bool :=
  if h : x.1.val < Fintype.card X then p (rank.symm ⟨x.1.val, h⟩) && decide (x.2 = 0) else false

private noncomputable def forward (rank : X ≃ Fin (Fintype.card X))
    (j : Fin (searchDimension X)) : Fin (searchDimension X) :=
  if j.val < Fintype.card X then indexWith rank (decode j) else j

private noncomputable def backward (rank : X ≃ Fin (Fintype.card X))
    (j : Fin (searchDimension X)) : Fin (searchDimension X) :=
  if h : j.val < Fintype.card X then index (rank.symm ⟨j.val, h⟩) else j

private theorem forward_index (rank : X ≃ Fin (Fintype.card X)) (x : X) :
    forward rank (index x) = indexWith rank x := by
  simp only [forward, index_valid, ↓reduceIte, decode_index]

private theorem backward_index (rank : X ≃ Fin (Fintype.card X)) (x : X) :
    backward rank (indexWith rank x) = index x := by
  simp [backward, indexWith, (rank x).isLt]

private noncomputable def rankPermutation (rank : X ≃ Fin (Fintype.card X)) :
    Fin (searchDimension X) ≃ Fin (searchDimension X) where
  toFun := forward rank
  invFun := backward rank
  left_inv j := by
    by_cases hj : j.val < Fintype.card X
    · rw [forward, ite_eq_left hj, backward_index, index_decode j hj]
    · simp [forward, backward, hj]
  right_inv j := by
    by_cases hj : j.val < Fintype.card X
    · rw [backward, dite_eq_left hj, forward_index]
      apply Fin.ext
      simp [indexWith]
    · simp [forward, backward, hj]

private noncomputable def basisPermutation (rank : X ≃ Fin (Fintype.card X)) :
    SearchBasis X ≃ SearchBasis X :=
  Equiv.prodCongr (rankPermutation rank) (Equiv.refl (Fin 4))

private theorem basisPermutation_index (rank : X ≃ Fin (Fintype.card X)) (x : X) (t : Fin 4) :
    basisPermutation rank (index x, t) = (indexWith rank x, t) := by
  change (forward rank (index x), t) = _
  rw [forward_index]

private theorem markWith_permutation (rank : X ≃ Fin (Fintype.card X)) (p : X → Bool)
    (z : SearchBasis X) : markWith rank p (basisPermutation rank z) = searchMark p z := by
  rcases z with ⟨j, t⟩
  change markWith rank p (forward rank j, t) = _
  by_cases hj : j.val < Fintype.card X
  · simp [forward, hj, markWith, indexWith, (rank (decode j)).isLt, searchMark]
  · simp [forward, hj, markWith, searchMark]

/-- Exact equality of actual amplitudes at corresponding decoded witnesses. -/
theorem runWith_refines (rank : X ≃ Fin (Fintype.card X)) (p : X → Bool)
    (j : ℕ) (x : X) :
    run uniformSource (markWith rank p) j (indexWith rank x, 0) =
      run uniformSource (searchMark p) j (index x, 0) := by
  have h := run_transport (basisPermutation rank)
    uniformSource uniformSource (searchMark p) (markWith rank p)
    (fun _ => rfl) (markWith_permutation rank p) j (index x, 0)
  simpa only [basisPermutation_index] using h

/-- Fixed-j output weights now use the actual efficient unranking predicate. -/
noncomputable def outputWeightWith (rank : X ≃ Fin (Fintype.card X))
    (p : X → Bool) (j : ℕ) (x : X) : ℝ :=
  if p x then Complex.normSq (run uniformSource (markWith rank p) j (indexWith rank x, 0)) else 0

theorem outputWeightWith_refines (rank : X ≃ Fin (Fintype.card X))
    (p : X → Bool) (j : ℕ) (x : X) :
    outputWeightWith rank p j x = SearchTrace.outputWeightAt p j x := by
  simp only [outputWeightWith, SearchTrace.outputWeightAt, runWith_refines]

noncomputable def searchLawWith (rank : X ≃ Fin (Fintype.card X)) (p : X → Bool) (j : ℕ) :
    Law (Option X) where
  weight o := match o with
    | none => 1 - ∑ x, outputWeightWith rank p j x
    | some x => outputWeightWith rank p j x
  weight_nonneg o := by
    simp only [outputWeightWith_refines]
    exact (SearchTrace.searchLawAt p j).weight_nonneg o
  weight_sum := by rw [Fintype.sum_option]; ring

private theorem law_ext {A : Type*} [Fintype A] (p q : Law A) (h : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem searchLawWith_refines (rank : X ≃ Fin (Fintype.card X)) (p : X → Bool) (j : ℕ) :
    searchLawWith rank p j = SearchTrace.searchLawAt p j := by
  have h : (searchLawWith rank p j).weight = (SearchTrace.searchLawAt p j).weight := by
    funext o
    cases o <;> simp only [searchLawWith, SearchTrace.searchLawAt, outputWeightWith_refines]
  exact law_ext _ _ h

/-- Fair-bit execution with the explicit ranker realizes the original analyzed capped law. -/
theorem searchLawWith_fairBits (rank : X ≃ Fin (Fintype.card X)) (p : X → Bool) (bits : ℕ) :
    bindLaw (SearchTrace.fairBitsLaw bits) (fun j => searchLawWith rank p j.val) =
      searchLaw p (2 ^ bits) := by
  simp_rw [searchLawWith_refines]
  exact SearchTrace.searchLaw_fairBits p bits

end PESS.SearchReindex
