import Historical.ModularPrefix

namespace PESS.PaperIntegerReduction
open scoped BigOperators

def modulus {n : ℕ} (a : Fin n → ℕ) := (∑ i, a i) + 1

instance nonzero_modulus {n : ℕ} (a : Fin n → ℕ) : NeZero (modulus a) :=
  ⟨by simp [modulus]⟩

theorem subsets_agree {n : ℕ} (a : Fin n → ℕ) (s t : Finset (Fin n)) :
    (∑ i ∈ s, (a i : ZMod (modulus a))) = ∑ i ∈ t, (a i : ZMod (modulus a)) ↔
    (∑ i ∈ s, a i) = ∑ i ∈ t, a i := by
  have small (v : Finset (Fin n)) : ∑ i ∈ v, a i < modulus a := by
    exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  simp only [← Nat.cast_sum]
  constructor
  · intro he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (small _)] using congrArg ZMod.val he
  · intro he; rw [he]

end PESS.PaperIntegerReduction
