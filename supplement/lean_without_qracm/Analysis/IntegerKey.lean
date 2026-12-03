import Analysis.IntegerLift

/-! The small-distance reduction starting from one sorted input of length n,
including the choice of the dyadic prefix and lifting back to this input. -/
namespace PESS.IntegerKey
open scoped BigOperators
open IntegerStructure CarryDeficit IntegerLift

def weights (a : ℕ → ℕ) (n : ℕ) : Fin n → ℕ := fun i => a i
def suffix (a : ℕ → ℕ) (l : ℕ) : ℕ → ℕ := fun i => a (l+i)

theorem split_distance (a : ℕ → ℕ) (l k : ℕ) :
    distance (weights a (l+k)) = distance (weights a l) +
      tailDistance (2^l) (suffix a l) k := by
  unfold distance
  rw [Fin.sum_univ_add]
  apply congrArg₂ (·+·)
  · rfl
  · unfold tailDistance
    rw [← Fin.sum_univ_eq_sum_range]
    simp [offset,weights,suffix,tailError,pow_add]

theorem split_total (a : ℕ → ℕ) (l k : ℕ) :
    (total (weights a (l+k)):ℤ) = (total (weights a l):ℤ)+partialWeight (suffix a l) k := by
  unfold total
  rw [Fin.sum_univ_add, Nat.cast_add]
  apply congrArg₂ (·+·)
  · rfl
  · simp only [Nat.cast_sum,partialWeight]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl

theorem input_eq (a : ℕ → ℕ) (l k : ℕ) :
    input (k:=k) (weights a l) (suffix a l) = weights a (l+k) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [input,weights]
  | right i => simp [input,suffix,weights]

/-- The choice of prefix length is determined by the first power of two above 8A. -/
theorem window {A : ℤ} {n : ℕ} (hA : 0 < A) (h : 8*A ≤ (2:ℤ)^n) :
    ∃ l ≤ n, 8*A ≤ (2:ℤ)^l ∧ (2:ℤ)^l < 16*A := by
  let ex : ∃ l : ℕ, 8*A ≤ (2:ℤ)^l := ⟨n,h⟩
  let l := Nat.find ex
  have lo := Nat.find_spec ex
  refine ⟨l,Nat.find_min' ex h,lo,?_⟩
  have pos : l ≠ 0 := by intro H; change 8*A ≤ 2^l at lo; rw [H,pow_zero] at lo; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have prev := Nat.find_min ex (show j < l by omega)
  change ¬ 8*A ≤ 2^j at prev
  rw [hj,pow_succ]; omega

/-- Original-input formulation of the small-distance kernel and the refined
deficit bound. The output pair uses the very same index type as the input.
No restriction is placed on unused entries of the input function above n. -/
theorem from_sorted_input (a : ℕ → ℕ) (n : ℕ) (hs : Monotone (weights a n))
    (hp : total (weights a n)+1 < 2^n) (hsz : 8*distance (weights a n) ≤ 2^n) :
    ∃ l ≤ n, ∃ (q : ℕ)
      (lift : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n)),
      8*distance (weights a n) ≤ (2:ℤ)^l ∧ (2:ℤ)^l < 16*distance (weights a n) ∧
      0 < q ∧ q < 2^l ∧
      (0 ≤ spanError (weights a l) → (2:ℤ)^l * 2^l <
           48*n*2^n*(residueDeficit (weights a l) q:ℤ)) ∧
      ∀ s t, s ≠ t → value (weights a l) s % q = value (weights a l) t % q →
        (lift s t).1 ≠ (lift s t).2 ∧
        value (weights a n) (lift s t).1 = value (weights a n) (lift s t).2 := by
  have ha : 0 < distance (weights a n) := by
    have e : spanError (weights a n) < 0 := by
      unfold spanError; have h : (total (weights a n):ℤ)+1 < 2^n := by exact_mod_cast hp
      omega
    have H := Finset.abs_sum_le_sum_abs (offset (weights a n)) Finset.univ
    rw [sum_offset] at H
    change |spanError (weights a n)| ≤ distance (weights a n) at H
    rw [abs_of_neg e] at H
    omega
  obtain ⟨l,hl,hlo,hhi⟩ := window ha hsz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hm : Monotone (weights a l) := fun i j hij =>
    hs (show Fin.castAdd k i ≤ Fin.castAdd k j from hij)
  have p' : (total (weights a (l+k)):ℤ)+1 < (2:ℤ)^(l+k) := by exact_mod_cast hp
  rw [split_total, pow_add] at p'
  obtain ⟨q,lift,hq,hqQ,hF,hw⟩ := kernel (weights a l) hm (suffix a l)
    (by rw [← split_distance]; exact hlo) (by rw [← split_distance]; exact hhi) p'
  refine ⟨l,by omega,q,lift,hlo,hhi,hq,hqQ,?_,?_⟩
  · intro he
    simpa only [Nat.cast_add,pow_add] using hF he
  · simpa only [input_eq] using hw
end PESS.IntegerKey
