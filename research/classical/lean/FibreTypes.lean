import Typical
import Types

/-!
# Empirical entropy tests bound the number of free sequences

Every free block is charged by its marginal empirical type. If the
parent sequence is known, count joint types relative to that sequence.
The alphabet is a range of a function on columns, so one polynomial
factor works for all levels, including the total conditioned row case.
-/
namespace PESS.ClassicalBridge.Matrices.Fibre
open Finset ClassicalMass Typical Concentration EmpiricalTypes Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 100001

def price (m u : ℕ) := ((m+1)^((Fintype.card Column)^2))^100000 * 2^(u * m)

def Bnum : ℕ → ℕ
  | 0 => 38604
  | 1 => 62950
  | 2 => 96220
  | 3 => 133115
  | 4 => 150001
  | _ => 0

def Gnum : ℕ → ℕ
  | 0 => 14182
  | 1 => 29348
  | 2 => 57686
  | 3 => 101850
  | _ => 0

variable {m : ℕ} {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

private theorem entropy_eq (f : Column → B) (v : Columns m) :
    (m:ℝ) * (entropy f (empirical v) * Real.log 2) =
      (m:ℝ) * Real.log m - Real.log (monomial (f ∘ v) : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [monomial, hist]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [entropy, empirical_marginal, div_mul_cancel₀ _ h2.ne',
    Typical.entropy_formula (Nat.pos_of_ne_zero hm)]
  have hp (b : B) : (hist (f ∘ v) b : ℝ) ^ hist (f ∘ v) b ≠ 0 := by
    by_cases hz : hist (f ∘ v) b = 0
    · simp [hz]
    exact pow_ne_zero _ (by exact_mod_cast hz)
  rw [monomial, Nat.cast_prod]
  simp only [Nat.cast_pow, Real.log_prod (fun b _ => hp b), Real.log_pow]
  rfl

private theorem to_integer {a b u : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a - Real.log b ≤ (m:ℝ) * ((u / 100000 : ℝ) * Real.log 2)) :
    a ^ 100000 ≤ 2 ^ (u*m) * b ^ 100000 := by
  have ha' := Nat.cast_pos (α:=ℝ) |>.mpr ha
  have hb' := Nat.cast_pos (α:=ℝ) |>.mpr hb
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat, Nat.cast_mul]
  linarith

theorem marginal_test (f : Column → B) (v : Columns m) (u : ℕ)
    (hv : entropy f (empirical v) ≤ (u:ℝ) / 100000) :
    (m^m)^100000 ≤ 2^(u*m) * monomial (f ∘ v)^100000 := by
  have hp : 0 < m^m := by
    by_cases hm : m = 0
    · simp [hm]
    exact pow_pos (Nat.pos_of_ne_zero hm) _
  apply to_integer hp (monomial_pos _)
  rw [Nat.cast_pow, Real.log_pow, ← entropy_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) (Nat.cast_nonneg _)

theorem conditional_test (f : Column → B) (g : Column → C) (v : Columns m) (u : ℕ)
    (hv : conditionalEntropy f g (empirical v) ≤ (u:ℝ) / 100000) :
    monomial (g ∘ v)^100000 ≤ 2^(u*m) * monomial (paired (g ∘ v) (f ∘ v))^100000 := by
  apply to_integer (monomial_pos _) (monomial_pos _)
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  rw [conditionalEntropy, sub_mul, mul_sub, entropy_eq, entropy_eq] at he
  rw [sub_sub_sub_cancel_left] at he
  exact he


private theorem enlarge {t u : ℕ} (ht : t ≤ Fintype.card Column ^ 2) :
    ((Fintype.card (Fin m) + 1)^t)^100000 * 2^(u * m) ≤ price m u := by
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) ht) _)

private theorem values_le (s : Finset (Columns m)) (k j : ℕ) :
    (s.image (fun v i => sumValue k j (v i))).card ≤
      (s.image (fun v => summed k j ∘ v)).card := by
  let f (z : Fin m → Set.range (sumValue k j)) (i : Fin m) := (z i).val
  have H := card_image_le (s := s.image (fun v => summed k j ∘ v)) (f := f)
  rw [image_image] at H
  exact H

theorem marginal_choices (s : Finset (Columns m)) (k j u : ℕ)
    (ht : ∀ v ∈ s, entropy (summed k j) (empirical v) ≤ (u:ℝ) / 100000) :
    (s.image (fun v i => sumValue k j (v i))).card ^ 100000 ≤ price m u := by
  refine (Nat.pow_le_pow_left (values_le s k j) _).trans ?_
  have h : Fintype.card (Set.range (sumValue k j)) ≤ Fintype.card Column ^ 2 := by
    refine (Fintype.card_range_le _).trans ?_
    have hpos : 0 < Fintype.card Column := by
      exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by simp⟩⟩
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hpos
  refine le_trans ?_ (enlarge h)
  apply type_bound _ _ _ (by decide)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  rw [Fintype.card_fin]
  exact marginal_test _ _ _ (ht v hv)

theorem conditional_choices (s : Finset (Columns m)) (k j a b u : ℕ)
    (ht : ∀ v ∈ s, conditionalEntropy (summed k j) (summed a b) (empirical v) ≤ (u:ℝ) / 100000)
    (h : ∀ v ∈ s, ∀ w ∈ s, ∀ i, sumValue a b (v i) = sumValue a b (w i)) :
    (s.image (fun v i => sumValue k j (v i))).card ^ 100000 ≤ price m u := by
  obtain hs | ⟨v₀,h₀⟩ := s.eq_empty_or_nonempty
  · rw [hs, image_empty, card_empty, zero_pow (by decide)]
    exact Nat.zero_le _
  refine (Nat.pow_le_pow_left (values_le s k j) _).trans ?_
  have hp : Fintype.card (Set.range (sumValue a b)) * Fintype.card (Set.range (sumValue k j)) ≤
      Fintype.card Column ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (Fintype.card_range_le _) (Fintype.card_range_le _)
  refine le_trans ?_ (enlarge hp)
  apply conditional_type_bound (summed a b ∘ v₀) _ _ _ (by decide)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have he : summed a b ∘ v₀ = summed a b ∘ v :=
    funext fun i => Subtype.ext (h v₀ h₀ v hv i)
  rw [he]
  exact conditional_test _ _ _ _ (ht v hv)


/-- Unconditional charge for a free sequence at the chosen cut. -/
theorem block_choices (s : Finset (Columns m)) (hs : ∀ v ∈ s, typical v)
    (k j : ℕ) (hk : k ≤ 4) (hj : j < 16/2^k) :
    (s.image (fun v i => sumValue k j (v i))).card ^ 100000 ≤ price m (Bnum k) := by
  apply marginal_choices
  intro v hv
  let node : Nodes 5 := ⟨⟨k,by omega⟩,⟨j,hj⟩⟩
  have he : threshold (.block node) = (Bnum k : ℝ) / 100000 := by
    unfold node
    interval_cases k <;> norm_num [threshold,Bnum]
  rw [← he]
  exact ((hs v hv).2.2 (.block node)).le

/-- A free child of a fixed parent incurs the conditional charge. -/
theorem child_choices (s : Finset (Columns m)) (hs : ∀ v ∈ s, typical v)
    (k j : ℕ) (hk : k < 4) (hj : j < 16/2^k)
    (h : ∀ v ∈ s, ∀ w ∈ s, ∀ i, sumValue (k+1) (j/2) (v i) = sumValue (k+1) (j/2) (w i)) :
    (s.image (fun v i => sumValue k j (v i))).card ^ 100000 ≤ price m (Gnum k) := by
  refine conditional_choices s k j (k+1) (j/2) _ ?_ h
  intro v hv
  let node : Nodes 4 := ⟨⟨k,hk⟩,⟨j,hj⟩⟩
  have he : threshold (.child node) = (Gnum k : ℝ) / 100000 := by
    unfold node
    interval_cases k <;> norm_num [threshold,Gnum]
  rw [← he]
  exact ((hs v hv).2.2 (.child node)).le

/-- The extra cut available when the entire total sequence is fixed. -/
theorem given_choices (s : Finset (Columns m)) (hs : ∀ v ∈ s, typical v)
    (j : ℕ) (hj : j < 16)
    (h : ∀ v ∈ s, ∀ w ∈ s, ∀ i, sumValue 4 0 (v i) = sumValue 4 0 (w i)) :
    (s.image (fun v i => sumValue 0 j (v i))).card ^ 100000 ≤ price m 36027 := by
  refine conditional_choices s 0 j 4 0 _ ?_ h
  intro v hv
  simpa only [statistic, threshold, Nat.cast_ofNat] using ((hs v hv).2.2 (.given ⟨j,hj⟩)).le

set_option pp.fullNames true
#print axioms marginal_test
#print axioms conditional_test
#print axioms marginal_choices
#print axioms conditional_choices
#print axioms block_choices
#print axioms child_choices
#print axioms given_choices

end
end PESS.ClassicalBridge.Matrices.Fibre
