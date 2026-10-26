module

public import PESS.KernelStructure

@[expose] public section

/-!
# Product domains and exact witness bounds for the modular kernel

The low-coordinate representation is explicitly equivalent to a genuine
product of finite digits. Its inclusion and sum bounds are proved for every
valid input, so the witness lifts need no externally supplied range oracle.
-/

open scoped BigOperators

namespace PESS.KernelDomain

open PESS.CarryCore PESS.KernelStructure PESS.StabilityFourier PESS.StabilityProfile

variable {m : ℕ}

abbrev LowProduct (d : Fin m → ℕ) (i : Fin m) (t : ℕ) :=
  (∀ h : Fin i.val, Fin (d (Fin.castLE i.is_lt.le h))) × Fin t

def lowCoordinates (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (u : LowProduct d i t) (h : Fin m) : ℕ :=
  if hh : h < i then (u.1 ⟨h.val, hh⟩).val else if h = i then u.2.val else 0

def lowFromProduct (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (u : LowProduct d i t) : LowDigits d i t := by
  refine ⟨lowCoordinates d i t u, ?_, ?_, ?_⟩
  · intro h hh
    simp only [lowCoordinates, dite_eq_left hh]
    exact (u.1 ⟨h.val, hh⟩).isLt
  · simp [lowCoordinates]
  · intro h hh
    simp [lowCoordinates, not_lt_of_ge (le_of_lt hh), ne_of_gt hh]

def lowToProduct (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (x : LowDigits d i t) : LowProduct d i t :=
  (fun h => ⟨x.val (Fin.castLE i.is_lt.le h), x.property.1 _ h.isLt⟩,
    ⟨x.val i, x.property.2.1⟩)

def lowEquiv (d : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    LowDigits d i t ≃ LowProduct d i t where
  toFun := lowToProduct d i t
  invFun := lowFromProduct d i t
  left_inv x := by
    apply Subtype.ext
    funext h
    by_cases hlo : h < i
    · simp [lowToProduct, lowFromProduct, lowCoordinates, hlo]
    · by_cases heq : h = i
      · subst h
        simp [lowToProduct, lowFromProduct, lowCoordinates]
      · have hhi : i < h := by omega
        simp [lowToProduct, lowFromProduct, lowCoordinates, hlo, heq, x.property.2.2 h hhi]
  right_inv u := by
    apply Prod.ext
    · funext h
      apply Fin.ext
      have hlo : Fin.castLE i.is_lt.le h < i := h.isLt
      simp [lowToProduct, lowFromProduct, lowCoordinates, hlo]
    · apply Fin.ext
      simp [lowToProduct, lowFromProduct, lowCoordinates]

instance lowDigitsFintype (d : Fin m → ℕ) (i : Fin m) (t : ℕ) : Fintype (LowDigits d i t) :=
  Fintype.ofEquiv (LowProduct d i t) (lowEquiv d i t).symm

instance digitBoxFintype (d : Fin m → ℕ) : Fintype (DigitBox d) :=
  Fintype.ofEquiv (∀ i, Fin (d i)) (PESS.MixedRadix.digitEquiv d).symm

theorem lowDigits_card (d : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    Fintype.card (LowDigits d i t) = place d i * t := by
  rw [Fintype.card_congr (lowEquiv d i t)]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  rw [PESS.MixedRadix.prefix_product]
  rfl

theorem digitBox_card (d : Fin m → ℕ) :
    Fintype.card (DigitBox d) = boxPopulation d := by
  rw [Fintype.card_congr (PESS.MixedRadix.digitEquiv d)]
  simp [boxPopulation, Fintype.card_pi]

def includeLow (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀ h, 1 ≤ d h) (htd : t ≤ d i) (x : LowDigits d i t) : DigitBox d := by
  refine ⟨x.val, ?_⟩
  intro h
  by_cases hlo : h < i
  · exact x.property.1 h hlo
  · by_cases heq : h = i
    · subst h
      exact lt_of_lt_of_le x.property.2.1 htd
    · have hhi : i < h := by omega
      rw [x.property.2.2 h hhi]
      exact lt_of_lt_of_le (by decide : 0 < 1) (hd h)

theorem includeLow_injective (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀ h, 1 ≤ d h) (htd : t ≤ d i) :
    Function.Injective (includeLow d i t hd htd) := by
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : DigitBox d => z.val) hxy)

/-- Every low-product input has an exactly bounded nonnegative integer sum. -/
theorem lowSum_bounds (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (x : LowDigits d i t) :
    0 ≤ weightedSum (fun h => (a h : ℤ)) x.val ∧
      weightedSum (fun h => (a h : ℤ)) x.val ≤ truncatedSpan d a i t := by
  constructor
  · apply Finset.sum_nonneg
    intro h hh
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have hterm (h : Fin m) : (a h : ℤ) * (x.val h : ℤ) ≤
        (if h < i then ((d h - 1 : ℕ) : ℤ) * (a h : ℤ) else 0) +
        (if h = i then ((t - 1 : ℕ) : ℤ) * (a h : ℤ) else 0) := by
      by_cases hlo : h < i
      · have hne : h ≠ i := ne_of_lt hlo
        rw [ite_eq_left hlo, ite_eq_right hne, add_zero]
        have hx : (x.val h : ℤ) ≤ ((d h - 1 : ℕ) : ℤ) := by
          have := x.property.1 h hlo
          omega
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg (a h))
      · rw [ite_eq_right hlo, zero_add]
        by_cases heq : h = i
        · rw [ite_eq_left heq]
          subst h
          have hx : (x.val i : ℤ) ≤ ((t - 1 : ℕ) : ℤ) := by
            have := x.property.2.1
            omega
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg (a i))
        · rw [ite_eq_right heq]
          have hhi : i < h := by omega
          rw [x.property.2.2 h hhi]
          simp
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun h hh => hterm h)
    simpa [weightedSum, Finset.sum_add_distrib, truncatedSpan, prefixSpan, prefixSum,
      Finset.sum_filter] using hs

theorem fullSum_bounds (d a : Fin m → ℕ) (x : DigitBox d) :
    0 ≤ weightedSum (fun h => (a h : ℤ)) x.val ∧
      weightedSum (fun h => (a h : ℤ)) x.val ≤ (boxSpan d a : ℤ) := by
  let hx := PESS.MixedRadix.digitEquiv d x
  have hval : weightedSum (fun h => (a h : ℤ)) x.val = (boxValue d a hx : ℤ) := by
    simp [weightedSum, boxValue, hx, PESS.MixedRadix.digitEquiv]
  rw [hval]
  constructor
  · exact Int.natCast_nonneg _
  · exact_mod_cast boxValue_le_span d a hx

end PESS.KernelDomain
