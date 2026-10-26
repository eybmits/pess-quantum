module

public import PESS.KernelConstruction

@[expose] public section

open scoped BigOperators

namespace PESS.MixedRadixCarry

open PESS.CarryCore PESS.MixedRadix PESS.KernelStructure PESS.StabilityFourier PESS.StabilityProfile

variable {m : ℕ}

def incrementCoords (x : Fin m → ℕ) (j : Fin m) (h : Fin m) : ℕ :=
  if h < j then 0 else if h = j then x h + 1 else x h

theorem increment_valid (d : Fin m → ℕ) (hd : ∀ h, 1 ≤ d h)
    (x : DigitBox d) (j : Fin m) (hj : x.val j + 1 < d j) :
    ∀ h, incrementCoords x.val j h < d h := by
  intro h
  unfold incrementCoords
  split_ifs with hlt heq
  · exact lt_of_lt_of_le (by decide) (hd h)
  · subst h; exact hj
  · exact x.property h

def increment (d : Fin m → ℕ) (hd : ∀ h, 1 ≤ d h)
    (x : DigitBox d) (j : Fin m) (hj : x.val j + 1 < d j) : DigitBox d :=
  ⟨incrementCoords x.val j, increment_valid d hd x j hj⟩

theorem increment_rank (d : Fin m → ℕ) (hd : ∀ h, 1 ≤ d h)
    (x : DigitBox d) (j : Fin m) (hj : x.val j + 1 < d j)
    (hmax : ∀ h, h < j → x.val h = d h - 1) :
    PESS.RankWindow.mixedRank d (increment d hd x j hj) =
      PESS.RankWindow.mixedRank d x + 1 := by
  have heach : ∀ h : Fin m,
      (place d h : ℤ) * (incrementCoords x.val j h : ℤ) -
        (place d h : ℤ) * (x.val h : ℤ) =
      (if h = j then (place d j : ℤ) else 0) -
        (if h < j then ((d h - 1 : ℕ) : ℤ) * (place d h : ℤ) else 0) := by
    intro h
    by_cases hlt : h < j
    · have hne : h ≠ j := ne_of_lt hlt
      simp [incrementCoords, hlt, hne, hmax h hlt, mul_comm]
    · by_cases heq : h = j
      · subst h
        simp [incrementCoords, Nat.cast_add, mul_add]
      · simp [incrementCoords, hlt, heq]
  have heq : PESS.RankWindow.mixedRank d (increment d hd x j hj) -
      PESS.RankWindow.mixedRank d x = 1 := by
    change (∑ h, (place d h : ℤ) * (incrementCoords x.val j h : ℤ)) -
      (∑ h, (place d h : ℤ) * (x.val h : ℤ)) = 1
    rw [← Finset.sum_sub_distrib]
    simp_rw [heach]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hp := prefix_reference_span d hd j
    simp only [prefixSum, Finset.sum_filter] at hp
    omega
  omega

def available (d : Fin m → ℕ) (x : DigitBox d) : Finset (Fin m) :=
  Finset.univ.filter (fun h => x.val h + 1 < d h)

theorem available_nonempty (d : Fin m → ℕ) (hd : ∀ h, 1 ≤ d h)
    (x : DigitBox d) (hx : (rankEquiv d x).val + 1 < boxPopulation d) :
    (available d x).Nonempty := by
  by_contra he
  have hall : ∀ h, x.val h = d h - 1 := by
    intro h
    have hn : ¬ x.val h + 1 < d h := by
      intro ha
      exact he ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, ha⟩⟩
    have hp := x.property h
    omega
  have hr : (rankEquiv d x).val = boxSpan d (place d) := by
    have hz := rankEquiv_eq_mixedRank d x
    change ((rankEquiv d x).val : ℤ) = ∑ h, (place d h : ℤ) * (x.val h : ℤ) at hz
    simp_rw [hall] at hz
    have hb : (boxSpan d (place d) : ℤ) =
        ∑ h, (place d h : ℤ) * ((d h - 1 : ℕ) : ℤ) := by
      simp [boxSpan, mul_comm]
    rw [← hb] at hz
    exact_mod_cast hz
  have hspan := full_reference_span d hd
  omega

/-- Every pair of consecutive valid mixed-radix ranks has one genuine
carry coordinate. All lower digits reset, that digit increments, and
higher digits are unchanged. -/
theorem consecutive_carry (d : Fin m → ℕ) (hd : ∀ h, 1 ≤ d h)
    (x y : DigitBox d)
    (hxy : (rankEquiv d y).val = (rankEquiv d x).val + 1) :
    ∃ j : Fin m, x.val j + 1 < d j ∧
      (∀ h, h < j → x.val h = d h - 1) ∧
      y.val = incrementCoords x.val j := by
  have hx : (rankEquiv d x).val + 1 < boxPopulation d := by
    rw [← hxy]
    exact (rankEquiv d y).isLt
  let j := (available d x).min' (available_nonempty d hd x hx)
  have hjmem : j ∈ available d x := Finset.min'_mem _ _
  have hj : x.val j + 1 < d j := (Finset.mem_filter.mp hjmem).2
  have hmax : ∀ h, h < j → x.val h = d h - 1 := by
    intro h hlt
    have hn : ¬ x.val h + 1 < d h := by
      intro ha
      have hle : j ≤ h := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ha⟩)
      omega
    have hp := x.property h
    omega
  have hy : y = increment d hd x j hj := by
    apply mixedRank_injective d
    rw [increment_rank d hd x j hj hmax, ← rankEquiv_eq_mixedRank,
      ← rankEquiv_eq_mixedRank, hxy]
    simp
  exact ⟨j, hj, hmax, congrArg Subtype.val hy⟩

end PESS.MixedRadixCarry
