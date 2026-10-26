module

public import PESS.CorePartition

@[expose] public section

open scoped BigOperators

namespace PESS.CorePartition

open PESS.CarryCore PESS.MixedRadix PESS.MixedRadixCarry PESS.KernelStructure
open PESS.KernelDomain PESS.KernelLifting PESS.StabilityFourier PESS.StabilityProfile

variable {m : ℕ}

/-- The first coordinate allowed to carry is the crossing coordinate. -/
theorem macro_consecutive (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) (q r : MacroBox d i b)
    (hstep : (rankEquiv (macroRadix d i b.k) r).val =
      (rankEquiv (macroRadix d i b.k) q).val + 1) :
    ∃ j : Fin m, i ≤ j ∧ q.val j + 1 < macroRadix d i b.k j ∧
      (∀ h, h < j → q.val h = macroRadix d i b.k h - 1) ∧
      r.val = incrementCoords q.val j := by
  obtain ⟨j, hj, hmax, heq⟩ := consecutive_carry (macroRadix d i b.k)
    (macro_positive d hd i b) q r hstep
  refine ⟨j, ?_, hj, hmax, heq⟩
  by_contra hnot
  have hlt : j < i := by omega
  simp only [macroRadix, ite_eq_left hlt] at hj
  omega

theorem reference_selector (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i j : Fin m) (s : ℕ) (hij : i < j) (hs : 1 ≤ s) (hsd : s ≤ d i) :
    selectorWeight (fun h => (place d h : ℤ)) d i j s = ((place d i * s : ℕ) : ℤ) := by
  have h := selector_deviation_bound d (place d) hd i j s hij hs hsd
  have hA : A d (place d) = 0 := by simp [A_formula, eta]
  rw [hA] at h
  have hz := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  omega

theorem base_internal_step (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (hr : r.val = incrementCoords q.val i) :
    baseRank d i b r = baseRank d i b q + ((place d i * b.t : ℕ) : ℤ) := by
  have heach : ∀ h : Fin m,
      (place d h : ℤ) * (base d i b r h : ℤ) -
        (place d h : ℤ) * (base d i b q h : ℤ) =
      if h = i then ((place d i * b.t : ℕ) : ℤ) else 0 := by
    intro h
    by_cases hlo : h < i
    · have hne : h ≠ i := ne_of_lt hlo
      simp [base, hlo, hne]
    · by_cases heq : h = i
      · subst h
        have hir := congrFun hr i
        simp only [incrementCoords, lt_self_iff_false, ite_false, ite_true] at hir
        simp only [base, lt_self_iff_false, ite_false, ite_true, hir]
        push_cast
        ring
      · have hhi : ¬h < i := hlo
        have hh := congrFun hr h
        simp only [incrementCoords, ite_eq_right hlo, ite_eq_right heq] at hh
        simp only [base, ite_eq_right hlo, ite_eq_right heq, hh, sub_self]
  have hs : baseRank d i b r - baseRank d i b q = ((place d i * b.t : ℕ) : ℤ) := by
    unfold baseRank weightedSum
    rw [← Finset.sum_sub_distrib]
    simp_rw [heach]
    simp
  omega

theorem base_carry_identity (d : Fin m → ℕ) (i j : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (hij : i < j)
    (hmax : ∀h, h < j → q.val h = macroRadix d i b.k h - 1)
    (hr : r.val = incrementCoords q.val j) :
    (fun h => base d i b r h + beforeOffset d i j b.s h) =
      (fun h => base d i b q h + afterOffset j h) := by
  have hqi : q.val i = b.k - 1 := by
    simpa only [macroRadix, lt_self_iff_false, ite_false, ite_true] using hmax i hij
  have hspan : d i - b.s = (b.k - 1) * b.t := by
    have hk := b.k_pos
    have hs := b.split
    have hss := (scale_sizes b).2.2.2
    dsimp [Scale.s] at *
    have hkm : b.k - 1 + 1 = b.k := by omega
    have hsub : d i - (b.t + b.r) + (b.t + b.r) = d i := Nat.sub_add_cancel hss
    nlinarith
  funext h
  have hrv := congrFun hr h
  by_cases hlo : h < i
  · have hnj : h ≠ j := ne_of_lt (lt_trans hlo hij)
    have hni : h ≠ i := ne_of_lt hlo
    have hnot : ¬i < h := by omega
    simp [base, hlo, beforeOffset, afterOffset, hni, hnj, hnot]
  · by_cases hei : h = i
    · subst h
      have hne : i ≠ j := ne_of_lt hij
      simp only [incrementCoords, ite_eq_left hij] at hrv
      simp [base, beforeOffset, afterOffset, hne, hrv, hqi, hspan]
    · have hhi : i < h := by omega
      by_cases hmid : h < j
      · have hnj : h ≠ j := ne_of_lt hmid
        have hq := hmax h hmid
        simp only [macroRadix, ite_eq_right hlo, ite_eq_right hei] at hq
        simp only [incrementCoords, ite_eq_left hmid] at hrv
        simp [base, hlo, hei, beforeOffset, afterOffset, hhi, hmid, hnj, hrv, hq]
      · by_cases hej : h = j
        · subst h
          have hni : j ≠ i := ne_of_gt hij
          have hnot : ¬j < i := by omega
          simp only [incrementCoords, lt_self_iff_false, ite_false, ite_true] at hrv
          simp [base, hnot, hni, beforeOffset, afterOffset, hrv]
        · simp only [incrementCoords, ite_eq_right hmid, ite_eq_right hej] at hrv
          simp [base, hlo, hei, beforeOffset, afterOffset, hmid, hej, hrv]

theorem base_carry_step (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i j : Fin m) (b : Scale d i) (q r : MacroBox d i b) (hij : i < j)
    (hmax : ∀h, h < j → q.val h = macroRadix d i b.k h - 1)
    (hr : r.val = incrementCoords q.val j) :
    baseRank d i b r = baseRank d i b q + ((place d i * b.s : ℕ) : ℤ) := by
  have heq := congrArg (weightedSum (fun h => (place d h : ℤ)))
    (base_carry_identity d i j b q r hij hmax hr)
  simp only [weightedSum_add, weightedSum_afterOffset] at heq
  have hs := scale_sizes b
  have hc := reference_selector d hd i j b.s hij (by omega) hs.2.2.2
  unfold selectorWeight at hc
  change baseRank d i b r + _ = baseRank d i b q + _ at heq
  dsimp only at hc
  linarith

/-- Actual consecutive macro blocks are adjacent rank intervals; their
starting ranks differ by the exact cardinality of the first block. -/
theorem baseRank_step (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (q r : MacroBox d i b)
    (hstep : (rankEquiv (macroRadix d i b.k) r).val =
      (rankEquiv (macroRadix d i b.k) q).val + 1) :
    baseRank d i b r = baseRank d i b q + ((place d i * width d i b q : ℕ) : ℤ) := by
  obtain ⟨j, hij, hj, hmax, hr⟩ := macro_consecutive d
    (fun h => le_trans (by decide) (hd h)) i b q r hstep
  by_cases heq : i = j
  · subst j
    have hqi : q.val i + 1 < b.k := by
      simpa only [macroRadix, lt_self_iff_false, ite_false, ite_true] using hj
    simp only [width, ite_eq_left hqi]
    exact base_internal_step d i b q r hr
  · have hlt : i < j := by omega
    have hqi : q.val i = b.k - 1 := by
      simpa only [macroRadix, lt_self_iff_false, ite_false, ite_true] using hmax i hlt
    have hk := b.k_pos
    have hn : ¬q.val i + 1 < b.k := by omega
    simp only [width, ite_eq_right hn]
    exact base_carry_step d hd i j b q r hlt hmax hr

end PESS.CorePartition
