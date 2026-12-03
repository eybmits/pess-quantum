module

public import PESS.CorePartitionStep

@[expose] public section

open scoped BigOperators

namespace PESS.CorePartition

open PESS.CarryCore PESS.MixedRadix PESS.MixedRadixCarry PESS.KernelStructure
open PESS.KernelDomain PESS.KernelLifting PESS.StabilityFourier PESS.StabilityProfile
open PESS.CoreFamily

variable {m : ℕ}

def blockCount (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) : ℕ :=
  boxPopulation (macroRadix d i b.k)

def nthMacro (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (n : ℕ) (hn : n < blockCount d i b) : MacroBox d i b :=
  (rankEquiv (macroRadix d i b.k)).symm ⟨n, hn⟩

@[simp] theorem nthMacro_rank (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (n : ℕ) (hn : n < blockCount d i b) :
    (rankEquiv (macroRadix d i b.k) (nthMacro d i b n hn)).val = n := by
  simp [nthMacro]

def nthBlock (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (n : ℕ) : Finset (DigitBox d) :=
  if hn : n < blockCount d i b then block d i b (nthMacro d i b n hn) else ∅

@[simp] theorem nthBlock_eq (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (n : ℕ) (hn : n < blockCount d i b) :
    nthBlock d i b n = block d i b (nthMacro d i b n hn) := by
  simp only [nthBlock, dite_eq_left hn]

@[simp] theorem nthBlock_outside (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (n : ℕ) (hn : blockCount d i b ≤ n) : nthBlock d i b n = ∅ := by
  simp only [nthBlock, dite_eq_right (not_lt.mpr hn)]

theorem nthBlock_disjoint (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (n l : ℕ) (hnl : n < l) : Disjoint (nthBlock d i b n) (nthBlock d i b l) := by
  by_cases hn : n < blockCount d i b
  · by_cases hl : l < blockCount d i b
    · rw [nthBlock_eq d i b n hn, nthBlock_eq d i b l hl]
      apply blocks_disjoint
      intro he
      have h := congrArg (fun q => (rankEquiv (macroRadix d i b.k) q).val) he
      simp only [nthMacro_rank] at h
      omega
    · rw [nthBlock_outside d i b l (by omega)]; simp
  · rw [nthBlock_outside d i b n (by omega)]; simp

theorem nthBlock_cover (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) :
    prefixUnion (nthBlock d i b) (blockCount d i b) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  let q := address d i b x
  let n := (rankEquiv (macroRadix d i b.k) q).val
  have hn : n < blockCount d i b := (rankEquiv (macroRadix d i b.k) q).isLt
  have heq : nthMacro d i b n hn = q := by
    apply (rankEquiv (macroRadix d i b.k)).injective
    apply Fin.ext
    simp only [nthMacro_rank]
    rfl
  apply Finset.mem_biUnion.mpr
  refine ⟨n, Finset.mem_range.mpr hn, ?_⟩
  rw [nthBlock_eq d i b n hn, heq]
  exact address_mem d i b x

theorem baseRank_gap (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (n : ℕ) (hn : n < blockCount d i b) :
    ∀ l : ℕ, ∀ hl : l < blockCount d i b, n ≤ l →
      baseRank d i b (nthMacro d i b n hn) +
        ((l - n : ℕ) : ℤ) * ((place d i * b.t : ℕ) : ℤ) ≤
      baseRank d i b (nthMacro d i b l hl) := by
  intro l
  induction l with
  | zero =>
      intro hl hnl
      have hn0 : n = 0 := by omega
      subst n
      simp
  | succ l ih =>
      intro hl hnl
      by_cases heq : n = l + 1
      · subst n; simp
      · have hnl0 : n ≤ l := by omega
        have hl0 : l < blockCount d i b := by omega
        have hprev := ih hl0 hnl0
        have hstep := baseRank_step d hd i b
          (nthMacro d i b l hl0) (nthMacro d i b (l + 1) hl) (by simp)
        have hwidth := (width_bounds d i b (nthMacro d i b l hl0)).1
        have hsize : place d i * b.t ≤ place d i * width d i b (nthMacro d i b l hl0) :=
          Nat.mul_le_mul_left (place d i) hwidth
        have hsizeZ : ((place d i * b.t : ℕ) : ℤ) ≤
            ((place d i * width d i b (nthMacro d i b l hl0) : ℕ) : ℤ) := by exact_mod_cast hsize
        have hdiff : ((l + 1 - n : ℕ) : ℤ) = ((l - n : ℕ) : ℤ) + 1 := by omega
        rw [hdiff]
        nlinarith

theorem nthBlock_only_adjacent (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (hlarge : A d a < ((place d i * b.t : ℕ) : ℤ)) :
    OnlyAdjacent (fun n => (nthBlock d i b n).image
      (fun x => weightedSum (fun h => (a h : ℤ)) x.val)) := by
  intro n l hgap
  dsimp only
  by_cases hn : n < blockCount d i b
  · by_cases hl : l < blockCount d i b
    · apply Finset.disjoint_left.mpr
      intro v hvn hvl
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hvn
      obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp hvl
      rw [nthBlock_eq d i b n hn] at hx
      rw [nthBlock_eq d i b l hl] at hy
      have hn1 : n + 1 < blockCount d i b := by omega
      have hstep := baseRank_step d hd i b
        (nthMacro d i b n hn) (nthMacro d i b (n + 1) hn1) (by simp)
      have hg := baseRank_gap d hd i b (n + 1) hn1 l hl (by omega)
      obtain ⟨_, hxr⟩ := block_rank_interval d (fun h => le_trans (by decide) (hd h)) i b _ x hx
      obtain ⟨hyr, _⟩ := block_rank_interval d (fun h => le_trans (by decide) (hd h)) i b _ y hy
      have hdiff : (1 : ℤ) ≤ ((l - (n + 1) : ℕ) : ℤ) := by omega
      have hL0 : (0 : ℤ) ≤ ((place d i * b.t : ℕ) : ℤ) := Int.natCast_nonneg _
      have hrank := PESS.RankWindow.mixed_rank_close d (fun h => (a h : ℤ)) x y (hxv.trans hyv.symm)
      rw [← PESS.StabilityOrdering.deviation_eq_amplitude] at hrank
      change |PESS.RankWindow.mixedRank d x - PESS.RankWindow.mixedRank d y| ≤ A d a at hrank
      have hranklo := (abs_le.mp hrank).1
      nlinarith
    · rw [nthBlock_outside d i b l (by omega), Finset.image_empty]; simp
  · rw [nthBlock_outside d i b n (by omega), Finset.image_empty]; simp

theorem block_count_bound (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) :
    blockCount d i b * (place d i * b.t) ≤ boxPopulation d := by
  have hc := prefixUnion_card_disjoint (nthBlock d i b) (blockCount d i b)
    (nthBlock_disjoint d i b)
  rw [nthBlock_cover, Finset.card_univ, PESS.KernelDomain.digitBox_card] at hc
  calc
    blockCount d i b * (place d i * b.t) =
        ∑ n ∈ Finset.range (blockCount d i b), place d i * b.t := by simp
    _ ≤ ∑ n ∈ Finset.range (blockCount d i b), (nthBlock d i b n).card := by
      apply Finset.sum_le_sum
      intro n hn
      rw [nthBlock_eq d i b n (Finset.mem_range.mp hn), block_card]
      exact Nat.mul_le_mul_left _ (width_bounds d i b _).1
    _ = boxPopulation d := hc.symm

/-- Applied to the actual partition, the chain theorem provides an actual
adjacent pair whose excess is at least the global average. -/
theorem actual_dense_edge (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (hlarge : A d a < ((place d i * b.t : ℕ) : ℤ))
    (hK : 2 ≤ blockCount d i b) :
    ∃ n < blockCount d i b - 1,
      totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) ≤
        (blockCount d i b - 1) * excess (fun x => weightedSum (fun h => (a h : ℤ)) x.val)
          (nthBlock d i b n ∪ nthBlock d i b (n + 1)) := by
  have hplus : blockCount d i b - 1 + 1 = blockCount d i b := by omega
  obtain ⟨n, hn, hE⟩ := exists_dense_edge (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val)
    (nthBlock d i b) (blockCount d i b - 1) (by omega)
    (nthBlock_disjoint d i b) (nthBlock_only_adjacent d a hd i b hlarge)
  rw [hplus, nthBlock_cover] at hE
  exact ⟨n, hn, hE⟩

end PESS.CorePartition
