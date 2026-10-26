module

public import PESS.CompactWordKey
public import PESS.MainResourceBounds

@[expose] public section

/-! A word width computed only from compact input lengths, with all ranges proved. -/

namespace PESS.CompactWordWidth

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure StabilityProfile CompactWordArithmetic CompactWordKey

variable {m q : ℕ} [NeZero q]

set_option maxHeartbeats 2500000

def parameter (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) : ℕ :=
  m + MainResourceBounds.digitBits (rightRadix d i h) + q.size + h.size + (d i).size + N.size + 20

def width (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) : ℕ := 4 * parameter (q := q) d i h N

theorem parameter_pos (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    20 ≤ parameter (q := q) d i h N := by unfold parameter; omega

theorem width_large (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    1 < width (q := q) d i h N := by have := parameter_pos (q := q) d i h N; unfold width; omega

instance width_neZero (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    NeZero (width (q := q) d i h N) := ⟨by have := width_large (q := q) d i h N; omega⟩

theorem right_positive (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) (i : Fin m) (h : ℕ) :
    ∀ j, 1 ≤ rightRadix d i h j := by
  intro j
  unfold rightRadix
  split_ifs
  · omega
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact hd j

theorem radix_le_population (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) (j : Fin m) :
    d j ≤ boxPopulation d :=
  Finset.single_le_prod (fun j _ => hd j) (Finset.mem_univ j)

theorem place_le_population (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) (j : Fin m) :
    place d j ≤ boxPopulation d :=
  Finset.prod_le_univ_prod_of_one_le hd

theorem base_bounds (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    let P := parameter (q := q) d i h N
    m ≤ 2 ^ P ∧ boxPopulation (rightRadix d i h) ≤ 2 ^ P ∧
      q < 2 ^ P ∧ h < 2 ^ P ∧ d i < 2 ^ P ∧ N < 2 ^ P := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold parameter; omega))
  · exact (MainResourceBounds.population_le_pow_digitBits _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold parameter; omega))
  · exact (Nat.lt_size_self q).trans_le (Nat.pow_le_pow_right (by decide) (by unfold parameter; omega))
  · exact (Nat.lt_size_self h).trans_le (Nat.pow_le_pow_right (by decide) (by unfold parameter; omega))
  · exact (Nat.lt_size_self (d i)).trans_le (Nat.pow_le_pow_right (by decide) (by unfold parameter; omega))
  · exact (Nat.lt_size_self N).trans_le (Nat.pow_le_pow_right (by decide) (by unfold parameter; omega))

theorem smaller_power (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    2 ^ (3 * parameter (q := q) d i h N) < 2 ^ width (q := q) d i h N := by
  apply Nat.pow_lt_pow_right (by decide)
  have := parameter_pos (q := q) d i h N
  unfold width
  omega

theorem base_power_le (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    2 ^ parameter (q := q) d i h N ≤ 2 ^ (3 * parameter (q := q) d i h N) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem rank_fit (d : Fin m → ℕ) (i : Fin m) (h N r : ℕ)
    (hr : r < 2 * boxPopulation (rightRadix d i h)) :
    r < 2 ^ width (q := q) d i h N := by
  have hb := (base_bounds (q := q) d i h N).2.1
  have hp := parameter_pos (q := q) d i h N
  have hh : 2 * boxPopulation (rightRadix d i h) ≤ 2 ^ (parameter (q := q) d i h N + 1) := by
    rw [pow_succ]
    omega
  exact (hr.trans_le hh).trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem table_fit (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    N + 1 < 2 ^ width (q := q) d i h N := by
  have hb := (base_bounds (q := q) d i h N).2.2.2.2.2
  exact (show N + 1 ≤ 2 ^ parameter (q := q) d i h N by omega).trans_lt
    ((base_power_le (q := q) d i h N).trans_lt (smaller_power (q := q) d i h N))

theorem items_fit (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀ j, 1 ≤ d j)
    (i : Fin m) (h N : ℕ) :
    ∀ item ∈ items d a i h, item.place < 2 ^ width (q := q) d i h N ∧
      item.radix < 2 ^ width (q := q) d i h N := by
  intro item hi
  simp only [items, List.mem_ofFn] at hi
  obtain ⟨j, rfl⟩ := hi
  have hd' := right_positive d hd i h
  have hb := (base_bounds (q := q) d i h N).2.1
  have hf := (base_power_le (q := q) d i h N).trans_lt (smaller_power (q := q) d i h N)
  exact ⟨((place_le_population _ hd' j).trans hb).trans_lt hf,
    ((radix_le_population _ hd' j).trans hb).trans_lt hf⟩

theorem sum_fit (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀ j, 1 ≤ d j)
    (i : Fin m) (h N r : ℕ) :
    sumValue (items d a i h) r < 2 ^ width (q := q) d i h N := by
  have hd' := right_positive d hd i h
  have hs : sumValue (items d a i h) r ≤ m * boxPopulation (rightRadix d i h) * q := by
    rw [sumValue_eq]
    calc
      _ ≤ ∑ _j : Fin m, boxPopulation (rightRadix d i h) * q := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul
          ((Nat.mod_lt _ (by have := hd' j; omega)).le.trans (radix_le_population _ hd' j))
          (ZMod.val_lt _).le
      _ = _ := by simp; ring
  have hb := base_bounds (q := q) d i h N
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hb.1 hb.2.1) hb.2.2.1.le
  have he : 2 ^ parameter (q := q) d i h N * 2 ^ parameter (q := q) d i h N *
      2 ^ parameter (q := q) d i h N = 2 ^ (3 * parameter (q := q) d i h N) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  exact (hs.trans (hprod.trans_eq he)).trans_lt (smaller_power (q := q) d i h N)

theorem target_fit (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) (target : ZMod q) :
    target.val + q < 2 ^ width (q := q) d i h N := by
  have hq := (base_bounds (q := q) d i h N).2.2.1
  have ht := target.val_lt
  have hp := parameter_pos (q := q) d i h N
  have hs : target.val + q < 2 ^ (parameter (q := q) d i h N + 1) := by
    rw [pow_succ]
    omega
  exact hs.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem digit_fit (d : Fin m → ℕ) (i : Fin m) (h N : ℕ) :
    d i < 2 ^ width (q := q) d i h N :=
  (base_bounds (q := q) d i h N).2.2.2.2.1.trans_le
    ((base_power_le (q := q) d i h N).trans (smaller_power (q := q) d i h N).le)

theorem boundary_fit (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) (i : Fin m) (h N r : ℕ)
    (left : LowDigits d i h) :
    left.val i + h * CompactRightRank.digit d i h r i < 2 ^ width (q := q) d i h N := by
  let P := parameter (q := q) d i h N
  let T := 2 ^ P
  have hb := base_bounds (q := q) d i h N
  have hleft : left.val i < h := left.property.2.1
  have hr : CompactRightRank.digit d i h r i ≤ boxPopulation (rightRadix d i h) :=
    (Nat.mod_lt _ (by have := right_positive d hd i h i; omega)).le.trans
      (radix_le_population _ (right_positive d hd i h) i)
  have ht : 2 ≤ T := by
    change 2 ^ 1 ≤ 2 ^ P
    apply Nat.pow_le_pow_right (by decide)
    have := parameter_pos (q := q) d i h N
    dsimp [P]
    omega
  have hsum : left.val i + h * CompactRightRank.digit d i h r i ≤ T * T * T := by
    have hx : left.val i ≤ T := hleft.le.trans hb.2.2.2.1.le
    have hh : h ≤ T := hb.2.2.2.1.le
    have hz : CompactRightRank.digit d i h r i ≤ T := hr.trans hb.2.1
    have hm := Nat.mul_le_mul hh hz
    nlinarith
  have he : T * T * T = 2 ^ (3 * P) := by
    dsimp [T]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  exact (hsum.trans_eq he).trans_lt (smaller_power (q := q) d i h N)

theorem nat_signed_fit (d : Fin m → ℕ) (i : Fin m) (h N x : ℕ) (hx : x < q) :
    PESS.SignedWord.Fits (width (q := q) d i h N) (x : ℤ) := by
  have hp := parameter_pos (q := q) d i h N
  have hq := (base_bounds (q := q) d i h N).2.2.1
  have he : parameter (q := q) d i h N ≤ width (q := q) d i h N - 1 := by unfold width; omega
  have hn := (hx.trans hq).trans_le (Nat.pow_le_pow_right (by decide) he)
  refine ⟨(neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg x), ?_⟩
  exact_mod_cast hn

theorem keys_fit (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (j : Fin table.data.size) :
    PESS.SignedWord.Fits (width (q := q) d i h table.data.size) (keys d a i h table)[j] := by
  simp only [keys, Fin.getElem_fin, Vector.getElem_ofFn, ModularBoxSchedule.code]
  exact nat_signed_fit d i h table.data.size _ (ZMod.val_lt _)

theorem lookupKey_fit (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h N r : ℕ)
    (target : ZMod q) :
    PESS.SignedWord.Fits (width (q := q) d i h N) (lookupKey d a i h r target) :=
  nat_signed_fit d i h N _ (Nat.mod_lt _ (NeZero.pos q))

end PESS.CompactWordWidth
