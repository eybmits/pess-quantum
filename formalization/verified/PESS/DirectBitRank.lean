module

public import PESS.CountingBitSplit
public import PESS.SignedBitCoordinateWord
public import PESS.CompactRightRank

@[expose] public section

/-! Explicit pair ranks and signed bit-additive keys for the dense direct search. -/

namespace PESS.DirectBitRank

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure CountingBitAdditive CountingBitSplit CountingBitBridge

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

def fullRank (program : CountingBitAdditive.Program) :
    InputBox program ≃ Fin (Fintype.card (InputBox program)) :=
  (finPiFinEquiv (n := radix program)).trans (finCongr (population_eq_card program))

def pairRank (program : CountingBitAdditive.Program) (i : Dim program) (h : ℕ) :
    (InputBox program × Right (radix program) i h) ≃
      Fin (Fintype.card (InputBox program × Right (radix program) i h)) :=
  ((Equiv.prodCongr (fullRank program) (CompactRightRank.rank (radix program) i h)).trans
    finProdFinEquiv).trans (finCongr (Fintype.card_prod _ _).symm)

theorem pairRank_fst (program : CountingBitAdditive.Program) (i : Dim program) (h : ℕ)
    (u : InputBox program × Right (radix program) i h) :
    (pairRank program i h u).val / Fintype.card (Right (radix program) i h) =
      (fullRank program u.1).val := by
  have hpos := right_population_pos (radix program) (radix_positive program) i h
  change ((CompactRightRank.rank (radix program) i h u.2).val +
    Fintype.card (Right (radix program) i h) * (fullRank program u.1).val) /
      Fintype.card (Right (radix program) i h) = _
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (CompactRightRank.rank (radix program) i h u.2).isLt]
  omega

theorem pairRank_snd (program : CountingBitAdditive.Program) (i : Dim program) (h : ℕ)
    (u : InputBox program × Right (radix program) i h) :
    (pairRank program i h u).val % Fintype.card (Right (radix program) i h) =
      (CompactRightRank.rank (radix program) i h u.2).val := by
  change ((CompactRightRank.rank (radix program) i h u.2).val +
    Fintype.card (Right (radix program) i h) * (fullRank program u.1).val) %
      Fintype.card (Right (radix program) i h) = _
  simp [Nat.add_mod, Nat.mod_eq_of_lt (CompactRightRank.rank (radix program) i h u.2).isLt]

def coord {m : ℕ} (d : Fin m → ℕ) (r : ℕ) (j : Fin m) : ℕ := r / place d j % d j

theorem fullRank_coord (program : CountingBitAdditive.Program) (x : InputBox program) (j : Dim program) :
    coord (radix program) (fullRank program x).val j = (x j).val := by
  have he := congrArg (fun f => (f j).val) (finPiFinEquiv.symm_apply_apply x)
  change (((finPiFinEquiv x).val / (∏ k : Fin j.val, radix program (Fin.castLE j.isLt.le k))) %
    radix program j) = _ at he
  rw [MixedRadix.prefix_product] at he
  exact he

def coordinateTerms {m : ℕ} (d : Fin m → ℕ) (j : Fin m) (ell : ℕ) (c : ℕ → ℤ) :
    List SignedBitCoordinateWord.Term :=
  List.ofFn (fun bit : Fin ell => ⟨place d j, d j, bit.val, c bit.val⟩)

theorem coordinateTerms_value {m : ℕ} (d : Fin m → ℕ) (j : Fin m) (ell : ℕ) (c : ℕ → ℤ) (r : ℕ) :
    SignedBitCoordinateWord.value (coordinateTerms d j ell c) r =
      CompactBitSplit.bitValue ell c (coord d r j) := by
  simp only [SignedBitCoordinateWord.value, coordinateTerms, List.map_ofFn, List.sum_ofFn,
    SignedBitCoordinateWord.Term.value, CompactBitSplit.bitValue, coord]
  exact Fin.sum_univ_eq_sum_range
    (fun b => if (r / place d j % d j).testBit b then c b else 0) ell

def fullTerms (program : CountingBitAdditive.Program) : List SignedBitCoordinateWord.Term :=
  (List.ofFn (fun j : Dim program =>
    coordinateTerms (radix program) j (digit program j).length (coefficient (digit program j)))).flatten

def rightTerms (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ) :
    List SignedBitCoordinateWord.Term :=
  (List.ofFn (fun j : Dim program =>
    if i < j then coordinateTerms (rightRadix (radix program) i h) j
      (digit program j).length (coefficient (digit program j))
    else if j = i then coordinateTerms (rightRadix (radix program) i h) j
      ((digit program i).length - k) (fun b => coefficient (digit program i) (k + b)) else [])).flatten

theorem value_flatten (rows : List (List SignedBitCoordinateWord.Term)) (r : ℕ) :
    SignedBitCoordinateWord.value rows.flatten r = (rows.map (fun row => SignedBitCoordinateWord.value row r)).sum := by
  simp [SignedBitCoordinateWord.value, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]

theorem fullTerms_value (program : CountingBitAdditive.Program) (x : InputBox program) :
    SignedBitCoordinateWord.value (fullTerms program) (fullRank program x).val = key program x := by
  rw [fullTerms, value_flatten, List.map_ofFn, List.sum_ofFn, key_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [Function.comp_def]
  rw [coordinateTerms_value, fullRank_coord]
  exact (placeKey_eq_bitValue (digit program j) (x j).val
    ((x j).isLt.trans_le (radix_bit_bound program j))).symm

theorem rightTerms_value (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) (r : Right (radix program) i h) :
    SignedBitCoordinateWord.value (rightTerms program i h k)
      (CompactRightRank.rank (radix program) i h r).val =
        (fixedSplit program i h k hh hk).rightKey r := by
  rw [rightTerms, value_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def]
  change _ = generalRight (digitFunction program) i
    (CompactBitSplit.bitValue ((digit program i).length - k)
      (fun j => coefficient (digit program i) (k + j))) r.val
  unfold generalRight
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hji : i < j
  · simp only [hji, ↓reduceIte, coordinateTerms_value]
    change CompactBitSplit.bitValue _ _
      (CompactRightRank.digit (radix program) i h (CompactRightRank.rank (radix program) i h r).val j) = _
    rw [CompactRightRank.digit_rank]
    have hr : r.val j < radix program j := by
      have hz := r.property j
      simpa [rightRadix, not_lt_of_ge hji.le, ne_of_gt hji] using hz
    exact (placeKey_eq_bitValue _ _ (hr.trans_le (radix_bit_bound program j))).symm
  · by_cases he : j = i
    · subst j
      simp only [lt_self_iff_false, ↓reduceIte, coordinateTerms_value]
      exact congrArg (CompactBitSplit.bitValue _ _) (CompactRightRank.digit_rank (radix program) i h r i)
    · simp [hji, he, SignedBitCoordinateWord.value]

def naturalRank {m : ℕ} (d : Fin m → ℕ) (x : Fin m → ℕ) : ℕ := ∑ j, place d j * x j

theorem fullRank_natural (program : CountingBitAdditive.Program) (x : InputBox program) :
    (fullRank program x).val = naturalRank (radix program) (fun j => (x j).val) := by
  change (finPiFinEquiv x).val = _
  rw [finPiFinEquiv_apply]
  unfold naturalRank
  apply Finset.sum_congr rfl
  intro j hj
  change (x j).val * (∏ k : Fin j.val, radix program (Fin.castLE j.isLt.le k)) = _
  rw [MixedRadix.prefix_product]
  exact Nat.mul_comm _ _

def rightRankWeight {m : ℕ} (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (j : Fin m) : ℕ :=
  if j < i then 0 else if j = i then h * place d i else place d j

def rankItems {m : ℕ} (d : Fin m → ℕ) (i : Fin m) (h : ℕ) : List CompactWordArithmetic.Item :=
  List.ofFn (fun j => ⟨place (rightRadix d i h) j, rightRadix d i h j, rightRankWeight d i h j⟩)

theorem rankItems_value {m : ℕ} (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (r : Right d i h) :
    CompactWordArithmetic.sumValue (rankItems d i h) (CompactRightRank.rank d i h r).val =
      ∑ j, rightRankWeight d i h j * r.val j := by
  simp only [CompactWordArithmetic.sumValue, rankItems, List.map_ofFn, List.sum_ofFn,
    CompactWordArithmetic.Item.value]
  apply Finset.sum_congr rfl
  intro j hj
  change CompactRightRank.digit d i h (CompactRightRank.rank d i h r).val j * _ = _
  rw [CompactRightRank.digit_rank]
  exact Nat.mul_comm _ _

theorem combine_rank {m : ℕ} (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (l : LowDigits d i h) (r : Right d i h) :
    naturalRank d (combine i h l.val r.val) = naturalRank d l.val +
      CompactWordArithmetic.sumValue (rankItems d i h) (CompactRightRank.rank d i h r).val := by
  rw [rankItems_value]
  unfold naturalRank
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hlo : j < i
  · simp [combine, rightRankWeight, hlo]
  · by_cases heq : j = i
    · subst j
      simp only [combine, rightRankWeight, lt_self_iff_false, ↓reduceIte]
      ring
    · have hhi : i < j := by omega
      simp [combine, rightRankWeight, hlo, heq, l.property.2.2 j hhi]

end PESS.DirectBitRank
