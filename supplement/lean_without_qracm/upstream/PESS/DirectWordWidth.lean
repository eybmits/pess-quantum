module

public import PESS.DirectWordSemantics
public import PESS.DirectBitBounds

@[expose] public section

/-! A polynomial word width for all padded direct-search inputs. -/

namespace PESS.DirectWordWidth

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure KernelDomain StabilityProfile CountingBitAdditive CountingBitSplit
open CountingResource DirectBitRank DirectBitBounds

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def parameter (program : Program) (N : ℕ) : ℕ :=
  (programBounds program).length + programBits program + keyBits program + N.size + 20

def width (program : Program) (N : ℕ) : ℕ := 8 * parameter program N

def scale (program : Program) (N : ℕ) : ℕ := 2 ^ parameter program N

theorem parameter_pos (program : Program) (N : ℕ) : 20 ≤ parameter program N := by unfold parameter; omega

theorem width_large (program : Program) (N : ℕ) : 1 < width program N := by
  have := parameter_pos program N
  unfold width
  omega

instance width_neZero (program : Program) (N : ℕ) : NeZero (width program N) :=
  ⟨by have := width_large program N; omega⟩

theorem scale_large (program : Program) (N : ℕ) : 2 ≤ scale program N := by
  change 2 ^ 1 ≤ 2 ^ parameter program N
  apply Nat.pow_le_pow_right (by decide)
  have := parameter_pos program N
  omega

theorem power_fit (program : Program) (N x e : ℕ) (he : e ≤ 6) (hx : x ≤ scale program N ^ e) :
    x < 2 ^ width program N := by
  apply hx.trans_lt
  rw [scale, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have hp := parameter_pos program N
  have := Nat.mul_le_mul_left (parameter program N) he
  unfold width
  omega

theorem base_fit (program : Program) (N x : ℕ) (hx : x ≤ scale program N) :
    x < 2 ^ width program N :=
  power_fit program N x 1 (by decide) (by simpa using hx)

theorem signed_fit (program : Program) (N : ℕ) (z : ℤ)
    (hz : |z| ≤ (scale program N ^ 6 : ℕ)) : SignedWord.Fits (width program N) z := by
  have hp := parameter_pos program N
  have hh : scale program N ^ 6 < 2 ^ (width program N - 1) := by
    rw [scale, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    unfold width
    omega
  have hh' : |z| < (2 : ℤ) ^ (width program N - 1) := hz.trans_lt (by exact_mod_cast hh)
  exact ⟨(abs_lt.mp hh').1.le, (abs_lt.mp hh').2⟩

theorem base_bounds (program : Program) (N : ℕ) :
    (programBounds program).length ≤ scale program N ∧
    programBits program + 1 ≤ scale program N ∧
    CountingBitAdditive.width program ≤ scale program N ∧
    Fintype.card (InputBox program) ≤ scale program N ∧ N + 1 ≤ scale program N := by
  have he (e : ℕ) (he : e ≤ parameter program N) : 2 ^ e ≤ scale program N :=
    Nat.pow_le_pow_right (by decide) he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_two_pow_self.le.trans (he _ (by unfold parameter; omega))
  · exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := programBits program))).trans
      (he _ (by unfold parameter; omega))
  · have hw : CountingBitAdditive.width program < 2 ^ keyBits program := by
      exact (show CountingBitAdditive.width program ≤ 2 * CountingBitAdditive.width program by omega).trans_lt
        ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold keyBits; omega)))
    exact hw.le.trans (he _ (by unfold parameter; omega))
  · exact (program_population_le program).trans (he _ (by unfold parameter; omega))
  · exact (Nat.succ_le_of_lt (Nat.lt_size_self N)).trans (he _ (by unfold parameter; omega))

theorem h_bound (program : Program) (i : Dim program) (h k N : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) : h ≤ scale program N := by
  rw [hh]
  apply Nat.pow_le_pow_right (by decide)
  have := hk.trans (digit_length program i)
  unfold parameter
  omega

theorem full_place (program : Program) (N : ℕ) (j : Dim program) :
    place (radix program) j ≤ scale program N ∧ radix program j ≤ scale program N := by
  have hp := (base_bounds program N).2.2.2.1
  rw [← population_eq_card] at hp
  exact ⟨(CompactWordWidth.place_le_population _ (radix_positive program) j).trans hp,
    (CompactWordWidth.radix_le_population _ (radix_positive program) j).trans hp⟩

theorem right_population (program : Program) (i : Dim program) (h N : ℕ) :
    boxPopulation (rightRadix (radix program) i h) ≤ scale program N ^ 2 := by
  have hp := CompactWordPredicateResources.right_population_le (radix program) i h (radix_positive program)
  rw [population_eq_card] at hp
  have hn := (base_bounds program N).2.2.2.1
  have ht := scale_large program N
  nlinarith

theorem right_place (program : Program) (i : Dim program) (h N : ℕ) (j : Dim program) :
    place (rightRadix (radix program) i h) j ≤ scale program N ^ 2 ∧
    rightRadix (radix program) i h j ≤ scale program N ^ 2 := by
  have hd := CompactWordWidth.right_positive (radix program) (radix_positive program) i h
  exact ⟨(CompactWordWidth.place_le_population _ hd j).trans (right_population program i h N),
    (CompactWordWidth.radix_le_population _ hd j).trans (right_population program i h N)⟩

theorem coord_bound (program : Program) (i : Dim program) (h N r : ℕ) (j : Dim program) :
    r / place (rightRadix (radix program) i h) j % rightRadix (radix program) i h j ≤ scale program N ^ 2 := by
  have hd := CompactWordWidth.right_positive (radix program) (radix_positive program) i h j
  exact (Nat.mod_lt _ (by omega)).le.trans (right_place program i h N j).2

theorem pair_population (program : Program) (i : Dim program) (h N : ℕ) :
    Fintype.card (InputBox program × Right (radix program) i h) ≤ scale program N ^ 3 := by
  rw [Fintype.card_prod, digitBox_card]
  have hp := Nat.mul_le_mul (base_bounds program N).2.2.2.1 (right_population program i h N)
  nlinarith [hp]

theorem padded_rank_fit (program : Program) (i : Dim program) (h N r : ℕ)
    (hr : r < 2 * Fintype.card (InputBox program × Right (radix program) i h)) :
    r < 2 ^ width program N := by
  have hp := pair_population program i h N
  have ht := scale_large program N
  apply power_fit program N r 4 (by decide)
  nlinarith

theorem left_coord (program : Program) (i : Dim program) (h k N : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
    (l : LowDigits (radix program) i h) (j : Dim program) : l.val j ≤ scale program N := by
  by_cases hj : j < i
  · exact (l.property.1 j hj).le.trans (full_place program N j).2
  · by_cases he : j = i
    · subst j
      exact l.property.2.1.le.trans (h_bound program i h k N hh hk)
    · rw [l.property.2.2 j (lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm he))]
      exact Nat.zero_le _

theorem left_rank (program : Program) (i : Dim program) (h k N : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
    (l : LowDigits (radix program) i h) : naturalRank (radix program) l.val ≤ scale program N ^ 3 := by
  have hs : naturalRank (radix program) l.val ≤ (programBounds program).length * scale program N ^ 2 := by
    unfold naturalRank
    calc
      _ ≤ ∑ _j : Dim program, scale program N ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hp := Nat.mul_le_mul (full_place program N j).1 (left_coord program i h k N hh hk l j)
        nlinarith
      _ = _ := by simp [Dim]
  have hp := Nat.mul_le_mul_right (scale program N ^ 2) (base_bounds program N).1
  nlinarith

theorem right_weight (program : Program) (i : Dim program) (h k N : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) (j : Dim program) :
    rightRankWeight (radix program) i h j ≤ scale program N ^ 2 := by
  have ht := scale_large program N
  unfold rightRankWeight
  split_ifs
  · exact Nat.zero_le _
  · have hp := Nat.mul_le_mul (h_bound program i h k N hh hk) (full_place program N i).1
    nlinarith
  · have hp := (full_place program N j).1
    nlinarith

theorem right_rank (program : Program) (i : Dim program) (h k N r : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) :
    CompactWordArithmetic.sumValue (rankItems (radix program) i h) r ≤ scale program N ^ 5 := by
  have hs : CompactWordArithmetic.sumValue (rankItems (radix program) i h) r ≤
      (programBounds program).length * scale program N ^ 4 := by
    simp only [CompactWordArithmetic.sumValue, rankItems, List.map_ofFn, List.sum_ofFn]
    calc
      _ ≤ ∑ _j : Dim program, scale program N ^ 4 := by
        apply Finset.sum_le_sum
        intro j hj
        dsimp only [Function.comp_def, CompactWordArithmetic.Item.value]
        have hp := Nat.mul_le_mul (coord_bound program i h N r j) (right_weight program i h k N hh hk j)
        nlinarith
      _ = _ := by simp [Dim]
  have hp := Nat.mul_le_mul_right (scale program N ^ 4) (base_bounds program N).1
  nlinarith

/-- Every word comparison and division is safe on the complete padded search space. -/
theorem ranges (program : Program) (i : Dim program) (h k : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
    (table : SortedDictionary.Prepared (LowDigits (radix program) i h)) (r t : ℕ)
    (hr : r < 2 * Fintype.card (InputBox program × Right (radix program) i h)) (ht : t < 4) :
    DirectWordProgram.Ranges (width program table.data.size)
      (DirectWordSemantics.data program i h k hh hk table) r t := by
  let N := table.data.size
  let T := scale program N
  have hT : 2 ≤ T := scale_large program N
  have hb := base_bounds program N
  have hpow (a b : ℕ) (hab : a ≤ b) : T ^ a ≤ T ^ b := Nat.pow_le_pow_right (by omega) hab
  have hfull := full_place program N
  have hright := right_place program i h N
  have hrightcard : Fintype.card (Right (radix program) i h) ≤ T ^ 2 := by
    rw [digitBox_card]
    exact right_population program i h N
  refine ⟨width_large program N, ?_, ?_, padded_rank_fit program i h N r hr, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact power_fit program N _ 2 (by decide) hrightcard
  · exact power_fit program N _ 3 (by decide) (pair_population program i h N)
  · apply power_fit program N t 2 (by decide)
    nlinarith
  · exact base_fit program N _ hb.2.2.2.2
  · intro term hterm
    have hh := fullTerms_bounds program term hterm
    have hp := hh.1.trans hb.2.2.2.1
    have hd := hh.2.1.trans hb.2.2.2.1
    have hbit : 2 ^ term.bit ≤ T := by
      apply Nat.pow_le_pow_right (by decide)
      have := hh.2.2.1
      dsimp [T, scale, parameter]
      omega
    exact ⟨base_fit program N _ hp, base_fit program N _ hd, base_fit program N _ hbit⟩
  · intro term hterm
    have hh := rightTerms_bounds program i h k term hterm
    have hp : term.place ≤ T ^ 2 := by have := hh.1; have := hb.2.2.2.1; nlinarith
    have hd : term.radix ≤ T ^ 2 := by have := hh.2.1; have := hb.2.2.2.1; nlinarith
    have hbit : 2 ^ term.bit ≤ T := by
      apply Nat.pow_le_pow_right (by decide)
      have := hh.2.2.1
      dsimp [T, scale, parameter]
      omega
    exact ⟨power_fit program N _ 2 (by decide) hp, power_fit program N _ 2 (by decide) hd,
      base_fit program N _ hbit⟩
  · intro item hitem
    change item ∈ rankItems (radix program) i h at hitem
    simp only [rankItems, List.mem_ofFn] at hitem
    obtain ⟨j, rfl⟩ := hitem
    exact ⟨power_fit program N _ 2 (by decide) (hright j).1,
      power_fit program N _ 2 (by decide) (hright j).2⟩
  · intro j
    simp only [DirectWordSemantics.data, Fin.getElem_fin, Vector.getElem_ofFn]
    apply signed_fit
    have ha := leftKey_abs program i h k hh hk table.data[j]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hb.1 hb.2.1) hb.2.2.1
    have he : (programBounds program).length * (programBits program + 1) * CountingBitAdditive.width program ≤ T ^ 3 := by
      nlinarith
    exact ha.trans (by exact_mod_cast he.trans (hpow 3 6 (by decide)))
  · apply signed_fit
    have ha := fullValue_abs program (r / Fintype.card (Right (radix program) i h))
    have hb' := rightValue_abs program i h k (r % Fintype.card (Right (radix program) i h))
    have hsub := abs_sub (SignedBitCoordinateWord.value (fullTerms program)
      (r / Fintype.card (Right (radix program) i h))) (SignedBitCoordinateWord.value (rightTerms program i h k)
      (r % Fintype.card (Right (radix program) i h)))
    have hm := Nat.mul_le_mul (show programBits program ≤ T by have := hb.2.1; omega) hb.2.2.1
    have he : 2 * (programBits program * CountingBitAdditive.width program) ≤ T ^ 3 := by nlinarith
    have hs : |DirectWordProgram.queryKey (DirectWordSemantics.data program i h k hh hk table) r| ≤
        (2 * (programBits program * CountingBitAdditive.width program) : ℕ) := by
      change |SignedBitCoordinateWord.value (fullTerms program) (r / Fintype.card (Right (radix program) i h)) -
        SignedBitCoordinateWord.value (rightTerms program i h k) (r % Fintype.card (Right (radix program) i h))| ≤ _
      have hp := hsub.trans (add_le_add ha hb')
      simpa only [two_mul, Nat.cast_add] using hp
    exact hs.trans (by exact_mod_cast he.trans (hpow 3 6 (by decide)))
  · exact power_fit program N _ 2 (by decide) (hright i).1
  · exact power_fit program N _ 2 (by decide) (hright i).2
  · exact base_fit program N _ (hfull i).2
  · intro j
    simp only [DirectWordSemantics.data, Fin.getElem_fin, Vector.getElem_ofFn]
    apply power_fit program N _ 4 (by decide)
    have hl := left_coord program i h k N hh hk table.data[j] i
    have hh' := h_bound program i h k N hh hk
    have hd := coord_bound program i h N (r % Fintype.card (Right (radix program) i h)) i
    have hm := Nat.mul_le_mul hh' hd
    change table.data[j].val i + h * (r % Fintype.card (Right (radix program) i h) /
      place (rightRadix (radix program) i h) i % rightRadix (radix program) i h i) ≤ _
    have h13 : scale program N ≤ scale program N ^ 3 := by simpa using hpow 1 3 (by decide)
    have hmul := Nat.mul_le_mul_right (scale program N ^ 3) (scale_large program N)
    calc
      _ ≤ scale program N + scale program N ^ 3 := Nat.add_le_add hl (by simpa only [pow_succ, Nat.mul_comm] using hm)
      _ ≤ 2 * scale program N ^ 3 := by omega
      _ ≤ scale program N * scale program N ^ 3 := hmul
      _ = _ := by ring
  · intro j
    simp only [DirectWordSemantics.data, Fin.getElem_fin, Vector.getElem_ofFn]
    apply power_fit program N _ 6 (by decide)
    have hl := left_rank program i h k N hh hk table.data[j]
    have hr' := right_rank program i h k N (r % Fintype.card (Right (radix program) i h)) hh hk
    change naturalRank (radix program) table.data[j].val + CompactWordArithmetic.sumValue
      (rankItems (radix program) i h) (r % Fintype.card (Right (radix program) i h)) ≤ _
    have hh' := Nat.mul_le_mul_right (scale program N ^ 5) (scale_large program N)
    have hp : scale program N ^ 3 ≤ scale program N ^ 5 := hpow 3 5 (by decide)
    calc
      _ ≤ scale program N ^ 3 + scale program N ^ 5 := Nat.add_le_add hl hr'
      _ ≤ 2 * scale program N ^ 5 := by omega
      _ ≤ scale program N * scale program N ^ 5 := hh'
      _ = _ := by ring

end PESS.DirectWordWidth
