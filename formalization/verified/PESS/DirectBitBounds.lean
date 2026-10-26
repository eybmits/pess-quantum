module

public import PESS.DirectBitRank
public import PESS.CompactWordPredicateResources

@[expose] public section

/-! Size and numerical bounds for the literal direct-search signed terms. -/

namespace PESS.DirectBitBounds

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure CountingBitAdditive CountingBitSplit
open CountingBitBridge CountingResource DirectBitRank

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem digit_mem (program : Program) (j : Dim program) : digit program j ∈ program :=
  List.getElem_mem _

theorem digit_width (program : Program) (j : Dim program) :
    placeWidth (digit program j) ≤ width program := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨digit program j, digit_mem program j, rfl⟩)

theorem digit_length (program : Program) (j : Dim program) :
    (digit program j).length ≤ programBits program := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨digit program j, digit_mem program j, rfl⟩)

theorem coefficient_abs (places : List (Bool × ℤ)) (bit : ℕ) :
    |coefficient places bit| ≤ (placeWidth places : ℤ) := by
  induction places with
  | nil => simp [coefficient, placeWidth]
  | cons a rest ih =>
      have hp : (0 : ℤ) ≤ a.2.natAbs := Int.natCast_nonneg _
      have hr : (0 : ℤ) ≤ placeWidth rest := Int.natCast_nonneg _
      rw [show placeWidth (a :: rest) = a.2.natAbs + placeWidth rest from rfl, Nat.cast_add]
      simp only [coefficient]
      split_ifs
      · exact ih.trans (by omega)
      · simpa only [Int.natCast_natAbs] using le_add_of_nonneg_right hr
      · positivity

theorem coefficient_program_abs (program : Program) (j : Dim program) (bit : ℕ) :
    |coefficient (digit program j) bit| ≤ (width program : ℤ) :=
  (coefficient_abs _ _).trans (by exact_mod_cast digit_width program j)

theorem sum_digit_lengths (program : Program) :
    (∑ j : Dim program, (digit program j).length) = programBits program := by
  have he : List.ofFn (fun j : Dim program => (digit program j).length) = program.map List.length := by
    apply List.ext_getElem
    · simp [Dim, programBounds]
    · intro j hj hk
      simp [digit]
  rw [← List.sum_ofFn, he]
  rfl

theorem fullTerms_length (program : Program) : (fullTerms program).length = programBits program := by
  simp only [fullTerms, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simpa [coordinateTerms, Function.comp_def] using sum_digit_lengths program

theorem rightTerms_length (program : Program) (i : Dim program) (h k : ℕ) :
    (rightTerms program i h k).length ≤ programBits program := by
  rw [rightTerms, List.length_flatten, List.map_ofFn, List.sum_ofFn, ← sum_digit_lengths]
  apply Finset.sum_le_sum
  intro j hj
  dsimp only [Function.comp_def]
  split_ifs with hji he
  · simp [coordinateTerms]
  · subst j
    simp [coordinateTerms]
  · simp

theorem coordinateTerms_bounds {m : ℕ} (d : Fin m → ℕ) (j : Fin m) (ell : ℕ) (c : ℕ → ℤ)
    (term : SignedBitCoordinateWord.Term) (ht : term ∈ coordinateTerms d j ell c) :
    term.place = place d j ∧ term.radix = d j ∧ term.bit < ell ∧
      ∃ b : Fin ell, term.weight = c b.val := by
  simp only [coordinateTerms, List.mem_ofFn] at ht
  obtain ⟨b, rfl⟩ := ht
  exact ⟨rfl, rfl, b.isLt, b, rfl⟩

theorem fullTerms_bounds (program : Program) (term : SignedBitCoordinateWord.Term)
    (ht : term ∈ fullTerms program) :
    term.place ≤ Fintype.card (InputBox program) ∧
    term.radix ≤ Fintype.card (InputBox program) ∧ term.bit < programBits program ∧
    |term.weight| ≤ (width program : ℤ) := by
  simp only [fullTerms, List.mem_flatten, List.mem_ofFn] at ht
  obtain ⟨row, ⟨j, rfl⟩, ht⟩ := ht
  obtain ⟨hp, hd, hb, b, hw⟩ := coordinateTerms_bounds _ _ _ _ _ ht
  rw [hp, hd, hw]
  refine ⟨?_, ?_, hb.trans_le (digit_length program j), coefficient_program_abs program j b.val⟩
  · simpa only [population_eq_card] using
      CompactWordWidth.place_le_population (radix program) (radix_positive program) j
  · simpa only [population_eq_card] using
      CompactWordWidth.radix_le_population (radix program) (radix_positive program) j

theorem rightTerms_bounds (program : Program) (i : Dim program) (h k : ℕ)
    (term : SignedBitCoordinateWord.Term) (ht : term ∈ rightTerms program i h k) :
    term.place ≤ 2 * Fintype.card (InputBox program) ∧
    term.radix ≤ 2 * Fintype.card (InputBox program) ∧ term.bit < programBits program ∧
    |term.weight| ≤ (width program : ℤ) := by
  have hp := CompactWordPredicateResources.right_population_le (radix program) i h (radix_positive program)
  rw [population_eq_card] at hp
  have hd := CompactWordWidth.right_positive (radix program) (radix_positive program) i h
  have hr (j : Dim program) : place (rightRadix (radix program) i h) j ≤ 2 * Fintype.card (InputBox program) ∧
      rightRadix (radix program) i h j ≤ 2 * Fintype.card (InputBox program) :=
    ⟨(CompactWordWidth.place_le_population _ hd j).trans hp,
      (CompactWordWidth.radix_le_population _ hd j).trans hp⟩
  simp only [rightTerms, List.mem_flatten, List.mem_ofFn] at ht
  obtain ⟨row, ⟨j, rfl⟩, ht⟩ := ht
  split_ifs at ht with hji he
  · obtain ⟨hpl, hra, hb, b, hw⟩ := coordinateTerms_bounds _ _ _ _ _ ht
    rw [hpl, hra, hw]
    exact ⟨(hr j).1, (hr j).2, hb.trans_le (digit_length program j), coefficient_program_abs program j b.val⟩
  · subst j
    obtain ⟨hpl, hra, hb, b, hw⟩ := coordinateTerms_bounds _ _ _ _ _ ht
    rw [hpl, hra, hw]
    exact ⟨(hr i).1, (hr i).2, hb.trans_le ((Nat.sub_le _ _).trans (digit_length program i)),
      coefficient_program_abs program i (k + b.val)⟩
  · simp at ht

theorem signedValue_abs (terms : List SignedBitCoordinateWord.Term) (W r : ℕ)
    (hw : ∀ term ∈ terms, |term.weight| ≤ (W : ℤ)) :
    |SignedBitCoordinateWord.value terms r| ≤ (terms.length * W : ℕ) := by
  induction terms with
  | nil => simp [SignedBitCoordinateWord.value]
  | cons term rest ih =>
      have ht := hw term (List.mem_cons_self ..)
      have hh := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      have ht' : |term.value r| ≤ (W : ℤ) := by
        unfold SignedBitCoordinateWord.Term.value
        split_ifs
        · exact ht
        · simp
      have ha := (abs_add_le (term.value r) (SignedBitCoordinateWord.value rest r)).trans (add_le_add ht' hh)
      simpa [SignedBitCoordinateWord.value, Nat.add_mul, add_comm] using ha

theorem fullValue_abs (program : Program) (r : ℕ) :
    |SignedBitCoordinateWord.value (fullTerms program) r| ≤ (programBits program * width program : ℕ) := by
  have hs := signedValue_abs (fullTerms program) (width program) r (fun t ht => (fullTerms_bounds program t ht).2.2.2)
  simpa only [fullTerms_length] using hs

theorem rightValue_abs (program : Program) (i : Dim program) (h k r : ℕ) :
    |SignedBitCoordinateWord.value (rightTerms program i h k) r| ≤ (programBits program * width program : ℕ) :=
  (signedValue_abs _ _ _ (fun t ht => (rightTerms_bounds program i h k t ht).2.2.2)).trans
    (by exact_mod_cast Nat.mul_le_mul_right (width program) (rightTerms_length program i h k))

theorem bitValue_abs (program : Program) (j : Dim program) (ell x : ℕ) :
    |CompactBitSplit.bitValue ell (coefficient (digit program j)) x| ≤ (ell * width program : ℕ) := by
  unfold CompactBitSplit.bitValue
  calc
    _ ≤ ∑ b ∈ Finset.range ell, |if x.testBit b then coefficient (digit program j) b else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Finset.range ell, (width program : ℤ) := by
      apply Finset.sum_le_sum
      intro b hb
      split_ifs
      · exact coefficient_program_abs program j b
      · simp
    _ = _ := by simp

theorem leftKey_abs (program : Program) (i : Dim program) (h k : ℕ)
    (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length) (l : LowDigits (radix program) i h) :
    |(fixedSplit program i h k hh hk).leftKey l| ≤
      ((programBounds program).length * (programBits program + 1) * width program : ℕ) := by
  change |generalLeft (digitFunction program) i (CompactBitSplit.bitValue k (coefficient (digit program i))) l.val| ≤ _
  unfold generalLeft
  calc
    _ ≤ ∑ j : Dim program, |if j < i then digitFunction program j (l.val j)
        else if j = i then CompactBitSplit.bitValue k (coefficient (digit program i)) (l.val i) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Dim program, (((programBits program + 1) * width program : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · have hd : (placeWidth (digit program j) : ℤ) ≤ (width program : ℤ) :=
          by exact_mod_cast digit_width program j
        exact ((placeKey_abs_le _ _).trans hd).trans
          (by exact_mod_cast Nat.le_mul_of_pos_left (width program) (by omega : 0 < programBits program + 1))
      · exact (bitValue_abs program i k (l.val i)).trans
          (by exact_mod_cast Nat.mul_le_mul_right (width program) ((hk.trans (digit_length program i)).trans (Nat.le_succ _)))
      · simp
    _ = _ := by simp [Dim]; ring

end PESS.DirectBitBounds
