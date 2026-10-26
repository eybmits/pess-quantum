module
public import PESS.CountingCost
public import PESS.CountingBitAdditive

@[expose] public section

/-!
# Counter widths and literal box-population bounds

These are resource facts about the actual prepared table, not abstract
large-integer oracles. Even a huge numeric digit contributes only its
encoded bit length to query and counter width.
-/

namespace PESS.CountingResource

open scoped BigOperators
open PESS.CountingAutomaton PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox

variable {p : ℕ} [NeZero p]

theorem counter_size {n ell : ℕ} (h : n ≤ 2 ^ ell) : n.size ≤ ell + 1 := by
  apply Nat.size_le.mpr
  have hp : 0 < 2 ^ ell := by positivity
  rw [pow_succ]
  omega

theorem prepared_size_bits (digits : List (List (Place p))) (r : ZMod p) :
    (prepareBin digits r).size.size ≤ bitLength digits + 1 := by
  apply counter_size
  rw [prepared_size_eq, ← boxSteps_length]
  exact count_le_pow _ _ _

def rowBits {q : ℕ} (row : Row q) : ℕ := ∑ i : Fin q, row[i].size

def counterBits (bin : PreparedBin p) : ℕ :=
  bin.size.size + (bin.rows.map rowBits).sum

theorem prepared_row_bits (digits : List (List (Place p))) (r : ZMod p)
    (row : Row (2 * p)) (hr : row ∈ (prepareBin digits r).rows) :
    rowBits row ≤ (2 * p) * (bitLength digits + 1) := by
  calc
    _ ≤ ∑ _i : Fin (2 * p), (bitLength digits + 1) :=
      Finset.sum_le_sum (fun i _ => counter_size (prepared_counts_bound digits r row hr i))
    _ = _ := by simp

/-- Exact retained-table bit budget, excluding its fixed input description. -/
theorem prepared_counter_bits (digits : List (List (Place p))) (r : ZMod p) :
    counterBits (prepareBin digits r) ≤ (bitLength digits * (2 * p) + 1) * (bitLength digits + 1) := by
  have hall : ∀ rows : List (Row (2 * p)),
      (∀ row ∈ rows, rowBits row ≤ (2 * p) * (bitLength digits + 1)) →
      (rows.map rowBits).sum ≤ rows.length * ((2 * p) * (bitLength digits + 1)) := by
    intro rows
    induction rows with
    | nil => simp
    | cons row rows ih =>
        intro h
        have hf := h row (by simp)
        have ht := ih (fun x hx => h x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
  have hs := hall (prepareBin digits r).rows (prepared_row_bits digits r)
  have hl : (prepareBin digits r).rows.length = bitLength digits := by
    simp [prepareBin, compile_rows, boxSteps_length]
  rw [hl] at hs
  have hb := prepared_size_bits digits r
  unfold counterBits
  nlinarith

omit [NeZero p] in
/-- A complete bounded-bit box contains no more tuples than unconstrained bit strings. -/
theorem box_population_le (digits : List (List (Place p))) :
    Fintype.card (Box (bounds digits)) ≤ 2 ^ bitLength digits := by
  let unitDigits : List (List (Place 1)) := digits.map (fun d => d.map (fun a => (a.1, 0)))
  have hb : bounds unitDigits = bounds digits := by
    unfold bounds unitDigits
    simp only [List.map_map]
    apply List.map_congr_left
    intro d _
    simp [Function.comp_def]
  have hf : fiber unitDigits 0 = Finset.univ := by
    ext x
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Subsingleton.elim _ _
  have hl : bitLength unitDigits = bitLength digits := by simp [bitLength, unitDigits, List.map_map, Function.comp_def]
  have hc := (preparedRanked unitDigits 0).size_eq_card
  change (prepareBin unitDigits 0).size = (fiber unitDigits 0).card at hc
  rw [hf, Finset.card_univ, prepared_size_eq] at hc
  have hbound := count_le_pow (terminal (p := 1)) (boxSteps unitDigits) (stateEquiv 1 (false, 0))
  rw [boxSteps_length, hl, hc] at hbound
  have heq := Fintype.card_congr (CountingBox.congr hb)
  exact heq ▸ hbound

def programBits (program : PESS.CountingBitAdditive.Program) : ℕ :=
  (program.map List.length).sum

theorem program_population_le (program : PESS.CountingBitAdditive.Program) :
    Fintype.card (PESS.CountingBitAdditive.InputBox program) ≤ 2 ^ programBits program := by
  have hb := box_population_le (PESS.CountingBitAdditive.reduced 1 program)
  have heq := Fintype.card_congr (PESS.CountingBitAdditive.boxEquiv 1 program)
  rw [heq] at hb
  simpa [bitLength, programBits, PESS.CountingBitAdditive.reduced, List.map_map, Function.comp_def] using hb

theorem program_population_size (program : PESS.CountingBitAdditive.Program) :
    (Fintype.card (PESS.CountingBitAdditive.InputBox program)).size ≤ programBits program + 1 :=
  counter_size (program_population_le program)

end PESS.CountingResource
