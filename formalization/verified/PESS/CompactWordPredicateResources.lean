module

public import PESS.CompactWordPredicate
public import PESS.BinWordPredicateResources
public import PESS.NumericSamplerResources

@[expose] public section

/-! Literal native/read/register counts for the complete compact query. -/

namespace PESS.CompactWordPredicateResources

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure StabilityProfile MainResourceBounds
open CompactWordArithmetic CompactWordKey TableWordProgram

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem digit_records {w n : ℕ} (place radix : ℕ) (rank : Fin n) :
    (digitCode (w := w) place radix rank).capturedRecords = 0 := rfl

theorem build_records {w n : ℕ} (items : List Item) (rank : Fin n) :
    (build (w := w) items rank).code.capturedRecords = 0 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simp [build, Program.capturedRecords_append, ih, accumulateCode,
        digit_records, Program.capturedRecords, Op.capturedRecords]

theorem key_records {w n : ℕ} (items : List Item) (q target : ℕ) (rank : Fin n) :
    (keyCode (w := w) items q target rank).code.capturedRecords = 0 := by
  simp [keyCode, Program.capturedRecords_append, build_records,
    targetCode, Program.capturedRecords, Op.capturedRecords]

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q) (excluded : Option ℕ)

/-- Literal descriptor counter, conservatively counting every repeated key-vector reference. -/
theorem code_records : (CompactWordPredicate.code d a i h table target excluded).code.capturedRecords =
    table.data.size * (table.data.size.log2 + 2) + 1 := by
  simp only [CompactWordPredicate.code, Program.capturedRecords_append, key_records,
    BinWordPredicateResources.lookup_records, digit_records, CompactBoundaryWord.code,
    CompactBoundaryWord.guardCode, Program.capturedRecords, Op.capturedRecords,
    RankRecoveryWordProgram.rankTable]
  ring

def querySize : ℕ := CompactWordWidth.width (q := q) d i h table.data.size +
  m + table.data.size.log2 + 20

theorem querySize_pos : 1 ≤ querySize (q := q) d i h table := by unfold querySize; omega

theorem code_steps_le : (CompactWordPredicate.code d a i h table target excluded).code.steps ≤
    26 * querySize (q := q) d i h table := by
  rw [CompactWordPredicate.code_steps]
  unfold querySize
  omega

theorem code_registers_le : (CompactWordPredicate.code d a i h table target excluded).out ≤
    28 * querySize (q := q) d i h table := by
  have hh := (CompactWordPredicate.code d a i h table target excluded).code.registers_eq
  have hs := code_steps_le d a i h table target excluded
  have hp := querySize_pos (q := q) d i h table
  omega

theorem code_registerBits :
    (CompactWordPredicate.code d a i h table target excluded).out *
      CompactWordWidth.width (q := q) d i h table.data.size ≤
        28 * querySize (q := q) d i h table ^ 2 := by
  have hw : CompactWordWidth.width (q := q) d i h table.data.size ≤ querySize (q := q) d i h table := by
    unfold querySize
    omega
  calc
    _ ≤ (28 * querySize (q := q) d i h table) * querySize (q := q) d i h table :=
      Nat.mul_le_mul (code_registers_le d a i h table target excluded) hw
    _ = _ := by ring

theorem nativeEvents_bound :
    (compile (CompactWordPredicate.code d a i h table target excluded).code).nativeEvents ≤
      65536 * querySize (q := q) d i h table ^ 3 := by
  let B := querySize (q := q) d i h table
  let w := CompactWordWidth.width (q := q) d i h table.data.size
  let c := CompactWordPredicate.code d a i h table target excluded
  have hh := compile_nativeEvents c.code
  have hB : 1 ≤ B := querySize_pos (q := q) d i h table
  have hw : w ≤ B := by dsimp [w, B, querySize]; omega
  have hlin : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hsq : (w + 1) ^ 2 ≤ 4 * B ^ 2 := by
    have hp := Nat.pow_le_pow_left (show w + 1 ≤ 2 * B by omega) 2
    nlinarith
  have hbits : c.out * w ≤ 28 * B ^ 2 := code_registerBits d a i h table target excluded
  have hsteps : c.code.steps ≤ 26 * B := code_steps_le d a i h table target excluded
  have hfactor : 12 * (c.out * w + 1 + 43 * (w + 1) ^ 2) + 2 * w ≤ 2414 * B ^ 2 := by
    nlinarith
  calc
    _ ≤ (12 * (c.out * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) * c.code.steps := hh
    _ ≤ (2414 * B ^ 2) * (26 * B) := Nat.mul_le_mul hfactor hsteps
    _ = 62764 * B ^ 3 := by ring
    _ ≤ 65536 * querySize (q := q) d i h table ^ 3 := by dsimp [B]; omega

theorem tableReads_bound :
    (compile (CompactWordPredicate.code d a i h table target excluded).code).tableReads ≤
      26 * querySize (q := q) d i h table :=
  (compile_tableReads _).trans (code_steps_le d a i h table target excluded)

omit [NeZero q] in
theorem right_population_le (hd : ∀ j, 1 ≤ d j) :
    boxPopulation (rightRadix d i h) ≤ 2 * boxPopulation d := by
  have hp := place_positive d hd i
  have hdi := hd i
  have hf := population_factor d i
  have hdiv : d i / h ≤ d i := Nat.div_le_self _ _
  rw [← KernelDomain.digitBox_card, right_population]
  calc
    (d i / h + 1) * suffix d i ≤ (2 * d i) * suffix d i := by gcongr; omega
    _ ≤ 2 * (place d i * d i * suffix d i) := by nlinarith
    _ = 2 * boxPopulation d := by rw [← hf]

theorem digitBits_le_log (d : Fin m → ℕ) (hd : ∀ j, 0 < d j) :
    digitBits d ≤ (boxPopulation d).log2 + m := by
  apply le_trans (b := RawCoefficientCost.roundsTotal d)
  · rw [digitBits, RawCoefficientCost.roundsTotal_eq d hd]
    exact Finset.sum_le_sum (fun j _ => Nat.size_le.mpr Nat.lt_log2_self)
  · exact NumericSamplerResources.roundsTotal_le d hd

/-- Polynomial word width in binary input lengths, before any kernel specialization. -/
theorem width_from_population_bound (hd : ∀ j, 1 ≤ d j) (hh : h ≤ d i)
    (N L K : ℕ) (hN : N ≤ boxPopulation d) (hpop : boxPopulation d ≤ 2 ^ L) (hq : q ≤ 2 ^ K) :
    CompactWordWidth.width (q := q) d i h N ≤ 4 * (2 * m + 4 * L + K + 25) := by
  have hright : boxPopulation (rightRadix d i h) ≤ 2 ^ (L + 1) := by
    have hb := right_population_le d i h hd
    rw [pow_succ]
    omega
  have hrd := digitBits_le_log (rightRadix d i h)
    (fun j => lt_of_lt_of_le (by decide) (CompactWordWidth.right_positive d hd i h j))
  have hrl := CoreResourceExecution.log2_le_of_le_power _ _ hright
  have hdip : d i ≤ 2 ^ L := (CompactWordWidth.radix_le_population d hd i).trans hpop
  have hhs := CountingResource.counter_size (hh.trans hdip)
  have hds := CountingResource.counter_size hdip
  have hns := CountingResource.counter_size (hN.trans hpop)
  have hqs := CountingResource.counter_size hq
  unfold CompactWordWidth.width CompactWordWidth.parameter
  omega

theorem querySize_from_population_bound (hd : ∀ j, 1 ≤ d j) (hh : h ≤ d i)
    (L K : ℕ) (hN : table.data.size ≤ boxPopulation d)
    (hpop : boxPopulation d ≤ 2 ^ L) (hq : q ≤ 2 ^ K) :
    querySize (q := q) d i h table ≤ 9 * m + 17 * L + 4 * K + 120 := by
  have hw := width_from_population_bound d i h hd hh table.data.size L K hN hpop hq
  have hl := CoreResourceExecution.log2_le_of_le_power _ _ (hN.trans hpop)
  unfold querySize
  omega

end PESS.CompactWordPredicateResources
