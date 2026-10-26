module

public import PESS.CompactExecutionBounds
public import PESS.ClassicalCompactPostprocess
public import PESS.HybridClassicalExecution
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Compact search with counted measured-rank decoding and witness recovery

The search basis uses `CompactRightRank.rank`.  A measured semantic label
therefore supplies that literal mixed-radix index to the classical decoder.
Both decoded tuples are then passed to the actual binary lookup and checked
recombination routine, with its trace charged on the same history.
-/

namespace PESS.CompactMeasuredExecution

open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open ClassicalCoordinates CompactWordPredicateResources

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
variable (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)

def decodeMeasured (r : Right d i h) : Run (Right d i h) :=
  let decoded := unrank (rightRadix d i h) (CompactRightRank.rank d i h r).val
  ⟨⟨decoded.value, by
      rw [compact_unrank_correct, Equiv.symm_apply_apply]
      exact r.property⟩, decoded.trace⟩

theorem decodeMeasured_value (r : Right d i h) : (decodeMeasured d i h r).value = r := by
  apply Subtype.ext
  exact (compact_unrank_correct d i h _).trans (by rw [Equiv.symm_apply_apply])

theorem decodeMeasured_cost (r : Right d i h) :
    (decodeMeasured d i h r).cost ≤ 10*(m+1)^2 :=
  (coordinate_cost_polynomial (rightRadix d i h) r.val _).2

def postprocess : Option (Right d i h × Right d i h) → Run (Option (DigitBox d × DigitBox d))
  | none => ⟨none, [.write]⟩
  | some rs =>
      let r := decodeMeasured d i h rs.1
      let s := decodeMeasured d i h rs.2
      let out := ClassicalCompactPostprocess.recoverPair d a i h table target r.value s.value
      ⟨out.value, r.trace ++ s.trace ++ out.trace⟩

theorem postprocess_value (o : Option (Right d i h × Right d i h)) :
    (postprocess d a i h table target o).value = o.bind (fun rs =>
      QuantumCompactSampler.capturedRecoverPair (split d a i h hh)
        ModularBoxSchedule.code table target rs.1 rs.2) := by
  cases o <;> simp only [postprocess, Option.bind_none, Option.bind_some,
    decodeMeasured_value, ClassicalCompactPostprocess.recoverPair_correct d a i h hh]

def postprocessCap : ℕ := 20*(m+1)^2 + 150*(m+1)*(table.data.size.log2+1)+1

theorem postprocess_cost (o : Option (Right d i h × Right d i h)) :
    (postprocess d a i h table target o).cost ≤ postprocessCap d i h table := by
  cases o with
  | none => simp [postprocess, Run.cost, postprocessCap]
  | some rs =>
      have hr := decodeMeasured_cost d i h rs.1
      have hs := decodeMeasured_cost d i h rs.2
      have hp := ClassicalCompactPostprocess.recoverPair_cost d a i h table target
        (decodeMeasured d i h rs.1).value (decodeMeasured d i h rs.2).value
      simp only [postprocess, postprocessCap, Run.cost, List.length_append] at *
      omega

theorem postprocessCap_le_workScale : postprocessCap d i h table ≤
    CompactExecutionBounds.workScale (q := q) d i h table := by
  let B := querySize (q := q) d i h table
  have hB : 1 ≤ B := querySize_pos (q := q) d i h table
  have hm : m+1 ≤ B := by unfold B querySize; omega
  have hn : table.data.size.log2+1 ≤ B := by unfold B querySize; omega
  have hm2 := Nat.pow_le_pow_left hm 2
  have hmn := Nat.mul_le_mul hm hn
  have hp : B^2 ≤ B^3 := Nat.pow_le_pow_right hB (by decide)
  have hpos : 1 ≤ B^3 := Nat.one_le_pow _ _ hB
  unfold postprocessCap CompactExecutionBounds.workScale
  change 20*(m+1)^2+150*(m+1)*(table.data.size.log2+1)+1 ≤
    2*CompactSearchExecution.ticketBits (Right d i h)+
      2*NativeSearchReflection.bits (Right d i h)+52*B+
      NativeSearchReflection.reflectionEvents (Right d i h)+524288*B^3+104*B
  nlinarith

def recordsCap : ℕ := CompactExecutionBounds.recordsCap d i h table+16*(m+1)

noncomputable def targetRun : Execution (Option (DigitBox d × DigitBox d)) :=
  (CompactSearchExecution.pair d a hd i h hh table target).processed
    (postprocess d a i h table target) (table.data.size+16*(m+1))

theorem targetRun_output : (targetRun d a hd i h hh table target).output =
    QuantumCompactSampler.capturedTargetLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  rw [targetRun, Execution.processed_output, CompactSearchExecution.pair_output]
  simp only [postprocess_value d a i h hh]
  rfl

theorem targetRun_workBound : (targetRun d a hd i h hh table target).WorkBound
    ((3*SearchExecution.searchCap (Right d i h)*
      CompactExecutionBounds.workScale (q := q) d i h table : ℕ) : ℝ) := by
  have hp := Execution.processed_workBound
    (CompactSearchExecution.pair d a hd i h hh table target)
    (postprocess d a i h table target) (table.data.size+16*(m+1)) (postprocessCap d i h table) _
    (CompactExecutionBounds.pair_workBound d a hd i h hh table target)
    (postprocess_cost d a i h table target)
  apply Execution.workBound_mono _ hp
  have hs : 1 ≤ SearchExecution.searchCap (Right d i h) :=
    Nat.one_le_pow _ _ (by decide)
  have hc := postprocessCap_le_workScale (q := q) d i h table
  have hmul := Nat.mul_le_mul_right
    (CompactExecutionBounds.workScale (q := q) d i h table) hs
  exact_mod_cast (show 2*SearchExecution.searchCap (Right d i h)*
    CompactExecutionBounds.workScale (q := q) d i h table+postprocessCap d i h table ≤
      3*SearchExecution.searchCap (Right d i h)*CompactExecutionBounds.workScale (q := q) d i h table by
    nlinarith)

theorem targetRun_space : (targetRun d a hd i h hh table target).SpaceBound
    (CompactExecutionBounds.activeCap (q := q) d i h table) (recordsCap d i h table) := by
  have hp := Execution.processed_space
    (CompactSearchExecution.pair d a hd i h hh table target)
    (postprocess d a i h table target) _ _ (table.data.size+16*(m+1))
    (CompactExecutionBounds.pair_space d a hd i h hh table target)
  apply Execution.space_mono _ hp le_rfl
  unfold recordsCap CompactExecutionBounds.recordsCap
  omega

end PESS.CompactMeasuredExecution
