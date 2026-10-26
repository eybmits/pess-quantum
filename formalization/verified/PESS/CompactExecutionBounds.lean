module

public import PESS.CompactSearchExecution
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Same-history work and live-space bounds for both compact searches. -/

namespace PESS.CompactExecutionBounds

open scoped BigOperators
open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw SearchExecution
open CompactSearchExecution CompactWordPredicateResources HybridExecution

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
variable (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)

noncomputable def workScale : ℕ :=
  let B := querySize (q := q) d i h table
  2 * ticketBits (Right d i h) + 2 * NativeSearchReflection.bits (Right d i h) + 52 * B +
    NativeSearchReflection.reflectionEvents (Right d i h) + 524288 * B ^ 3 + 104 * B

def activeCap : ℕ := max (ticketBits (Right d i h))
  (max (NativeSearchReflection.activeBits (Right d i h)) (32768 * querySize (q := q) d i h table ^ 3))

def recordsCap : ℕ :=
  2 * (table.data.size * (table.data.size.log2 + 2) + 1) + table.data.size + 2 * m

private theorem work_arithmetic (t b s r diff phase reads j B : ℕ)
    (hs : s ≤ 26 * B) (hr : r ≤ 26 * B)
    (hp : phase ≤ 524288 * B ^ 3) (hread : reads ≤ 104 * B) :
    (t+b+s) + (t+b+j*(diff+phase)) + (r+j*reads) ≤
      (j+1) * (2*t+2*b+52*B+diff+524288*B^3+104*B) := by
  have hA : 2*t+2*b+s+r ≤ 2*t+2*b+52*B := by omega
  have hC : diff+phase+reads ≤ diff+524288*B^3+104*B := by omega
  calc
    _ = (2*t+2*b+s+r) + j*(diff+phase+reads) := by ring
    _ ≤ (2*t+2*b+52*B) + j*(diff+524288*B^3+104*B) :=
      Nat.add_le_add hA (Nat.mul_le_mul_left j hC)
    _ ≤ _ := by
      have hn : 0 ≤ j * (2*t+2*b+52*B) := Nat.zero_le _
      have hc : 0 ≤ diff+524288*B^3+104*B := Nat.zero_le _
      nlinarith only [hn, hc]

theorem query_work (excluded : Option (Right d i h)) (j : ℕ) :
    (queryUsage d a i h table target excluded j).work ≤ (j+1) * workScale (q := q) d i h table := by
  let c := (CompactWordPredicate.code d a i h table target
    (CompactWordSearch.excludedRanks d i h excluded)).code
  have hs := code_steps_le d a i h table target (CompactWordSearch.excludedRanks d i h excluded)
  have hr := (TableWordProgram.compile_tableReads c).trans hs
  exact work_arithmetic _ _ _ _ _ _ _ _ _ hs hr
    (CompactHybridResources.nativeEvents_bound d a i h table target excluded)
    (CompactHybridResources.tableReads_bound d a i h table target excluded)

theorem query_space (excluded : Option (Right d i h)) (j : ℕ) :
    (queryUsage d a i h table target excluded j).SpaceBound
      (activeCap (q := q) d i h table) (recordsCap d i h table) := by
  constructor
  · exact max_le_max le_rfl (max_le_max le_rfl
      (CompactHybridResources.activeBits_bound d a i h table target excluded))
  · change 2 * (CompactWordPredicate.code d a i h table target
        (CompactWordSearch.excludedRanks d i h excluded)).code.capturedRecords +
      table.data.size + 2 * m ≤ _
    rw [CompactWordPredicateResources.code_records]
    rfl

theorem search_workBound (excluded : Option (Right d i h)) :
    (search d a hd i h hh table target excluded).WorkBound
      ((searchCap (Right d i h) * workScale (q := q) d i h table : ℕ) : ℝ) := by
  apply Execution.mixed_workBound
  intro ticket outcome
  exact_mod_cast (query_work d a i h table target excluded ticket.val).trans
    (Nat.mul_le_mul_right _ (show ticket.val + 1 ≤ searchCap (Right d i h) from ticket.isLt))

theorem search_space (excluded : Option (Right d i h)) :
    (search d a hd i h hh table target excluded).SpaceBound
      (activeCap (q := q) d i h table) (recordsCap d i h table) := by
  apply Execution.mixed_space
  intro ticket outcome
  exact query_space d a i h table target excluded ticket.val

theorem pair_workBound :
    (pair d a hd i h hh table target).WorkBound
      ((2 * searchCap (Right d i h) * workScale (q := q) d i h table : ℕ) : ℝ) := by
  have hf : ∀o : Option (Right d i h),
      (afterFirst d a hd i h hh table target o).WorkBound
        ((searchCap (Right d i h) * workScale (q := q) d i h table : ℕ) : ℝ) := by
    intro o
    cases o with
    | none =>
        intro outcome
        simp only [afterFirst, Execution.atom, Usage.empty, Usage.work, Nat.add_zero, Nat.cast_zero]
        positivity
    | some x => exact search_workBound d a hd i h hh table target (some x)
  have hh' := Execution.bind_workBound (search d a hd i h hh table target none)
    (afterFirst d a hd i h hh table target) _ _
    (search_workBound d a hd i h hh table target none) hf
  simpa only [pair, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, two_mul, add_mul] using hh'

theorem pair_space : (pair d a hd i h hh table target).SpaceBound
    (activeCap (q := q) d i h table) (recordsCap d i h table) := by
  apply Execution.bind_space
  · exact search_space d a hd i h hh table target none
  · intro o
    cases o with
    | none => intro outcome; exact Usage.empty_space _ _
    | some x => exact search_space d a hd i h hh table target (some x)

theorem targetRun_workBound :
    (targetRun d a hd i h hh table target).WorkBound
      ((2 * searchCap (Right d i h) * workScale (q := q) d i h table : ℕ) : ℝ) :=
  pair_workBound d a hd i h hh table target

theorem targetRun_space : (targetRun d a hd i h hh table target).SpaceBound
    (activeCap (q := q) d i h table) (recordsCap d i h table) :=
  pair_space d a hd i h hh table target

end PESS.CompactExecutionBounds
