import Historical.IntegerLimitedFairStream
import Mathlib.Logic.Equiv.Fin.Basic

/-! Connect the bounded-buffer rank program to both original birthday tapes
at each fixed table and target. The rank ordering of an address is an explicit
parameter; its implementation is part of the concrete table builder. -/
namespace PESS.IntegerLimitedFairBatch
open DenseBin DenseAlgorithmLaw PrimeHash PaperBirthday IntegerFairProgram
open IntegerLimitedBatch IntegerLimitedFairStream
open scoped BigOperators
noncomputable section
open Classical

variable {W : Type} [Fintype W] [DecidableEq W] {M : ℕ} [NeZero M]

private def terminal (cap : ℕ) (key : W → ℤ) (b : Option (Buffer W cap)) :=
  (b.map (fun t => t.words.reverse)).bind fun xs => (IntegerHeadlineBatches.sortScan key xs).1

def arm (B : DensePlan W) (t : B.Table) (v : B.Target) (e : Fin M ≃ B.Address)
    (k cap : ℕ) (key : W → ℤ) : Program (Option (W × W)) (k+k) :=
  match B.early t with
  | some z => dummy (some z) (k+k)
  | none => program (fun i => B.decode t v (e i)) (terminal cap key) (k+k) (some (empty W cap))

private def splitRanks (B : DensePlan W) (e : Fin M ≃ B.Address) (k : ℕ) :
    ((Fin k → B.Address) × (Fin k → B.Address)) ≃ (Fin (k+k) → Fin M) :=
  (Fin.appendEquiv k k).trans (Equiv.arrowCongr (Equiv.refl _) e.symm)

omit [Fintype W] [NeZero M] in
private theorem evaluate (B : DensePlan W) (t : B.Table) (v : B.Target) (e : Fin M ≃ B.Address)
    (k cap : ℕ) (key : W → ℤ) (tape : (Fin k → B.Address) × (Fin k → B.Address))
    (no : B.early t=none) :
    let code := fun i => B.decode t v (e i)
    terminal cap key (play code (List.ofFn (splitRanks B e k tape)) (some (empty W cap))) =
      capped B cap k key ((t,v),tape) := by
  dsimp only
  rw [terminal,replay_words,capped_spec]
  have data : (List.ofFn (splitRanks B e k tape)).filterMap (fun i => B.decode t v (e i)) =
      decodedTapes (B.decode t v) tape := by
    have r : splitRanks B e k tape = e.symm ∘ Fin.append tape.1 tape.2 := rfl
    rw [r,← List.map_ofFn,List.filterMap_map,List.ofFn_fin_append]
    simp [decodedTapes]
  rw [data]
  simp only [retained,no,Option.isSome_none,Bool.false_eq_true,ite_false,IntegerHeadlineBatches.finish]
  split <;> rfl

/-- Exact ideal law, including the actual pair and overflow failure. -/
theorem ideal_table (B : DensePlan W) (t : B.Table) (v : B.Target) (e : Fin M ≃ B.Address)
    (k cap : ℕ) (key : W → ℤ) (f : Option (W × W) → ℝ) :
    (idealLaw (arm B t v e k cap key)).expect f =
      (uniformLaw ((Fin k → B.Address) × (Fin k → B.Address))).expect
        (fun tape => f (capped B cap k key ((t,v),tape))) := by
  cases h : B.early t with
  | some z =>
    simp [arm,h,dummy_mean,capped,Law.expect_const]
  | none =>
    rw [arm,h]
    simp only
    rw [IntegerLimitedFairStream.ideal]
    rw [←uniform_equiv (splitRanks B e k)]
    apply congrArg (uniformLaw ((Fin k → B.Address) × (Fin k → B.Address))).expect
    funext tape
    rw [evaluate B t v e k cap key tape h]

theorem fair_table (B : DensePlan W) (t : B.Table) (v : B.Target) (e : Fin M ≃ B.Address)
    (k cap calls : ℕ) (key : W → ℤ) (f : Option (W × W) → Set.Icc (0:ℝ) 1) :
    (uniformLaw ((Fin k → B.Address) × (Fin k → B.Address))).expect
      (fun tape => (f (capped B cap k key ((t,v),tape))).val) -
    (fairLaw calls (arm B t v e k cap key)).expect (score f) ≤ ((k+k:ℕ):ℝ)/(32*(calls+1)) := by
  have h := loss calls (arm B t v e k cap key) f
  rwa [ideal_table] at h

end
end PESS.IntegerLimitedFairBatch
