import Analysis.FiniteAbelianCollisionFlag
import Analysis.FiniteAbelianCollisionRadix
import Analysis.FiniteAbelianCollisionSearch

/-! Padded addresses and nonzero tags never mark. A saved address is
compared in the rank register, before the second search can mark it. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open SearchExecution SearchReindex QuantumAmplification FiniteAbelianRadixPrograms
open FiniteAbelianDigitProgram FiniteAbelianRadixNative
variable [∀ i, NeZero (d i)]
local notation "D₀" => Digits d
local notation "S₀" => SearchBasis (Digits d)
variable (target : Group q)
local notation "V₀" => value d a
local notation "n₀" => numbering d

def equalFlag (x : D₀) :=
  let p := predicate q d a target
  let low := RawWordNative.lowered (width q d) p.code
  (low.code.eval (fun i => SignedWord.encode (width q d) (coordinateInput d x i))
    (low.registers p.result)).getLsbD 0

def guardRank (ban : Option D₀) (j : Fin (searchDimension D₀)) : Bool :=
  match ban with
  | none => true
  | some x => decide (j.val ≠ (n₀ x).val)

def allowed (ban : Option D₀) : D₀ → Bool :=
  match ban with
  | none => firstPredicate (V₀) target
  | some x => secondPredicate (V₀) target x

def marker (ban : Option D₀) (z : S₀) : Bool :=
  decide (z.1.val < ∏ i,d i) && equalFlag q d a target (decodeRank d z.1) &&
    guardRank d ban z.1 && decide (z.2 = 0)

theorem marker_eq (ban : Option D₀) :
    marker q d a target ban = markWith (n₀) (allowed q d a target ban) := by
  funext z
  rw [marker,markWith,←digit_card d]
  by_cases h : z.1.val < Fintype.card D₀
  · rw [dite_eq_left h,decide_eq_true h,Bool.true_and]
    have F (x : D₀) : equalFlag q d a target x = decide (V₀ x = target) :=
      native_predicate_bit q d a target x
    rw [F,decode_rank d _ h]
    cases ban with
    | none => simp [allowed,guardRank,firstPredicate]
    | some x =>
      have E : (n₀).symm ⟨z.1.val,h⟩ ≠ x ↔ z.1.val ≠ (n₀ x).val := by
        rw [ne_eq,Equiv.symm_apply_eq,← Fin.val_inj]
      simp only [allowed,guardRank,secondPredicate,E]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
  · rw [dite_eq_right h,decide_eq_false h]
    rfl

def readWeight (ban : Option D₀) (x : D₀) :=
  let mark := marker q d a target ban
  let port := (indexWith (n₀) x,(0:Fin 4))
  if mark port then
    (∑ j ∈ Finset.range (searchCap D₀), Complex.normSq (run uniformSource mark j port)) /
      searchCap D₀
  else 0

theorem read_weight (ban : Option D₀) (x : D₀) :
    readWeight q d a target ban x = outputWeight (allowed q d a target ban) x := by
  have P (p : D₀ → Bool) : markWith (n₀) p (indexWith (n₀) x,0) = p x := by
    rw [markWith,dite_eq_left (indexWith_valid _ _)]
    change (p ((n₀).symm ((n₀) x)) && decide ((0:Fin 4)=0)) = p x
    simp
  simp only [readWeight,marker_eq,P,runWith_refines,outputWeight,cappedOutputWeight]

theorem measured_pair (x y : D₀) :
    (twoSearch (V₀) target).weight (some (x,y)) =
      readWeight q d a target none x * readWeight q d a target (some x) y := by
  rw [read_weight,read_weight]
  rfl

end
end PESS.FiniteAbelianCollision
