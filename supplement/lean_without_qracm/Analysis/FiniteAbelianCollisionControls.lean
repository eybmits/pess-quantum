import Analysis.FiniteAbelianCollisionMarker
import PESS.CompactBoundaryWord
import PESS.NativeSearchReflection

/-! A table-free control circuit checks the padding, the tag and the
excluded rank. All three are computed in fixed-width words. -/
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

open SignedWordProgram CompactBoundaryWord

def controls {w n : ℕ} (size : ℕ) (excluded : Option ℕ) (rank tag flag : Fin n) :
    WordArithmeticProgram.Program w n (n + 11) :=
  .step (.const (BitVec.ofNat w size)) <|
  .step (.less (old rank 1) (fresh (n := n) (k := 1) 0 (by decide))) <|
  .step (.const 0) <|
  .step (.equal (old tag 3) (fresh (n := n) (k := 3) 2 (by decide))) <|
  .step (.const (BitVec.ofNat w (excluded.getD 0))) <|
  .step (.equal (old rank 5) (fresh (n := n) (k := 5) 4 (by decide))) <|
  .step (.const (PESS.WordArithmeticProgram.booleanWord w excluded.isSome)) <|
  .step (.select (fresh (n := n) (k := 7) 6 (by decide))
    (fresh (n := n) (k := 7) 5 (by decide)) (fresh (n := n) (k := 7) 2 (by decide))) <|
  .step (.select (fresh (n := n) (k := 8) 7 (by decide))
    (fresh (n := n) (k := 8) 2 (by decide)) (old flag 8)) <|
  .step (.select (fresh (n := n) (k := 9) 3 (by decide))
    (fresh (n := n) (k := 9) 8 (by decide)) (fresh (n := n) (k := 9) 2 (by decide))) <|
  .step (.select (fresh (n := n) (k := 10) 1 (by decide))
    (fresh (n := n) (k := 10) 9 (by decide)) (fresh (n := n) (k := 10) 2 (by decide))) <|
  .done _

def excluded (ban : Option D₀) := ban.map fun x => (n₀ x).val

def checkCode (ban : Option D₀) :=
  controls (w:=w d) (∏ i,d i) (excluded d ban) (0:Fin 3) 1 2

def inputControls (z : S₀) : Fin 3 → BitVec (w d) :=
  ![BitVec.ofNat (w d) z.1.val,BitVec.ofNat (w d) z.2.val,
    WordArithmeticProgram.booleanWord (w d) (equalFlag q d a target (decodeRank d z.1))]

def test (ban : Option D₀) (z : S₀) : Bool :=
  ((checkCode d ban).eval (inputControls q d a target z) (guardResult (n:=3))).getLsbD 0

omit [∀ j, NeZero (q j)] in
theorem test_correct (ban : Option D₀) : test q d a target ban = marker q d a target ban := by
  funext z
  have fit : R d < 2 ^ w d := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w rangeBits; omega))
  have sz : (∏ i,d i) < 2 ^ w d := (QuantumPaddedExecution.sourceDimension_bounds (Q d)).1.trans_lt fit
  have ra : z.1.val < 2 ^ w d := (rankAddress d z.1).isLt.trans fit
  have ta : z.2.val < 2 ^ w d := z.2.isLt.trans_le ((show 4 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by unfold w rangeBits; omega)))
  have ex (e : ℕ) (h : e ∈ excluded d ban) : e < 2^w d := by
    cases ban with
    | none => simp [excluded] at h
    | some x =>
      simp [excluded] at h
      subst e
      exact (n₀ x).isLt.trans ((digit_card d).trans_lt sz)
  have G := guard_correct (NeZero.pos (w d)) _ _ _ (excluded d ban) sz ra ta ex
    (0:Fin 3) 1 2 (inputControls q d a target z) rfl rfl
  apply G.trans
  have Hb (b : Bool) : (WordArithmeticProgram.booleanWord (w d) b).getLsbD 0 = b := by
    cases b <;> simp [WordArithmeticProgram.booleanWord,NeZero.pos (w d)]
  have E : (inputControls q d a target z 2).getLsbD 0 =
      equalFlag q d a target (decodeRank d z.1) := Hb _
  rw [E]
  cases ban <;> apply Bool.eq_iff_iff.mpr <;>
    simp [excluded,marker,guardRank,Fin.val_eq_zero_iff,and_assoc,and_comm,and_left_comm]

end
end PESS.FiniteAbelianCollision
