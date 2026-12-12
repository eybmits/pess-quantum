import Analysis.FiniteAbelianCollisionPrefix
import Analysis.FiniteAbelianRadixNative
import PESS.SearchReindex

/-! The mixed-radix decoder on the padded search basis. Each digit
is the result of a native quotient and remainder circuit. -/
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

omit [∀ i, NeZero (d i)] in
theorem digit_card : Fintype.card D₀ = ∏ i,d i := by
  simp [Digits,Fintype.card_pi]

def numbering : D₀ ≃ Fin (Fintype.card D₀) :=
  finPiFinEquiv.trans (finCongr (digit_card d).symm)

def rankAddress : Fin (searchDimension D₀) ≃ Fin (R d) :=
  finCongr (by rw [searchDimension,digit_card])

def digitOutput (r : Fin (searchDimension D₀)) (i : Fin m) :=
  let b := unrank d i
  WordArithmeticQuantum.outputWord (prog b (w d)) (outputs b (w d))
    (addressInput d (rankAddress d r))

theorem digit_output (r : Fin (searchDimension D₀)) (i : Fin m) :
    (digitOutput d r i).val = digit d r.val i := by
  have H := computed (w d) (unrank d i) (addr d (rankAddress d r)) _
    (unrank_safe d (rankAddress d r) i) (unrank_correct d (rankAddress d r) i)
  have he : (rankAddress d r).val = r.val := rfl
  have h : digit d r.val i < 2 ^ w d := by
    have le : d i ≤ Q d := Nat.le_of_dvd (NeZero.pos _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    apply (Nat.mod_lt _ (NeZero.pos (d i))).trans_le
    exact le.trans ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold w rangeBits Q; omega)))
  unfold digitOutput addressInput
  rw [H,he]
  exact Nat.mod_eq_of_lt h

def decodeRank (r : Fin (searchDimension D₀)) : D₀ :=
  fun i => ⟨(digitOutput d r i).val,by rw [digit_output]; exact Nat.mod_lt _ (NeZero.pos _)⟩

theorem decode_rank (r : Fin (searchDimension D₀)) (h : r.val < Fintype.card D₀) :
    decodeRank d r = (numbering d).symm ⟨r.val,h⟩ := by
  funext i
  apply Fin.ext
  change (digitOutput d r i).val = _
  rw [digit_output]
  unfold numbering
  simp only [Equiv.symm_trans_apply]
  unfold digit place
  rw [List.prod_ofFn]
  rfl

theorem decode_valid (x : D₀) : decodeRank d (indexWith (numbering d) x) = x := by
  rw [decode_rank d _ (indexWith_valid _ _)]
  exact (numbering d).symm_apply_apply _

end
end PESS.FiniteAbelianCollision
