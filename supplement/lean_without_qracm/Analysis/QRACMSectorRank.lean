import Analysis.QRACMTotalPreparation
import Analysis.QRACMPreparedWords
import Analysis.QRACMNativeRanks

/-! Right-half ranks come first. The high bit of the source register selects
the sector, and the remaining bits are precisely the original mask. -/
namespace PESS.QRACMSectorRank
open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit QuantumCleanCircuit
open ModularBranchLaw QRACMPrepared QRACMTotalPreparation WindowCappedPivot
noncomputable section
open Classical
variable (l r : List ℕ)

def count := 2^r.length+2^l.length
instance : NeZero (count l r) := ⟨by unfold count; positivity⟩

private theorem cap (bal : l.length≤r.length) : count l r ≤ 2^(r.length+1) := by
  have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bal
  unfold count; rw [pow_succ]; omega

theorem width (bal : l.length≤r.length) : indexBits (count l r)=r.length+1 := by
  have hi := NumericSamplerResources.indexBits_le _ _ (NeZero.pos _) (cap l r bal)
  have low : 2^r.length<count l r := by exact Nat.lt_add_of_pos_right (by positivity)
  have h := (sourceDimension_bounds (count l r)).1
  rw [←indexBits_dimension] at h
  have gt := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (low.trans_le h)
  omega

def name {s : List ℕ} (x : Word s) := PaddedDense.code x.val

theorem name_lt {s : List ℕ} (x : Word s) : name x<2^s.length := x.property ▸ PaddedDense.code_lt x.val

def rank : Word l ⊕ Word r → Fin (count l r)
  | .inl x => ⟨2^r.length+name x,Nat.add_lt_add_left (name_lt x) _⟩
  | .inr y => ⟨name y,(name_lt y).trans_le (Nat.le_add_right ..)⟩

def word (s : List ℕ) (n : ℕ) : Word s := ⟨PaddedDense.digits s.length n,PaddedDense.digits_length ..⟩

def unrank (i : Fin (count l r)) : Word l ⊕ Word r :=
  if i.val<2^r.length then .inr (word r i.val) else .inl (word l (i.val-2^r.length))

theorem word_name {s : List ℕ} (x : Word s) : word s (name x)=x := by
  apply Subtype.ext; change PaddedDense.digits s.length (PaddedDense.code x.val)=x.val
  simpa only [x.property] using PaddedDense.digits_code x.val

theorem rank_equiv : Function.Bijective (rank l r) := by
  have left (x : Word l ⊕ Word r) : unrank l r (rank l r x)=x := by
    cases x with
    | inl a => simp [rank,unrank,Nat.not_lt_of_ge (Nat.le_add_right ..),word_name]
    | inr b => simp [rank,unrank,name_lt,word_name]
  have right (i : Fin (count l r)) : rank l r (unrank l r i)=i := by
    apply Fin.ext
    unfold unrank
    split
    next h => exact PaddedDense.code_digits _ _ h
    next h => have cap := i.isLt; unfold count at cap
              have hleft : i.val-2^r.length<2^l.length := by omega
              change 2^r.length+PaddedDense.code (PaddedDense.digits l.length _)=i.val
              rw [PaddedDense.code_digits _ _ hleft]; omega
  exact ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩

/-- The mask name and sector can be read directly from the native rank bits. -/
theorem wires (bal : l.length≤r.length) (x : Word l ⊕ Word r) :
    let i := (rank l r x).val
    (decide (i<2^r.length))=x.elim (fun _=>false) (fun _=>true) ∧
      i%2^r.length=x.elim name name := by
  cases x with
  | inl a => have ha := (name_lt a).trans_le (Nat.pow_le_pow_right (by decide) bal)
             simp [rank,Nat.mod_eq_of_lt ha]
  | inr b => simp [rank,name_lt,Nat.mod_eq_of_lt (name_lt b)]

variable (q : ℕ) [NeZero q]

/-- The physical rank preparation has the amplitude required at every
emitted label, with the success flag fixed and no padded rank occupied. -/
theorem amplitudes (x : Word l ⊕ Word r) :
    QRACMNativeRanks.amplitude (count l r) (QRACMNativeRanks.address (count l r) (rank l r x)) =
      (Real.sqrt ((Fintype.card (Word l):ℝ)+Fintype.card (Word r)):ℂ)⁻¹ := by
  rw [QRACMNativeRanks.amplitude,FiniteAbelianUniformExecution.run_apply,FiniteAbelianUniform.initialization_zero,
      FiniteAbelianUniform.state_at]
  change (if (true && decide ((rank l r x).val<count l r)) then _ else _) = _
  have hit : (true && decide ((rank l r x).val<count l r))=true := by
    rw [decide_eq_true (rank l r x).isLt]; rfl
  rw [ite_eq_left hit]
  simp only [WindowCappedTables.count_words,count,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  rw [add_comm (2^(r.length):ℝ)]

end
end PESS.QRACMSectorRank
