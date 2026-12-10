import Analysis.QRACMPreparedTapedRecoveryUnitary
import Analysis.QRACMPreparedPaddedLoad

/-! Native taped recovery, spectral preparation and finite rotations on a
single padded workspace. The original residue is the shared label register. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumHadamard QuantumPaddedExecution QuantumSourceCircuit
open QuantumAngleCircuit QuantumAngleEncoding WindowCappedTables WindowCappedHalves DenseAlgorithmTape PaperWindowTickets
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

private local instance jointRecoveryBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

private def extendOnLeft {A B : Type} [Fintype A] [Fintype B] (U : Unitary A) : Unitary (A ⊕ B) where
  toLinearEquiv := {
    toFun := fun v x => match x with | .inl a => U (fun x => v (.inl x)) a | .inr b => v (.inr b)
    invFun := fun v x => match x with | .inl a => U.inverse (fun x => v (.inl x)) a | .inr b => v (.inr b)
    left_inv := by
      intro v; funext x
      cases x with
      | inl a => exact congrFun (U.inverse_apply (fun x => v (.inl x))) a
      | inr b => rfl
    right_inv := by
      intro v; funext x
      cases x with
      | inl a => exact congrFun (U.apply_inverse (fun x => v (.inl x))) a
      | inr b => rfl
    map_add' := by
      intro u v; funext x
      cases x with
      | inl a => exact congrFun (U.toLinearEquiv.map_add (fun x => u (.inl x)) (fun x => v (.inl x))) a
      | inr b => rfl
    map_smul' := by
      intro c v; funext x
      cases x with
      | inl a => exact congrFun (U.toLinearEquiv.map_smul c (fun x => v (.inl x))) a
      | inr b => rfl }
  preserves_overlap := by
    intro u v
    unfold overlap
    simp only [Fintype.sum_sum_type]
    change overlap (U (fun x => u (.inl x))) (U (fun x => v (.inl x))) + _ =
      overlap (fun x => u (.inl x)) (fun x => v (.inl x)) + _
    rw [U.preserves_overlap]
    rfl

variable {q : ℕ} [NeZero q]

abbrev RecoveryTail (left right : List ℕ) (dl dr t copies b : ℕ) :=
  (Fin copies → TicketSpace (RecoveryAddress (q:=q) left right dl dr t)) × Word b

abbrev JointPreparedLayout (left right : List ℕ) (dl dr t copies b m n r : ℕ) :=
  PaddedSpectralLayout q m n r × RecoveryTail (q:=q) left right dl dr t copies b

private abbrev SpectralSpectator (q m r : ℕ) := (ZMod (2^m) × FiniteAbelianUniform.Register q) × (Word (width r) × Bool)

variable (left right : List ℕ) (dl dr t copies b m n r : ℕ)

abbrev jointResidueValid (x : JointPreparedLayout (q:=q) left right dl dr t copies b m n r) := x.1.1.2.1.1.toNat<q

/-- The shared padded label, original mask, and search trials are the same
registers read by the two component programs. -/
def jointRecoveryLayout (hq : q≤2^n) :
    TapedRecoveryShape (q:=q) left right dl dr t copies b × SpectralSpectator q m r ≃
      {x : JointPreparedLayout (q:=q) left right dl dr t copies b m n r // jointResidueValid left right dl dr t copies b m n r x} where
  toFun x := ⟨(((x.1.1.1.1,((residueName n x.1.1.1.2,x.2.1.1),x.2.1.2)),x.2.2),
    (x.1.1.2,x.1.2)),by
      change (BitVec.ofNat n x.1.1.1.2.val).toNat<q
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.1.1.1.2.val_lt.trans_le hq)]
      exact x.1.1.1.2.val_lt⟩
  invFun x := (((((x.val.1.1.1,(x.val.1.1.2.1.1.toNat:ZMod q)),x.val.2.1),x.val.2.2),
    ((x.val.1.1.2.1.2,x.val.1.1.2.2),x.val.1.2)))
  left_inv x := by
    have he : ((residueName n x.1.1.1.2).toNat:ZMod q)=x.1.1.1.2 := by
      rw [residueName,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.1.1.1.2.val_lt.trans_le hq),ZMod.natCast_zmod_val]
    change ((((x.1.1.1.1,((residueName n x.1.1.1.2).toNat:ZMod q)),x.1.1.2),x.1.2),x.2)=x
    rw [he]
  right_inv x := by
    apply Subtype.ext
    have he : residueName n (x.val.1.1.2.1.1.toNat:ZMod q)=x.val.1.1.2.1.1 := by
      change BitVec.ofNat n ((x.val.1.1.2.1.1.toNat:ZMod q).val)=x.val.1.1.2.1.1
      rw [ZMod.val_natCast_of_lt x.property,BitVec.ofNat_toNat]
      apply BitVec.eq_of_toNat_eq
      simp
    change (((x.val.1.1.1,((residueName n (x.val.1.1.2.1.1.toNat:ZMod q),x.val.1.1.2.1.2),x.val.1.1.2.2)),
      x.val.1.2),x.val.2)=x.val
    rw [he]

private def jointRecoveryBranches (hq : q≤2^n) :
    (TapedRecoveryShape (q:=q) left right dl dr t copies b × SpectralSpectator q m r) ⊕
      {x : JointPreparedLayout (q:=q) left right dl dr t copies b m n r // ¬jointResidueValid left right dl dr t copies b m n r x} ≃
      JointPreparedLayout (q:=q) left right dl dr t copies b m n r :=
  (Equiv.sumCongr (jointRecoveryLayout left right dl dr t copies b m n r hq) (Equiv.refl _)).trans
    (Equiv.sumCompl (jointResidueValid left right dl dr t copies b m n r))

/-- The actual reversible half decoder uses the shared label and trials;
invalid padded residue columns and every Fourier/angle wire are retained. -/
def jointRecovery [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n) :
    Unitary (JointPreparedLayout (q:=q) left right dl dr t copies b m n r) := by
  classical
  exact reindex (jointRecoveryBranches left right dl dr t copies b m n r hq)
    (extendOnLeft (liftLeft (nativeTapedRecoveryUnitary left right dl dr t copies b seeds hl hr)))

/-- The combined preparation word uses one common register layout for the
native recovery, padded Fourier word and controlled angle load. -/
def jointPreparedCore [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (p s B : ℕ) : Unitary (JointPreparedLayout (q:=q) left right dl dr t copies b m n r) :=
  (jointRecovery left right dl dr t copies b m n r seeds hl hr hq).comp
    (liftLeft (paddedSpectralLoad m n p s B r left right))

/-- A zero-phase conjugation on the joint workspace reverses the actual
rotation, spectral and recovery stages in that order. -/
theorem jointPreparedCore_reflection [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    [DecidableEq (JointPreparedLayout (q:=q) left right dl dr t copies b m n r)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (p s B : ℕ) (z : JointPreparedLayout (q:=q) left right dl dr t copies b m n r)
    (v : State (JointPreparedLayout (q:=q) left right dl dr t copies b m n r)) :
    let U := jointPreparedCore left right dl dr t copies b m n r seeds hl hr hq p s B
    U (zeroPhase z (U.inverse v)) = sourceReflect (U (ket z)) v :=
  reflection_from_preparation (jointPreparedCore left right dl dr t copies b m n r seeds hl hr hq p s B) z v

end
end PESS.QRACMPrepared
