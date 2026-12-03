module

public import PESS.QuantumAIGCost

@[expose] public section

/-! Actual cached graph growth for vector maps, folds, comparisons, and multiplexers. -/

namespace PESS.QuantumAIGVectorCost

open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast
open QuantumAIGCost

set_option maxHeartbeats 1500000

variable {α : Type} [Hashable α] [DecidableEq α]

theorem map_go_upper (k : ℕ)
    (f : (aig : AIG α) → AIG.Ref aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.Ref f] [AIG.RefVec.LawfulMapOperator α f]
    (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + k)
    {w : ℕ} (aig : AIG α) (curr : ℕ) (hc : curr ≤ w)
    (s : AIG.RefVec aig curr) (input : AIG.RefVec aig w) :
    (AIG.RefVec.map.go aig curr hc s input f).aig.decls.size ≤
      aig.decls.size + k * (w - curr) := by
  unfold AIG.RefVec.map.go
  split
  next hi =>
    dsimp only
    refine (map_go_upper k f hf _ _ _ _ _).trans ?_
    have h := hf aig (input.get curr hi)
    have hgap : w - curr = (w - (curr + 1)) + 1 := by omega
    rw [hgap, Nat.mul_add, Nat.mul_one]
    omega
  next hi => simp
termination_by w - curr

theorem map_upper {w : ℕ} (aig : AIG α) (target : AIG.RefVec.MapTarget aig w)
    (k : ℕ) (hf : ∀ a input, (target.func a input).aig.decls.size ≤ a.decls.size + k) :
    (AIG.RefVec.map aig target).aig.decls.size ≤ aig.decls.size + k * w := by
  simpa only [AIG.RefVec.map, Nat.sub_zero] using
    map_go_upper k target.func hf aig 0 (Nat.zero_le _) (AIG.RefVec.emptyWithCapacity w) target.vec

theorem blastNot_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNot aig input).aig.decls.size = aig.decls.size := by
  have h := map_upper aig (⟨input, AIG.mkNotCached⟩ : AIG.RefVec.MapTarget aig w) 0
    (fun a r => by simp [AIG.mkNotCached])
  have hl := AIG.LawfulVecOperator.le_size (f := blastNot) aig input
  simp only [Nat.zero_mul, Nat.add_zero] at h
  exact Nat.le_antisymm h hl

theorem fold_go_upper (k : ℕ)
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + k)
    {w : ℕ} (aig : AIG α) (acc : AIG.Ref aig) (curr : ℕ) (input : AIG.RefVec aig w) :
    (AIG.RefVec.fold.go aig acc curr w input f).aig.decls.size ≤
      aig.decls.size + k * (w - curr) := by
  unfold AIG.RefVec.fold.go
  split
  next hi =>
    dsimp only
    refine (fold_go_upper k f hf _ _ _ _).trans ?_
    have h := hf aig ⟨acc, input.get curr hi⟩
    have hgap : w - curr = (w - (curr + 1)) + 1 := by omega
    rw [hgap, Nat.mul_add, Nat.mul_one]
    omega
  next hi => simp
termination_by w - curr

theorem fold_upper {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w)
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (k : ℕ) (hf : ∀ a input, (f a input).aig.decls.size ≤ a.decls.size + k) :
    (AIG.RefVec.fold aig input f).aig.decls.size ≤ aig.decls.size + k * w := by
  simpa only [AIG.RefVec.fold, Nat.sub_zero] using
    fold_go_upper k f hf aig (aig.mkConstCached true) 0 input

theorem zip_go_upper (k : ℕ)
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator α f]
    (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + k)
    {w : ℕ} (aig : AIG α) (curr : ℕ) (hc : curr ≤ w)
    (s : AIG.RefVec aig curr) (lhs rhs : AIG.RefVec aig w) :
    (AIG.RefVec.zip.go aig curr s hc lhs rhs f).aig.decls.size ≤
      aig.decls.size + k * (w - curr) := by
  unfold AIG.RefVec.zip.go
  split
  next hi =>
    dsimp only
    refine (zip_go_upper k f hf _ _ _ _ _ _).trans ?_
    have h := hf aig ⟨lhs.get curr hi, rhs.get curr hi⟩
    have hgap : w - curr = (w - (curr + 1)) + 1 := by omega
    rw [hgap, Nat.mul_add, Nat.mul_one]
    omega
  next hi => simp
termination_by w - curr

theorem zip_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w)
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator α f]
    (k : ℕ) (hf : ∀ a input, (f a input).aig.decls.size ≤ a.decls.size + k) :
    (AIG.RefVec.zip aig input f).aig.decls.size ≤ aig.decls.size + k * w := by
  simpa only [AIG.RefVec.zip, Nat.sub_zero] using
    zip_go_upper k f hf aig 0 (Nat.zero_le _) (AIG.RefVec.emptyWithCapacity w) input.lhs input.rhs

theorem mkBEqCached_upper (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkBEqCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkBEqCached
  dsimp only
  calc
    _ ≤ _ + 1 := mkGateCached_upper _ _
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (mkGateCached_upper _ _) 1
    _ ≤ ((aig.decls.size + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkGateCached_upper _ _) 1) 1
    _ = _ := by omega

theorem mkEq_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkEq aig input).aig.decls.size ≤ aig.decls.size + 4 * w := by
  unfold BVPred.mkEq
  dsimp only
  calc
    _ ≤ _ + 1 * w := fold_upper _ _ _ 1 mkAndCached_upper
    _ ≤ (aig.decls.size + 3 * w) + 1 * w :=
      Nat.add_le_add_right (zip_upper _ _ _ 3 mkBEqCached_upper) _
    _ = _ := by omega

theorem mkIfCached_upper (aig : AIG α) (input : AIG.TernaryInput aig) :
    (aig.mkIfCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkIfCached
  dsimp only
  calc
    _ ≤ _ + 1 := mkOrCached_upper _ _
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (mkAndCached_upper _ _) 1
    _ ≤ ((aig.decls.size + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkAndCached_upper _ _) 1) 1
    _ = _ := by omega

theorem ite_go_upper {w : ℕ} (aig : AIG α) (curr : ℕ) (hc : curr ≤ w)
    (discr : AIG.Ref aig) (lhs rhs : AIG.RefVec aig w) (s : AIG.RefVec aig curr) :
    (AIG.RefVec.ite.go aig curr hc discr lhs rhs s).aig.decls.size ≤
      aig.decls.size + 3 * (w - curr) := by
  unfold AIG.RefVec.ite.go
  split
  next hi =>
    dsimp only
    refine (ite_go_upper _ _ _ _ _ _ _).trans ?_
    have h := mkIfCached_upper aig ⟨discr, lhs.get curr hi, rhs.get curr hi⟩
    omega
  next hi => simp
termination_by w - curr

theorem ite_upper {w : ℕ} (aig : AIG α) (input : AIG.RefVec.IfInput aig w) :
    (AIG.RefVec.ite aig input).aig.decls.size ≤ aig.decls.size + 3 * w := by
  simpa only [AIG.RefVec.ite, Nat.sub_zero] using
    ite_go_upper aig 0 (Nat.zero_le _) input.discr input.lhs input.rhs (AIG.RefVec.emptyWithCapacity w)

theorem shiftLeft_go_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w)
    (distance curr : ℕ) (hc : curr ≤ w) (s : AIG.RefVec aig curr) :
    (blastShiftLeftConst.go aig input distance curr hc s).aig.decls.size = aig.decls.size := by
  unfold blastShiftLeftConst.go
  split
  · split <;> apply shiftLeft_go_size
  · rfl
termination_by w - curr

theorem shiftLeft_size {w : ℕ} (aig : AIG α) (input : AIG.ShiftTarget aig w) :
    (blastShiftLeftConst aig input).aig.decls.size = aig.decls.size := by
  apply shiftLeft_go_size

theorem zeroExtend_go_size (aig : AIG α) (w : ℕ) (input : AIG.RefVec aig w)
    (newWidth curr : ℕ) (hc : curr ≤ newWidth) (s : AIG.RefVec aig curr) :
    (blastZeroExtend.go aig w input newWidth curr hc s).aig.decls.size = aig.decls.size := by
  unfold blastZeroExtend.go
  split
  · split <;> apply zeroExtend_go_size
  · rfl
termination_by newWidth - curr

theorem zeroExtend_size {w : ℕ} (aig : AIG α) (input : AIG.ExtendTarget aig w) :
    (blastZeroExtend aig input).aig.decls.size = aig.decls.size := by
  apply zeroExtend_go_size

theorem blastNeg_upper {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNeg aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  unfold blastNeg
  dsimp only
  exact (blastAdd_upper _ _).trans_eq (by rw [blastNot_size])

theorem blastSub_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastSub aig input).aig.decls.size ≤ aig.decls.size + 24 * w := by
  unfold blastSub
  dsimp only
  calc
    _ ≤ _ + 12 * w := blastAdd_upper _ _
    _ ≤ (aig.decls.size + 12 * w) + 12 * w := Nat.add_le_add_right (blastNeg_upper _ _) _
    _ = _ := by omega

theorem overflow_go_upper {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (cin : AIG.Ref aig) :
    (mkOverflowBit.go aig lhs rhs curr cin).aig.decls.size ≤ aig.decls.size + 6 * (w - curr) := by
  unfold mkOverflowBit.go
  split
  next hi =>
    dsimp only
    refine (overflow_go_upper _ _ _ _ _).trans ?_
    have h := mkFullAdderCarry_upper aig ⟨lhs.get curr hi, rhs.get curr hi, cin⟩
    omega
  next hi => simp
termination_by w - curr

theorem overflow_upper (aig : AIG α) (input : OverflowInput aig) :
    (mkOverflowBit aig input).aig.decls.size ≤ aig.decls.size + 6 * input.w := by
  simpa only [mkOverflowBit, Nat.sub_zero] using
    overflow_go_upper aig input.vec.lhs input.vec.rhs 0 input.cin

theorem mkUlt_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkUlt aig input).aig.decls.size ≤ aig.decls.size + 6 * w := by
  unfold BVPred.mkUlt
  dsimp only [AIG.mkNotCached]
  exact (overflow_upper _ _).trans_eq (by rw [blastNot_size])

end PESS.QuantumAIGVectorCost
