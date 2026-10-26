module

public import PESS.QuantumAIGVectorCost
import all Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Udiv

@[expose] public section

/-!
# Quadratic graph bounds for the actual multiplier and divider

These are bounds on the returned graph of Std's verified shift/add and
shift/subtract compilers, including zero-divisor handling and every cache
miss. No abstract arithmetic-circuit existence theorem is used.
-/

namespace PESS.QuantumAIGArithmeticCost

open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast
open QuantumAIGCost QuantumAIGVectorCost

set_option maxHeartbeats 2500000

variable {α : Type} [Hashable α] [DecidableEq α]

theorem blastMul_go_upper {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (acc : AIG.RefVec aig w) :
    (blastMul.go aig lhs rhs curr acc).aig.decls.size ≤
      aig.decls.size + 15 * w * (w - curr) := by
  unfold blastMul.go
  split
  next hi =>
    have hgap : w - curr = (w - (curr + 1)) + 1 := by omega
    split
    · refine (blastMul_go_upper _ _ _ _ _).trans ?_
      rw [hgap, Nat.mul_add, Nat.mul_one]
      omega
    · dsimp only
      refine (blastMul_go_upper _ _ _ _ _).trans ?_
      calc
        _ ≤ (_ + 3 * w) + 15 * w * (w - (curr + 1)) :=
          Nat.add_le_add_right (ite_upper _ _) _
        _ ≤ ((_ + 12 * w) + 3 * w) + 15 * w * (w - (curr + 1)) :=
          Nat.add_le_add_right (Nat.add_le_add_right (blastAdd_upper _ _) _) _
        _ = aig.decls.size + 15 * w * (w - curr) := by
          rw [shiftLeft_size, hgap]
          ring
  next hi => simp
termination_by w - curr

theorem blastMul_blast_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastMul.blast aig input).aig.decls.size ≤ aig.decls.size + 15 * w ^ 2 := by
  unfold blastMul.blast
  split
  · simp
  next hw =>
    dsimp only
    calc
      _ ≤ _ + 15 * w * (w - 1) := blastMul_go_upper _ _ _ _ _
      _ ≤ (aig.decls.size + 3 * w) + 15 * w * (w - 1) :=
        Nat.add_le_add_right (ite_upper _ _) _
      _ ≤ _ := by
        have hpos : 0 < w := by omega
        have he : w - 1 + 1 = w := by omega
        nlinarith

theorem blastMul_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastMul aig input).aig.decls.size ≤ aig.decls.size + 15 * w ^ 2 := by
  unfold blastMul
  split <;> apply blastMul_blast_upper

theorem shiftConcat_size {w : ℕ} (aig : AIG α) (input : blastUdiv.ShiftConcatInput aig w) :
    (blastUdiv.blastShiftConcat aig input).aig.decls.size = aig.decls.size := by
  unfold blastUdiv.blastShiftConcat
  apply zeroExtend_size

/-- One actual shift/subtract division step adds at most 36w nodes. -/
theorem divStep_upper {w : ℕ} (aig : AIG α) (n d : AIG.RefVec aig w)
    (wn wr : ℕ) (q r : AIG.RefVec aig w) :
    (blastUdiv.blastDivSubtractShift aig n d wn wr q r).aig.decls.size ≤
      aig.decls.size + 36 * w := by
  unfold blastUdiv.blastDivSubtractShift
  dsimp only
  calc
    _ ≤ _ + 3 * w := ite_upper _ _
    _ ≤ (_ + 3 * w) + 3 * w := Nat.add_le_add_right (ite_upper _ _) _
    _ ≤ ((_ + 6 * w) + 3 * w) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkUlt_upper _ _) _) _
    _ ≤ (((_ + 24 * w) + 6 * w) + 3 * w) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (blastSub_upper _ _) _) _) _
    _ = _ := by simp only [shiftConcat_size]; omega

theorem divLoop_upper {w : ℕ} (aig : AIG α) (curr : ℕ) (n d : AIG.RefVec aig w)
    (wn wr : ℕ) (q r : AIG.RefVec aig w) :
    (blastUdiv.go aig curr n d wn wr q r).aig.decls.size ≤
      aig.decls.size + 36 * w * curr := by
  induction curr generalizing aig wn wr with
  | zero => simp [blastUdiv.go]
  | succ curr ih =>
    unfold blastUdiv.go
    dsimp only
    calc
      _ ≤ _ + 36 * w * curr := ih _ _ _ _ _ _ _
      _ ≤ (aig.decls.size + 36 * w) + 36 * w * curr :=
        Nat.add_le_add_right (divStep_upper _ _ _ _ _ _ _) _
      _ = _ := by ring

/-- Includes the actual zero-divisor branch, equality test, and final vector mux. -/
theorem blastUdiv_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastUdiv aig input).aig.decls.size ≤ aig.decls.size + 36 * w ^ 2 + 7 * w := by
  unfold blastUdiv
  dsimp only
  calc
    _ ≤ _ + 3 * w := ite_upper _ _
    _ ≤ (_ + 36 * w * w) + 3 * w := Nat.add_le_add_right (divLoop_upper _ _ _ _ _ _ _ _) _
    _ ≤ ((aig.decls.size + 4 * w) + 36 * w * w) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkEq_upper _ _) _) _
    _ = _ := by ring

theorem blastUmod_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastUmod aig input).aig.decls.size ≤ aig.decls.size + 36 * w ^ 2 + 7 * w := by
  unfold blastUmod
  dsimp only
  calc
    _ ≤ _ + 3 * w := ite_upper _ _
    _ ≤ (_ + 36 * w * w) + 3 * w := Nat.add_le_add_right (divLoop_upper _ _ _ _ _ _ _ _) _
    _ ≤ ((aig.decls.size + 4 * w) + 36 * w * w) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkEq_upper _ _) _) _
    _ = _ := by ring

end PESS.QuantumAIGArithmeticCost
