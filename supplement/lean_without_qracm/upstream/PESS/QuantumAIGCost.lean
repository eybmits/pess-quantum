module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit
public import Mathlib.Tactic

@[expose] public section

/-!
# Upper size bounds for the actual verified bit-vector arithmetic compiler

The Standard Library bitblaster already proves the Boolean meaning of its
arithmetic circuits. This module bounds the actual cached graph growth,
including every possible cache miss. These bounds can be combined with the
native AIG compiler's gate ledger without postulating arithmetic oracles.
-/

namespace PESS.QuantumAIGCost

open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast

set_option maxHeartbeats 1200000

variable {α : Type} [Hashable α] [DecidableEq α]

/-- Cache hits and simplifications add no nodes; a miss adds at most one. -/
theorem mkGateCached_go_upper (aig : AIG α) (input : AIG.BinaryInput aig) :
    (AIG.mkGateCached.go aig input).aig.decls.size ≤ aig.decls.size + 1 := by
  rcases aig with ⟨decls, cache, hdag, hzero, hconst⟩
  unfold AIG.mkGateCached.go
  dsimp only
  split
  · simp
  · split
    all_goals simp
    all_goals split_ifs <;> simp

theorem mkGateCached_upper (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkGateCached input).aig.decls.size ≤ aig.decls.size + 1 := by
  unfold AIG.mkGateCached
  dsimp only
  split <;> apply mkGateCached_go_upper

theorem mkAndCached_upper (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkAndCached input).aig.decls.size ≤ aig.decls.size + 1 :=
  mkGateCached_upper aig input

theorem mkOrCached_upper (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkOrCached input).aig.decls.size ≤ aig.decls.size + 1 :=
  mkGateCached_upper aig (input.invert true true)

theorem mkXorCached_upper (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkXorCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkXorCached
  dsimp only
  calc
    _ ≤ _ + 1 := mkGateCached_upper _ _
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (mkGateCached_upper _ _) 1
    _ ≤ ((aig.decls.size + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkGateCached_upper _ _) 1) 1
    _ = _ := by omega

theorem mkFullAdderOut_upper (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderOut aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  unfold mkFullAdderOut
  dsimp only
  calc
    _ ≤ _ + 3 := mkXorCached_upper _ _
    _ ≤ (aig.decls.size + 3) + 3 := Nat.add_le_add_right (mkXorCached_upper _ _) 3
    _ = _ := by omega

theorem mkFullAdderCarry_upper (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderCarry aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  unfold mkFullAdderCarry
  dsimp only
  calc
    _ ≤ _ + 1 := mkOrCached_upper _ _
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (mkAndCached_upper _ _) 1
    _ ≤ ((_ + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (mkAndCached_upper _ _) 1) 1
    _ ≤ (((aig.decls.size + 3) + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (mkXorCached_upper _ _) 1) 1) 1
    _ = _ := by omega

theorem mkFullAdder_upper (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdder aig input).aig.decls.size ≤ aig.decls.size + 12 := by
  unfold mkFullAdder
  dsimp only
  calc
    _ ≤ _ + 6 := mkFullAdderCarry_upper _ _
    _ ≤ (aig.decls.size + 6) + 6 := Nat.add_le_add_right (mkFullAdderOut_upper _ _) 6
    _ = _ := by omega

/-- The remaining ripple-carry loop adds at most twelve nodes per bit. -/
theorem blastAdd_go_upper {w : ℕ} (aig : AIG α)
    (lhs rhs : AIG.RefVec aig w) (curr : ℕ) (hc : curr ≤ w)
    (cin : AIG.Ref aig) (s : AIG.RefVec aig curr) :
    (blastAdd.go aig lhs rhs curr hc cin s).aig.decls.size ≤
      aig.decls.size + 12 * (w - curr) := by
  unfold blastAdd.go
  dsimp only
  split
  next hi =>
    refine (blastAdd_go_upper _ _ _ _ _ _ _).trans ?_
    have hf := mkFullAdder_upper aig ⟨lhs.get curr hi, rhs.get curr hi, cin⟩
    omega
  next hi => simp
termination_by w - curr

theorem blastAdd_blast_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastAdd.blast aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  simpa only [blastAdd.blast, Nat.sub_zero] using
    blastAdd_go_upper aig input.lhs input.rhs 0 (Nat.zero_le _) (aig.mkConstCached false)
      (AIG.RefVec.emptyWithCapacity w)

/-- Actual Std addition circuit, with no assumption about cache behavior. -/
theorem blastAdd_upper {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastAdd aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  unfold blastAdd
  split <;> apply blastAdd_blast_upper

end PESS.QuantumAIGCost
