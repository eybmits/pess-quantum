import Analysis.QRACMPhysicalRegisters

/-! A bounded native tag for a contiguous arm of one tape entry.
The inputs are the (padded) address, ticket, padding tag and half bit. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg
open WindowCappedPivot WindowCappedTables SearchExecution
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- Setting `check` to false recovers the readback guard after all
controlled iterations. Only the marker compares the ticket with a stage. -/
def armGuard (w lo hi stage : ℕ) (side check : Bool) : Program w 4 18 :=
  .step (.const 0) <|
  .step (.const (BitVec.ofNat w lo)) <|
  .step (.const (BitVec.ofNat w hi)) <|
  .step (.const (BitVec.ofNat w stage)) <|
  .step (.const (booleanWord w side)) <|
  .step (.less 0 5) <|
  .step (.less 0 6) <|
  .step (.less 7 1) <|
  .step (.equal 2 4) <|
  .step (.equal 3 8) <|
  .step (.select 9 4 10) <|
  .step (.select 12 14 4) <|
  .step (.select 13 15 4) <|
  .step (if check then .select 11 16 4 else .copy 16) <|
  .done _

private theorem guard_eval (w lo hi stage : ℕ) [NeZero w] (side check : Bool)
    (u : Fin 4 → BitVec w) :
    let a := if (u 0).ult (BitVec.ofNat w lo) then 0 else booleanWord w ((u 0).ult (BitVec.ofNat w hi))
    let b := if u 2 == 0 then a else 0
    let c := if u 3 == booleanWord w side then b else 0
    (armGuard w lo hi stage side check).eval u 17 =
      if check then (if (BitVec.ofNat w stage).ult (u 1) then c else 0) else c := by
  have hb (b : Bool) : (booleanWord w b).getLsbD 0 = b := by cases b <;> simp [booleanWord,NeZero.pos w]
  cases check <;> simp [armGuard,Program.eval,Op.eval,Fin.snoc,hb] <;> rfl

theorem guard_correct (w lo hi stage address ticket tag : ℕ) [NeZero w] (side check sector : Bool)
    (hlo : lo<2^w) (hhi : hi<2^w) (hs : stage<2^w) (ha : address<2^w) (ht : ticket<2^w)
    (hg : tag<2^w) :
    let u : Fin 4 → BitVec w := ![BitVec.ofNat w address,BitVec.ofNat w ticket,BitVec.ofNat w tag,booleanWord w sector]
    ((armGuard w lo hi stage side check).eval u 17).getLsbD 0 = true ↔
      lo≤address ∧ address<hi ∧ tag=0 ∧ sector=side ∧ (check=true → stage<ticket) := by
  intro u
  rw [guard_eval]
  have hb (b : Bool) : (booleanWord w b).getLsbD 0 = b := by cases b <;> simp [booleanWord,NeZero.pos w]
  have he : (booleanWord w sector == booleanWord w side) = (sector == side) := by
    cases sector <;> cases side <;> simp [booleanWord,NeZero.ne w]
  have tg : (BitVec.ofNat w tag == 0) = decide (tag=0) :=
    RankRecoveryWordProgram.nat_eq _ _ hg (by positivity)
  have less (a b : ℕ) (h : a<2^w) (h' : b<2^w) :
      (BitVec.ofNat w a).ult (BitVec.ofNat w b) = decide (a<b) := by
    simp [BitVec.ult,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h']
  change (if check then (if (BitVec.ofNat w stage).ult (BitVec.ofNat w ticket) then
    (if booleanWord w sector == booleanWord w side then
      (if BitVec.ofNat w tag == 0 then
        (if (BitVec.ofNat w address).ult (BitVec.ofNat w lo) then 0 else
          booleanWord w ((BitVec.ofNat w address).ult (BitVec.ofNat w hi))) else 0) else 0) else 0)
    else (if booleanWord w sector == booleanWord w side then
      (if BitVec.ofNat w tag == 0 then
        (if (BitVec.ofNat w address).ult (BitVec.ofNat w lo) then 0 else
          booleanWord w ((BitVec.ofNat w address).ult (BitVec.ofNat w hi))) else 0) else 0)).getLsbD 0 = true ↔ _
  rw [less _ _ hs ht,less _ _ ha hlo,less _ _ ha hhi,he,tg]
  cases check <;> simp [apply_ite (fun x : BitVec w => x.getLsbD 0),hb] <;> tauto

def guardEvents (w lo hi stage : ℕ) [NeZero w] (side check : Bool) :=
  (WordArithmeticNative.native (armGuard w lo hi stage side check)
    (fun _ : Fin 1 => (17,⟨0,NeZero.pos w⟩))).eventCost.card

theorem guard_bound (w lo hi stage : ℕ) [NeZero w] (side check : Bool) :
    guardEvents w lo hi stage side check ≤ 12*(4*w+1+602*(w+1)^2)+2 := by
  have h := WordArithmeticNative.native_event_bound (armGuard w lo hi stage side check)
    (fun _ : Fin 1 => (17,⟨0,NeZero.pos w⟩))
  have hs : (armGuard w lo hi stage side check).steps = 14 := rfl
  rw [hs] at h
  exact h.trans_eq (by ring)

end
end PESS.QRACMPhysicalBudget
