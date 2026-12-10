import Analysis.QRACMPreparedTapedEvolution

/-! Native ticket control for the search-register diffusion. The two
Hadamard layers can run unconditionally because they cancel when the
middle phase is disabled. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedHalves SearchExecution TableWordPhase TableWordQuantum
open WordArithmeticProgram QuantumHadamard QuantumPreparation

noncomputable section

set_option maxHeartbeats 1500000

private def ticketZeroProgram (w k : ℕ) : WordArithmeticProgram.Program w 2 8 :=
  .step (.const 0) <|
  .step (.equal 0 2) <|
  .step (.bitnot 3) <|
  .step (.const (BitVec.ofNat w k)) <|
  .step (.less 5 1) <|
  .step (.select 6 4 2) <|
  .done _

private theorem ticketZeroProgram_eval (w k : ℕ) [NeZero w] (u : Fin 2 → BitVec w) :
    (ticketZeroProgram w k).eval u 7 =
      if (BitVec.ofNat w k).ult (u 1) then ~~~(booleanWord w (u 0 == 0)) else 0 := by
  have hb (b : Bool) : (booleanWord w b).getLsbD 0 = b := by cases b <;> simp [booleanWord,NeZero.pos w]
  simp [ticketZeroProgram, Program.eval, Op.eval,Fin.snoc,hb]

private theorem ticketZeroProgram_flag (w k : ℕ) [NeZero w] (a b : ℕ)
    (ha : a<2^w) (hb : b<2^w) (hk : k<2^w) :
    ((ticketZeroProgram w k).eval ![BitVec.ofNat w a,BitVec.ofNat w b] 7).getLsbD 0 =
      (decide (k<b) && decide (a≠0)) := by
  rw [ticketZeroProgram_eval]
  have he : (BitVec.ofNat w a == 0) = decide (a=0) := by
    change (BitVec.ofNat w a == BitVec.ofNat w 0)=_
    exact RankRecoveryWordProgram.nat_eq _ _ ha (by positivity)
  have hl : (BitVec.ofNat w k).ult (BitVec.ofNat w b) = decide (k<b) := by
    simp [BitVec.ult,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hb]
  have lb (c : Bool) : (booleanWord w c).getLsbD 0 = c := by cases c <;> simp [booleanWord,NeZero.pos w]
  have h0 : 0<w := NeZero.pos w
  change (if (BitVec.ofNat w k).ult (BitVec.ofNat w b) then
    ~~~(booleanWord w (BitVec.ofNat w a == 0)) else 0).getLsbD 0 = _
  rw [hl,he]
  by_cases h : k<b
  · simp only [h,decide_true,ite_true,BitVec.getLsbD_not,h0,Bool.true_and,lb,ne_eq,decide_not]
  · simp [h]

variable {X J : Type} [Fintype X] [Fintype J]

/-- The guarded zero phase is applied to an uninterrupted padded register
while the ticket and any other data remain coherent spectators. -/
def ticketZeroPhase (w k : ℕ) [NeZero w] (v : State (J × PaperWindowTickets.TicketSpace X)) :
    State (J × PaperWindowTickets.TicketSpace X) :=
  let C := TableWordProgram.arithmetic (ticketZeroProgram w k)
  logicalPhase C (7,⟨0,NeZero.pos w⟩)
    (fun x => (![BitVec.ofNat w (NativeSearchReflection.basisEquiv X x.2.2).val,
      BitVec.ofNat w x.2.1.val],(0,x))) v

theorem ticketZeroPhase_correct (w k : ℕ) [NeZero w]
    (hX : 2^(NativeSearchReflection.bits X)≤2^w) (hTicket : searchCap X≤2^w) (hk : k<2^w)
    (v : State (J × PaperWindowTickets.TicketSpace X)) :
    ticketZeroPhase w k v = phaseFlip (fun x => decide (k<x.2.1.val) && decide (x.2.2≠(0,0))) v := by
  unfold ticketZeroPhase
  rw [logicalPhase_correct _ _ _ (fun x y h => congrArg (fun z => z.2.2) h) (fun _ => rfl)]
  congr 2
  funext x
  have h := ticketZeroProgram_flag w k (NativeSearchReflection.basisEquiv X x.2.2).val x.2.1.val
    ((NativeSearchReflection.basisEquiv X x.2.2).isLt.trans_le hX) (x.2.1.isLt.trans_le hTicket) hk
  have hx : (NativeSearchReflection.basisEquiv X x.2.2).val = 0 ↔ x.2.2=(0,0) := by
    rw [←(NativeSearchReflection.basisEquiv X).injective.eq_iff,
      NativeSearchReflection.basisEquiv_zero]
    exact Iff.symm Fin.ext_iff
  simpa only [marker,TableWordProgram.arithmetic_eval,Fin.val_zero,ne_eq,hx] using h

def ticketHadamards (v : State (J × PaperWindowTickets.TicketSpace X)) :
    State (J × PaperWindowTickets.TicketSpace X) := fun x =>
  NativeSearchReflection.prepare X (fun a => v (x.1,x.2.1,a)) x.2.2

/-- Literal unconditional Hadamard words surrounding one native guarded
zero phase. Inactive ticket arms have exact identity action. -/
def nativeTicketDiffuse (w k : ℕ) [NeZero w] (v : State (J × PaperWindowTickets.TicketSpace X)) :=
  ticketHadamards (ticketZeroPhase w k (ticketHadamards v))

theorem nativeTicketDiffuse_correct (w k : ℕ) [NeZero w]
    (hX : 2^(NativeSearchReflection.bits X)≤2^w) (hTicket : searchCap X≤2^w) (hk : k<2^w)
    (v : State (J × PaperWindowTickets.TicketSpace X)) (x : J × PaperWindowTickets.TicketSpace X) :
    nativeTicketDiffuse w k v x =
      if k<x.2.1.val then sourceReflect uniformSource (fun a => v (x.1,x.2.1,a)) x.2.2 else v x := by
  rw [nativeTicketDiffuse,ticketZeroPhase_correct w k hX hTicket hk]
  by_cases h : k<x.2.1.val
  · simp only [h,ite_true,ticketHadamards]
    have he : (fun a : SearchBasis X => phaseFlip (fun z : J × PaperWindowTickets.TicketSpace X =>
        decide (k<z.2.1.val) && decide (z.2.2≠(0,0)))
        (ticketHadamards v) (x.1,x.2.1,a)) =
      NativeSearchReflection.zero X (NativeSearchReflection.prepare X (fun a => v (x.1,x.2.1,a))) := by
      funext a
      rw [NativeSearchReflection.zero_correct]
      by_cases ha : a=(0,0) <;> simp [phaseFlip,zeroPhase,ticketHadamards,h,ha]
    rw [he]
    exact congrFun (NativeSearchReflection.reflection_correct X (fun a => v (x.1,x.2.1,a))) x.2.2
  · simp only [h,ite_false,ticketHadamards]
    have he : (fun a : SearchBasis X => phaseFlip (fun z : J × PaperWindowTickets.TicketSpace X =>
        decide (k<z.2.1.val) && decide (z.2.2≠(0,0)))
        (ticketHadamards v) (x.1,x.2.1,a)) =
      NativeSearchReflection.prepare X (fun a => v (x.1,x.2.1,a)) := by
      funext a
      simp [phaseFlip,ticketHadamards,h]
    rw [he,NativeSearchReflection.prepare_correct,NativeSearchReflection.prepare_inverse]
    exact congrFun ((NativeSearchReflection.uniform X).apply_inverse _) x.2.2


/-- The gate count is from the two emitted Hadamard words and the compiled
compute/phase/uncompute word for the ticket-and-address comparator. -/
def nativeTicketDiffuseEvents (X : Type) [Fintype X] (w k : ℕ) [NeZero w] : ℕ :=
  2 * (NativeHadamard.circuit (NativeSearchReflection.bits X)).eventCost.card +
    TableWordPhaseResources.nativeEvents (TableWordProgram.arithmetic (ticketZeroProgram w k)) (7,⟨0,NeZero.pos w⟩)

theorem nativeTicketDiffuseEvents_bound (X : Type) [Fintype X] (w k : ℕ) [NeZero w] :
    nativeTicketDiffuseEvents X w k ≤ 2*NativeSearchReflection.bits X + 252000*(w+1)^2+5 := by
  have h := TableWordPhaseResources.nativeEvents_bound (TableWordProgram.arithmetic (ticketZeroProgram w k))
    (7,⟨0,NeZero.pos w⟩)
  have hs : (TableWordProgram.arithmetic (ticketZeroProgram w k)).steps=6 := rfl
  rw [hs] at h
  rw [nativeTicketDiffuseEvents,NativeHadamard.circuit_events]
  calc
    _ ≤ 2*NativeSearchReflection.bits X + (4000*(8+1)*(w+1)^2*(6+1)+5) := Nat.add_le_add_left h _
    _ = _ := by ring

variable {q : ℕ} [NeZero q]
open WindowCappedTables DenseAlgorithmTape

/-- The same guarded native diffusion now follows the actual retained
half-table phase on the original padded basis. -/
def nativeTapeStage (left right : List ℕ) (dl dr t : ℕ)
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (w k : ℕ) [NeZero w] (v : State (TapeSearch (q:=q) left right dl dr t)) :=
  nativeTicketDiffuse w k (paddedTapeMarker left right dl dr t rank seeds k v)

theorem nativeTapeStage_correct (left right : List ℕ) (dl dr t : ℕ)
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (w k : ℕ) [NeZero w]
    (hX : 2^(NativeSearchReflection.bits (TapeAddress (q:=q) left right dl dr t))≤2^w)
    (hTicket : searchCap (TapeAddress (q:=q) left right dl dr t)≤2^w) (hk : k<2^w)
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    nativeTapeStage left right dl dr t rank seeds w k v = paddedTapeStage left right dl dr t rank seeds k v := by
  funext x
  rw [nativeTapeStage,nativeTicketDiffuse_correct w k hX hTicket hk]
  simp [paddedTapeStage,NativeSearchReflection.reflection_correct]


/-- The selected word width fits every ticket and stage in the schedule. -/
def nativeTicketWidth (X : Type) [Fintype X] : ℕ :=
  NativeSearchReflection.bits X + (searchCap X).log2 + 1

instance nativeTicketWidth_neZero (X : Type) [Fintype X] : NeZero (nativeTicketWidth X) :=
  ⟨by unfold nativeTicketWidth; omega⟩

theorem nativeTicketWidth_dimensions (X : Type) [Fintype X] :
    2^(NativeSearchReflection.bits X)≤2^nativeTicketWidth X ∧ searchCap X≤2^nativeTicketWidth X := by
  refine ⟨Nat.pow_le_pow_right (by decide) (by unfold nativeTicketWidth; omega),?_⟩
  by_cases h : searchCap X=0
  · simp [h]
  · have fit : searchCap X < 2^((searchCap X).log2+1) := (Nat.log2_lt h).mp (by omega)
    exact fit.le.trans (Nat.pow_le_pow_right (by decide) (by unfold nativeTicketWidth; omega))

variable (left right : List ℕ) (dl dr t : ℕ)

def nativeTapeStages (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t) :
    ℕ → State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t)
  | 0,v => v
  | k+1,v => nativeTapeStage left right dl dr t rank seeds
      (nativeTicketWidth (TapeAddress (q:=q) left right dl dr t)) k (nativeTapeStages rank seeds k v)

theorem nativeTapeStages_correct (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (k : ℕ) (hk : k≤searchCap (TapeAddress (q:=q) left right dl dr t))
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    nativeTapeStages left right dl dr t rank seeds k v = paddedTapeStages left right dl dr t rank seeds k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨ha,hb⟩ := nativeTicketWidth_dimensions (TapeAddress (q:=q) left right dl dr t)
    have hk' : k<2^nativeTicketWidth (TapeAddress (q:=q) left right dl dr t) := lt_of_lt_of_le hk hb
    simp only [nativeTapeStages,paddedTapeStages]
    rw [nativeTapeStage_correct left right dl dr t rank seeds _ k ha hb hk', ih (Nat.le_of_succ_le hk)]

end
end PESS.QRACMPrepared
