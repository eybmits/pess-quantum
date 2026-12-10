import Analysis.FiniteAbelianRadixPrograms

/-! Full finite-word outputs of the rank and digit arithmetic. The same
lowered circuits define the actions on entangled registers and their costs. -/
namespace PESS.FiniteAbelianRadixNative
open scoped BigOperators
open QuantumAmplification QuantumAngleCircuit QuantumAngleWorkspace QuantumCleanCircuit RawProgram RawWordLowering
open FiniteAbelianRadixPrograms FiniteAbelianUniform FiniteAbelianCoefficients
noncomputable section
set_option maxHeartbeats 1500000
variable {k n bits : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)]

def wires (b : Build n Fin) (i : Fin bits) := (b.result,i)
abbrev prog (b : Build n Fin) (w : ℕ) := (RawWordNative.lowered w b.code).code
abbrev outputs (b : Build n Fin) (w : ℕ) := RawWordNative.outputBits b.code (wires b (bits:=w))

def number (w j : ℕ) : Word w := (BitVec.ofNat w j).toFin

theorem computed (w : ℕ) [NeZero w] (b : Build n Fin) (v : Fin n → ℤ) (j : ℕ)
    (hs : SafeTrace w b.code v) (hv : b.code.eval v b.result=(j:ℤ)) :
    WordArithmeticQuantum.outputWord (prog b w) (outputs b w) (fun i => SignedWord.encode w (v i))=number w j := by
  apply BooleanCompiler.state_ext
  intro i
  rw [WordArithmeticQuantum.outputWord,fromBits_read]
  dsimp only [prog,outputs,RawWordNative.outputBits,wires]
  rw [RawWordNative.source_output _ _ hs,hv]
  simp only [SignedWord.encode,BitVec.ofInt_natCast,number]
  rfl

omit [∀ i,NeZero (q i)] in
private theorem fit : R q<2^w q := by
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold w FiniteAbelianDigitProgram.rangeBits; omega))

def addressInput (j : Fin (R q)) : Fin 1 → BitVec (w q) := fun i => SignedWord.encode (w q) (addr q j i)
def digitInput (s : Group q) : Fin k → BitVec (w q) := fun i => SignedWord.encode (w q) (ints q s i)

omit [∀ i,NeZero (q i)] in
private theorem a_inj : Function.Injective (addressInput q) := by
  intro i j h
  have he := congrArg (fun f => (f (0:Fin 1)).toNat) h
  apply Fin.ext
  simpa [addressInput,addr,SignedWord.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (i.isLt.trans (fit q)),
    Nat.mod_eq_of_lt (j.isLt.trans (fit q))] using he

theorem digit_fit (s : Group q) (i : Fin k) : (s i).val<2^w q := by
  have h : q i≤Q q := Nat.le_of_dvd (NeZero.pos _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  exact (s i).val_lt.trans_le (h.trans ((QuantumPaddedExecution.sourceDimension_bounds _).1.trans (fit q).le))

private theorem d_inj : Function.Injective (digitInput q) := by
  intro s t h
  funext i
  apply ZMod.val_injective
  have he := congrArg (fun f => (f i).toNat) h
  simpa only [digitInput,ints,SignedWord.encode,BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (digit_fit q s i),
    Nat.mod_eq_of_lt (digit_fit q t i)] using he

variable {J : Type*} [Fintype J]

def copyDigit (i : Fin k) (v : State (Fin (R q) × (Word (w q) × J))) :=
  FiniteAbelianWordAction.action (prog (unrank q i) (w q)) (outputs (unrank q i) (w q)) (addressInput q) v

def copyRank (v : State (Group q × (Word (w q) × J))) :=
  FiniteAbelianWordAction.action (prog (rank q) (w q)) (outputs (rank q) (w q)) (digitInput q) v

theorem copyDigit_correct (i : Fin k) (v : State (Fin (R q) × (Word (w q) × J))) :
    copyDigit q i v=fun x => v (x.1,wordXor x.2.1 (number (w q) (FiniteAbelianDigitProgram.digit q x.1.val i)),x.2.2) := by
  rw [copyDigit,FiniteAbelianWordAction.action_correct _ _ _ (a_inj q)]
  funext x
  simp only [FiniteAbelianWordAction.xorBasis,FiniteAbelianWordAction.outWord]
  have h : WordArithmeticQuantum.outputWord (prog (unrank q i) (w q)) (outputs (unrank q i) (w q)) (addressInput q x.1) = _ := computed _ _ _ _ (unrank_safe q x.1 i) (unrank_correct q x.1 i)
  rw [h]

theorem copyRank_correct (v : State (Group q × (Word (w q) × J))) :
    copyRank q v=fun x => v (x.1,wordXor x.2.1 (number (w q) ((digits q).symm x.1).val),x.2.2) := by
  rw [copyRank,FiniteAbelianWordAction.action_correct _ _ _ (d_inj q)]
  funext x
  simp only [FiniteAbelianWordAction.xorBasis,FiniteAbelianWordAction.outWord]
  have h : WordArithmeticQuantum.outputWord (prog (rank q) (w q)) (outputs (rank q) (w q)) (digitInput q x.1) = _ := computed _ _ _ _ (rank_safe q x.1) (rank_correct q x.1)
  rw [h]

def events (w : ℕ) [NeZero w] (b : Build n Fin) :=
  (RawWordNative.native b.code (wires b (bits:=w))).eventCost.card
def qubits (w : ℕ) [NeZero w] (b : Build n Fin) := WordArithmeticQuantum.physicalBits (prog b w) w

theorem costs (w : ℕ) [NeZero w] (b : Build n Fin) :
    let nodes := n*w+1+559*(w+1)^2*b.code.steps
    events w b≤12*nodes+2*w ∧ qubits w b≤n*w+3*nodes+w := by
  have h := RawWordNative.native_event_bound b.code (wires b (bits:=w))
  have g := WordArithmeticProgram.compiled_size (prog b w)
  have hc := (prog b w).cost_bound
  have hl := lower_steps (w:=w) b.code (fun i => i)
  have hl' := Nat.mul_le_mul_left (43*(w+1)^2) hl
  change 43*(w+1)^2*(prog b w).steps≤_ at hl'
  constructor
  · exact h
  · unfold qubits WordArithmeticQuantum.physicalBits
    nlinarith

end
end PESS.FiniteAbelianRadixNative
