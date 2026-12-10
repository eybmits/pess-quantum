import Analysis.QRACMSectorKey
import Analysis.FiniteAbelianWordAction

/-! Initial word and half-key preparation for the modular sampler. The same
native reversible program supplies the computed key, gate count and live
qubit count. Its XOR specification holds with entangled spectator registers. -/
namespace PESS.QRACMSectorExecution
open QRACMSectorKey ModularBranchLaw WindowCappedPivot
open QuantumAmplification QuantumCleanCircuit QuantumAngleCircuit QuantumAngleWorkspace
open WordArithmeticProgram QuantumPreparation
noncomputable section
open Classical
variable (l r : List ℕ) (q : ℕ) [NeZero q]
abbrev Source := Word l ⊕ Word r
abbrev W := width l r q
instance : NeZero (W l r q) := ⟨by unfold W width; omega⟩
def selected (x : Source l r) := x.elim (key l q) (key r q)
def label (x : Source l r) := input l r (W l r q) (logical l r x)
def keyWord (x : Source l r) : QuantumAngleCircuit.Word (W l r q) :=
  (BitVec.ofNat (W l r q) (selected l r q x).val).toFin

omit [NeZero q] in
private theorem inj : Function.Injective (label l r q) := by
  intro x y he
  let w := W l r q
  have pos : 0<w := by unfold w W width; omega
  have fit (v : BitVec (l.length+r.length)) : v.toNat<2^w :=
    v.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w W width; omega))
  have side := congrArg (fun (v : Fin 2 → BitVec w) => (v 0).getLsbD 0) he
  have mask := congrArg (fun (v : Fin 2 → BitVec w) => (v 1).toNat) he
  change (booleanWord w (logical l r x).1).getLsbD 0=(booleanWord w (logical l r y).1).getLsbD 0 at side
  change (BitVec.ofNat w (logical l r x).2.toNat).toNat=(BitVec.ofNat w (logical l r y).2.toNat).toNat at mask
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fit _)] at mask
  have G := BitVec.eq_of_toNat_eq mask
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (QRACMPrepared.wordName_injective l _ (Nat.le_add_right ..) G)
    | inr b => simp [logical,booleanWord,pos] at side
  | inr a =>
    cases y with
    | inl b => simp [logical,booleanWord,pos] at side
    | inr b => exact congrArg Sum.inr (QRACMPrepared.wordName_injective r _ (Nat.le_add_left ..) G)

theorem computed (x : Source l r) :
    WordArithmeticQuantum.outputWord (program l r q (W l r q)) (outputs l r (W l r q)) (label l r q x)=keyWord l r q x := by
  apply BooleanCompiler.state_ext
  intro i
  rw [WordArithmeticQuantum.outputWord,fromBits_read]
  dsimp only [outputs,label]
  rw [program_correct]
  rfl

variable {J : Type} [Fintype J]
def load (v : State (Source l r × (QuantumAngleCircuit.Word (W l r q) × J))) :=
  FiniteAbelianWordAction.action (program l r q (W l r q)) (outputs l r (W l r q)) (label l r q) v

theorem load_correct (v : State (Source l r × (QuantumAngleCircuit.Word (W l r q) × J))) :
    load l r q v=fun x => v (x.1,wordXor x.2.1 (keyWord l r q x.1),x.2.2) := by
  rw [load,FiniteAbelianWordAction.action_correct _ _ _ (inj ..)]
  funext x
  simp only [FiniteAbelianWordAction.xorBasis,FiniteAbelianWordAction.outWord,computed]

def initial (x : Source l r × (QuantumAngleCircuit.Word (W l r q) × Unit)) : ℂ :=
  if x.2.1=0 then QRACMNativeRanks.amplitude (QRACMSectorRank.count l r)
    (QRACMNativeRanks.address _ (QRACMSectorRank.rank l r x.1)) else 0

def amp := (Real.sqrt ((Fintype.card (Word l):ℝ)+Fintype.card (Word r)):ℂ)⁻¹

/-- All occupied labels are native rank addresses, and every surviving word has
the correct key. The initial arithmetic work registers are restored. -/
theorem prepared (x : Source l r) (y : QuantumAngleCircuit.Word (W l r q)) :
    load l r q (initial l r q) (x,y,())=if y=keyWord l r q x then amp l r else 0 := by
  rw [load_correct]
  change (if wordXor y (keyWord l r q x)=0 then _ else _) = _
  have hx : wordXor y (keyWord l r q x)=0 ↔ y=keyWord l r q x := by
    constructor
    · intro h
      simpa only [wordXor_cancel,wordXor_zero_left] using congrArg (fun z => wordXor z (keyWord l r q x)) h
    · rintro rfl
      simpa only [wordXor_zero_left] using wordXor_cancel (0:QuantumAngleCircuit.Word _) (keyWord l r q x)
  simp only [hx,QRACMSectorRank.amplitudes,amp]

def nodes := 2*W l r q+1+43*(W l r q+1)^2*(7*(l.length+r.length)+5)
def events := (WordArithmeticNative.native (program l r q (W l r q)) (outputs l r (W l r q))).eventCost.card
def qubits := WordArithmeticQuantum.physicalBits (program l r q (W l r q)) (W l r q)

omit [NeZero q] in
theorem load_cost : events l r q≤12*nodes l r q+2*W l r q ∧
    qubits l r q≤2*W l r q+3*nodes l r q+W l r q := by
  have G := WordArithmeticNative.native_event_bound (program l r q (W l r q)) (outputs l r (W l r q))
  have H := compiled_size (program l r q (W l r q))
  have C := (program l r q (W l r q)).cost_bound
  rw [steps] at G C
  refine ⟨G,?_⟩
  unfold qubits WordArithmeticQuantum.physicalBits nodes
  omega

end
end PESS.QRACMSectorExecution
