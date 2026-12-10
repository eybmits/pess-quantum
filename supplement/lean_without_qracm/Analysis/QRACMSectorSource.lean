import Analysis.QRACMSectorExecution

/-! The initialized binary rank and the native arithmetic matrix prepare the
full half-word state used by the erasure circuit, including dirty-label
and duplicate-residue cases. -/
namespace PESS.QRACMSectorSource
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit QuantumAngleWorkspace
open QRACMSectorExecution QRACMSectorKey ModularBranchLaw WindowCappedPivot
open FiniteAbelianUniform QuantumPaddedExecution
noncomputable section
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable (l r : List ℕ)
abbrev count := QRACMSectorRank.count l r

private theorem compose {A B C : Type} [Fintype A] [Fintype B] (f : A → B) (g : B → C) (v : State A) :
    embedState g (embedState f v)=embedState (g ∘ f) v := by
  classical
  funext z
  unfold embedState
  have split (b : B) : (if g b=z then ∑ a, if f a=b then v a else 0 else 0)=
      ∑ a, if f a=b then (if g b=z then v a else 0) else 0 := by
    by_cases h : g b=z <;> simp [h]
  simp_rw [split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Function.comp_apply]

def address (x : Source l r) := QRACMNativeRanks.address (count l r) (QRACMSectorRank.rank l r x)

theorem native_source : QRACMNativeRanks.amplitude (count l r)=embedState (address l r) (fun _=>amp l r) := by
  have inj : Function.Injective (address l r) := by
    intro x y he
    apply (QRACMSectorRank.rank_equiv l r).1
    exact Fin.ext (congrArg (fun (t : Register (count l r)) => t.1.val) he)
  funext z
  by_cases h : ∃ x,address l r x=z
  · obtain ⟨x,rfl⟩ := h
    rw [embedState_apply _ inj]
    exact QRACMSectorRank.amplitudes l r x
  · rw [embedState_outside _ _ _ (by simpa only [not_exists] using h)]
    apply QRACMNativeRanks.rejected_zero
    rintro ⟨flag,range⟩
    obtain ⟨x,hx⟩ := (QRACMSectorRank.rank_equiv l r).2 ⟨z.1.val,range⟩
    exact h ⟨x,Prod.ext (Fin.ext (show (QRACMSectorRank.rank l r x).val=z.1.val from congrArg Fin.val hx)) flag.symm⟩

/-- All rank bits except the high bit are the mask. The high bit is negated
to obtain the sector, and unused mask wires start at zero. -/
def wire (z : Register (count l r)) : (Bool × BitVec (l.length+r.length)) × Bool :=
  ((decide (z.1.val<2^r.length),BitVec.ofNat _ (z.1.val%2^r.length)),z.2)

theorem wired (bal : l.length≤r.length) : embedState (wire l r) (QRACMNativeRanks.amplitude (count l r)) =
    embedState (fun x => (logical l r x,true)) (fun _=>amp l r) := by
  rw [native_source,compose]
  congr 1
  funext x
  have hw := QRACMSectorRank.wires l r bal x
  unfold Function.comp wire address QRACMNativeRanks.address
  dsimp only
  rw [hw.1,hw.2]
  cases x <;> rfl

variable (q : ℕ) [NeZero q]
abbrev logicalOut := QRACMTotalPreparation.encode (key l q) (key r q)
  (QRACMPrepared.wordName (l.length+r.length)) (QRACMPrepared.wordName (l.length+r.length))
abbrev dst := QuantumAngleCircuit.Word (W l r q)
abbrev outShape := (Bool × ZMod q) × BitVec (l.length+r.length)

def pack (z : outShape l r q) := WordArithmeticQuantum.embed
  (program l r q (W l r q)) (outputs l r (W l r q))
  (input l r (W l r q) (z.1.1,z.2),(BitVec.ofNat (W l r q) z.1.2.val).toFin,())

def raw := QRACMTotalPreparation.rawSector (key l q) (key r q)
  (QRACMPrepared.wordName (l.length+r.length)) (QRACMPrepared.wordName (l.length+r.length))

def joint (x : Source l r) : Source l r × (dst l r q × Unit) := (x,keyWord l r q x,())

private theorem loaded : load l r q (initial l r q)=embedState (joint l r q) (fun _=>amp l r) := by
  funext z
  rcases z with ⟨x,y,⟨⟩⟩
  rw [prepared]
  unfold embedState joint
  simp [Prod.mk.injEq,ite_and,eq_comm]

/-- Equality in the full native basis, with no amplitude left in any other
key, mask or arithmetic scratch state. -/
theorem native_rawSector :
    let p := program l r q (W l r q)
    let o := outputs l r (W l r q)
    WordArithmeticQuantum.NativeMatrix.withSpectator (WordArithmeticQuantum.code p o)
      (embedState (FiniteAbelianWordAction.pack p o (label l r q)) (initial l r q))
      =embedState (pack l r q) (raw l r q) := by
  intro p o
  rw [FiniteAbelianWordAction.matrix]
  have C : (fun x => initial l r q (FiniteAbelianWordAction.xorBasis
      (FiniteAbelianWordAction.outWord p o (label l r q)) x)) = load l r q (initial l r q) := by
    rw [load_correct]
    funext x
    simp only [p,o,FiniteAbelianWordAction.xorBasis,FiniteAbelianWordAction.outWord,computed]
  rw [C,loaded,compose]
  unfold raw QRACMTotalPreparation.rawSector
  rw [compose]
  congr 1
  funext x
  cases x <;> rfl

end
end PESS.QRACMSectorSource
