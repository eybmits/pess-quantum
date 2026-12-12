import Analysis.QRACMPhysicalSector

/-! The clean input of the joint register is prepared by the native rank
unitary and the reversible key operation on the entire padded basis. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumHadamard
open QuantumAngleEncoding QuantumAngleCircuit QuantumAngleWorkspace QuantumSourceCircuit QuantumPaddedExecution
open WindowCappedPivot WindowCappedTables DenseAlgorithmTape SearchExecution
open PaperWindowTickets PaperWindowSearchCircuit NumericSamplerResources
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

private local instance stateBV (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable (l r : List ℕ) (q : ℕ) [NeZero q]
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "m₀" => coherentTimeBits n₀ (3*(n₀+2))
local notation "A₀" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "J₀" => JointPreparedLayout (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25)
local notation "N₀" => QRACMSectorRank.count l r
local notation "R₀" => FiniteAbelianUniform.Register N₀
variable (bal : l.length ≤ r.length) (small : q < 2^(l.length+r.length))
local notation "S₀" => QRACMSectorExecution.Source l r
local notation "keyed₀" => QRACMSectorSource.logicalOut l r q
local notation "src₀" => jointNativeCleanSource (q:=q) l r d₁ d₂ (n₀+1) m₀ n₀ (n₀+25) (n₀+2)
local notation "pos₀" => QRACMSectorSource.address l r

private local instance capNZ (A : Type) [Fintype A] [Nonempty A] : NeZero (searchCap A) :=
  ⟨Nat.ne_of_gt searchCap_pos⟩

def blank : Spare l r q := (0,0,0,0,(0,false),fun _ => (0,0,0))
def origin : Input l r q := (FiniteAbelianUniform.init N₀,blank l r q)
def rankUnit : Unitary (Input l r q) := liftLeft (FiniteAbelianUniform.initialization N₀)

theorem written_key (x : S₀) :
    writtenKey l r q (QRACMSectorKey.logical l r x).1 (QRACMSectorKey.logical l r x).2.toFin =
    residueName n₀ (QRACMSectorExecution.selected l r q x) := by
  let w := QRACMSectorExecution.W l r q
  have E := QRACMSectorExecution.computed l r q x
  have h : (QRACMSectorExecution.selected l r q x).val < 2^w :=
    (ZMod.val_lt _).trans ((Nat.lt_size_self q).trans_le (Nat.pow_le_pow_right (by decide)
      (by unfold w QRACMSectorExecution.W QRACMSectorKey.width; omega)))
  change BitVec.ofNat n₀ (WordArithmeticQuantum.outputWord (QRACMSectorKey.program l r q w)
    (QRACMSectorKey.outputs l r w) (QRACMSectorExecution.label l r q x)).val = _
  rw [E]
  change BitVec.ofNat n₀ ((BitVec.ofNat w (QRACMSectorExecution.selected l r q x).val).toNat) = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  rfl

include bal
theorem split_source (x : S₀) :
    let a := splitRank l r bal (pos₀ x).1
    (a.1,BitVec.ofFin (joinMask l r (0,a.2))) = QRACMSectorKey.logical l r x := by
  intro a
  obtain ⟨hl,hr⟩ := split_rank_wire l r bal (pos₀ x).1
  obtain ⟨sl,sr⟩ := QRACMSectorRank.wires l r bal x
  refine Prod.ext (hl.trans (sl.trans ?_)) ?_
  · cases x <;> rfl
  · have H : (joinMask l r (0,a.2)).val = x.elim QRACMSectorRank.name QRACMSectorRank.name :=
      (join_mask_zero l r _).trans (hr.trans sr)
    have E : BitVec.ofFin (joinMask l r (0,a.2)) =
        BitVec.ofNat n₀ (x.elim QRACMSectorRank.name QRACMSectorRank.name) := by
      rw [←H]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (joinMask l r (0,a.2)).isLt]
      rfl
    exact E.trans (by cases x <;> rfl)

theorem sector_address (x : S₀) :
    sectorWires l r q bal (pos₀ x,blank l r q) =
      ((( (keyed₀ x).1.1, ((residueName n₀ (keyed₀ x).1.2,0),FiniteAbelianUniform.init q)),(0,false)),
        (fun _ => (0,0,0),(keyed₀ x).2.toFin)) := by
  have H := split_source l r bal x
  have F := congrArg Prod.fst H
  have G := congrArg (fun y => y.2.toFin) H
  dsimp only at F G
  change toJoint l r q bal (pos₀ x,blank l r q) = _
  unfold toJoint
  dsimp only [blank]
  rw [F,G,written_key]
  have hz (u : BitVec n₀) : (0 : BitVec n₀) ^^^ u = u := by simp
  rw [hz]
  cases x <;> rfl

end
end PESS.QRACMPhysicalBudget
