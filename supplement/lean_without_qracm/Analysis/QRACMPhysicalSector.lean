import Analysis.QRACMPhysicalHistory

/-! Reversible routing from the padded sector rank and its scratch to the
joint layout. This permutation is defined on every basis vector. The
high bits of the mask are spectators and the residue is an XOR target. -/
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

def splitRank : Fin (sourceDimension N₀) ≃ Bool × Fin (2^r.length) :=
  (finCongr (by rw [←indexBits_dimension,QRACMSectorRank.width l r bal,pow_succ,
    Nat.mul_comm] : sourceDimension N₀ = 2*2^r.length)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr
      (show Fin 2 ≃ Bool from ⟨fun i => decide (i=0), fun b => if b then 0 else 1,
        by intro i; fin_cases i <;> decide,by intro b; cases b <;> rfl⟩) (Equiv.refl _)))

def joinMask : Fin (2^l.length) × Fin (2^r.length) ≃ Fin (2^n₀) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 l.length r.length).symm)

theorem split_rank_wire (x : Fin (sourceDimension N₀)) :
    (splitRank l r bal x).1 = decide (x.val < 2^r.length) ∧
    (splitRank l r bal x).2.val = x.val % 2^r.length := by
  let a := splitRank l r bal x
  have E : x.val = a.2.val + 2^r.length * (if a.1 then 0 else 1) := by
    have H := congrArg Fin.val ((splitRank l r bal).symm_apply_apply x)
    change ((splitRank l r bal).symm a).val = _ at H
    symm
    rw [← H]
    simp [splitRank,finProdFinEquiv_apply_val,apply_ite Fin.val]
  change a.1 = _ ∧ a.2.val = _
  rw [E,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.2.isLt]
  cases h : a.1 <;> simp [a.2.isLt]

theorem join_mask_zero (x : Fin (2^r.length)) :
    (joinMask l r (0,x)).val = x.val := by simp [joinMask,finProdFinEquiv_apply_val]

def writtenKey (s : Bool) (x : Fin (2^n₀)) : BitVec n₀ :=
  let w := QRACMSectorExecution.W l r q
  let p := QRACMSectorKey.program l r q w
  let input := QRACMSectorKey.input l r w (s,BitVec.ofFin x)
  BitVec.ofNat n₀ (WordArithmeticQuantum.outputWord p (QRACMSectorKey.outputs l r w) input).val

abbrev Spare := Fin (2^l.length) × BitVec n₀ × ZMod (2^m₀) × Fin (sourceDimension q) ×
  (Word (width (n₀+25)) × Bool) × (Fin (copies n₀) → TicketSpace A₀)

abbrev Input := R₀ × Spare l r q

def toJoint (a : Input l r q) : J₀ :=
  let b := splitRank l r bal a.1.1
  let x := joinMask l r (a.2.1,b.2)
  let y := a.2.2.1 ^^^ writtenKey l r q b.1 x
  (((b.1,((y,a.2.2.2.1),(a.2.2.2.2.1,!a.1.2))),a.2.2.2.2.2.1),(a.2.2.2.2.2.2,x))

def fromJoint (z : J₀) : Input l r q :=
  let x := (joinMask l r).symm z.2.2
  let y := z.1.1.2.1.1 ^^^ writtenKey l r q z.1.1.1 z.2.2
  (((splitRank l r bal).symm (z.1.1.1,x.2),!z.1.1.2.2.2),x.1,y,z.1.1.2.1.2,z.1.1.2.2.1,z.1.2,z.2.1)

def sectorWires : Input l r q ≃ J₀ where
  toFun := toJoint l r q bal
  invFun := fromJoint l r q bal
  left_inv := by
    intro x
    simp [fromJoint,toJoint,BitVec.xor_assoc]
  right_inv := by
    intro x
    simp [fromJoint,toJoint,BitVec.xor_assoc]

end
end PESS.QRACMPhysicalBudget
