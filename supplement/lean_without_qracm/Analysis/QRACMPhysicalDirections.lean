import Analysis.QRACMPhysicalInput
import Analysis.QRACMPhysicalRun

/-! The two directions of preparation. All columns of the padded rank
register run the uniform circuit. The permutation includes key XOR. -/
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


private local instance capNZ (A : Type) [Fintype A] [Nonempty A] : NeZero (searchCap A) :=
  ⟨Nat.ne_of_gt searchCap_pos⟩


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

local notation "I₀" => Input l r q
local notation "e₀" => sectorWires l r q bal
variable (red : ∀ a ∈ l++r, a < q)

def nativeRank (inv : Bool) (v : State I₀) : State I₀ :=
  fun z => FiniteAbelianUniformExecution.run N₀ inv (fun a => v (a,z.2)) z.1

omit [NeZero q] in
theorem rank_forward (v : State I₀) : nativeRank l r q false v = rankUnit l r q v := by
  funext z
  rw [nativeRank,FiniteAbelianUniformExecution.run_apply]
  rfl

omit [NeZero q] in
theorem rank_backward (v : State I₀) : nativeRank l r q true v = (rankUnit l r q).inverse v := by
  funext z
  rw [nativeRank,FiniteAbelianUniformExecution.run_inverse]
  rfl

variable [NeZero (l.length+r.length)]
variable (t : RoundedSeeds l r (l.length/10) (r.length/10)) (B : ℕ)
local notation "prev₀" => jointTrialInitialize (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25)
local notation "recover₀" => jointRecovery l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25) t (Nat.div_le_self ..) (Nat.div_le_self ..) small.le
local notation "load₀" => liftLeft (Y:=RecoveryTail (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀) (paddedSpectralLoad m₀ n₀ (factorPrecision n₀) (scaling n₀) B (n₀+25) l r)
local notation "U₀" => jointPreparedInitialized l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25) t (Nat.div_le_self ..) (Nat.div_le_self ..) small.le (factorPrecision n₀) (scaling n₀) B

def prepareJoint (v : State I₀) : State I₀ :=
  let u := nativeRank l r q false v ∘ (e₀).symm
  (load₀) ((prev₀).inverse ((recover₀) ((prev₀) u))) ∘ e₀

def undoJoint (v : State I₀) : State I₀ :=
  let u := (load₀).inverse (v ∘ (e₀).symm)
  nativeRank l r q true ((prev₀).inverse ((recover₀).inverse ((prev₀) u)) ∘ e₀)

private theorem fwd {X : Type} [Fintype X] (A D C : Unitary X) (v : State X) :
    (A.comp ((D.comp A.inverse).comp C)) v = C (A.inverse (D (A v))) := rfl
private theorem bwd {X : Type} [Fintype X] (A D C : Unitary X) (v : State X) :
    (A.comp ((D.comp A.inverse).comp C)).inverse v = A.inverse (D.inverse (A (C.inverse v))) := rfl

theorem joint_blocks :
    (U₀) = (prev₀).comp (((recover₀).comp (prev₀).inverse).comp (load₀)) := rfl

theorem prepareJoint_eq (v : State I₀) :
    prepareJoint l r q bal small t B v = (U₀) (rankUnit l r q v ∘ (e₀).symm) ∘ e₀ := by
  unfold prepareJoint
  rw [joint_blocks l r q small t B, fwd, rank_forward]

theorem undoJoint_eq (v : State I₀) :
    undoJoint l r q bal small t B v =
      (rankUnit l r q).inverse ((U₀).inverse (v ∘ (e₀).symm) ∘ e₀) := by
  unfold undoJoint
  rw [joint_blocks l r q small t B,bwd,rank_backward]

end
end PESS.QRACMPhysicalBudget
