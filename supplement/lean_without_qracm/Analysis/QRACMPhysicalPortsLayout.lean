import Analysis.QRACMPhysicalFields
import Analysis.QRACMPhysicalProgram
import Analysis.QRACMPhysicalStart

/-! A binary layout for native reflections. The measured flag has a
dedicated wire and all other fields are concatenated without gaps
except for the fixed padding of their chosen widths. -/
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

variable (red : ∀ a ∈ l++r, a < q)

private local instance capNZ (A : Type) [Fintype A] [Nonempty A] : NeZero (searchCap A) :=
  ⟨Nat.ne_of_gt searchCap_pos⟩

def clearFlag (x : Input l r q) : Input l r q :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,(x.2.2.2.2.2.1.1,false),x.2.2.2.2.2.2)

def packInput : FieldCode (origin l r q) (frame n₀) := by
  have K : sourceDimension N₀ ≤ 2^(r.length+1) := by
    rw [←indexBits_dimension,QRACMSectorRank.width l r bal]
  have Q : sourceDimension q ≤ 2^n₀ := by
    rw [←indexBits_dimension]
    exact Nat.pow_le_pow_right (by decide) (indexBits_le q _ (NeZero.pos q) small.le)
  have T := ticket_bounds l r q red small
  have cap : searchCap A₀ ≤ 2^ticket n₀ :=
    (nativeTicketWidth_dimensions A₀).2.trans (Nat.pow_le_pow_right (by decide) T.2.1)
  have dim : searchDimension A₀ ≤ 2^ticket n₀ := by
    unfold searchDimension
    rw [←indexBits_dimension]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ 2).trans T.1)
  let a := (FieldCode.number _ _ K).product FieldCode.bit
  let t := (FieldCode.number _ _ cap).product ((FieldCode.number _ _ dim).product (FieldCode.number 4 2 le_rfl))
  let b := (FieldCode.number (2^width (n₀+25)) _ le_rfl).product FieldCode.bit
  let tail := (FieldCode.number _ _ Q).product (b.product (t.vector (copies n₀)))
  let s := (FieldCode.number (2^l.length) _ le_rfl).product
    ((FieldCode.bv n₀).product ((FieldCode.time m₀).product tail))
  exact (a.product s).change (by unfold frame; omega)

def setFlag (x : Input l r q) (b : Bool) : Input l r q :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,(x.2.2.2.2.2.1.1,b),x.2.2.2.2.2.2)

def layoutWith {X : Type} {x : X} {w : ℕ} (c : FieldCode x w)
    (clear : X → X) (flag : X → Bool) (put : X → Bool → X)
    (h : ∀ a, put (clear a) (flag a) = a) (h0 : clear x = x) (hb : flag x = false) :
    ProgramLayout X w where
  port a := (c.write (clear a),flag a)
  first := x
  atZero := Prod.ext (by rw [h0,c.clear]) hb
  inj := by
    intro a b he
    have H : clear a = clear b := c.inj (congrArg Prod.fst he)
    have G : flag a = flag b := congrArg Prod.snd he
    exact (h a).symm.trans ((congrArg₂ put H G).trans (h b))

def jointProgram : ProgramLayout (Input l r q) (frame n₀) :=
  layoutWith (packInput l r q bal small red) (clearFlag l r q)
    (fun x => x.2.2.2.2.2.1.2) (setFlag l r q) (fun _ => rfl) rfl rfl

set_option maxHeartbeats 4400000 in
theorem program_flag (x : Input l r q) :
    (jointProgram l r q bal small red).sign x = (sectorWires l r q bal x).1.2.2 := by
  simp only [ProgramLayout.sign,jointProgram,layoutWith,sectorWires,Equiv.coe_fn_mk,toJoint]

end
end PESS.QRACMPhysicalBudget
