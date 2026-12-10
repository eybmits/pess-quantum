import Analysis.QRACMModularReadout
import Analysis.QRACMMeasuredRegisters

/-! Classical readout of the measured address. The concrete program runs on
stored registers, then writes the two halves directly from successive low bits. -/
namespace PESS.QRACMMeasuredMasks
open QRACMModularReaderLayout QRACMModularReader QRACMMeasuredRegisters
open ClassicalCoordinates PESSProof.Dictionary TableWordProgram
noncomputable section
set_option maxHeartbeats 600000

def extract : ℕ → ℕ → Run (List Bool × ℕ)
  | 0,v => ⟨([],v),[]⟩
  | h+1,v =>
    let t:=extract h (v/2)
    ⟨(decide (v%2=1)::t.value.1,t.value.2),.remainder::.compare::.divide::.write::t.trace⟩

theorem extract_spec (h v : ℕ) :
    (extract h v).value.1=PaddedDense.digits h v ∧ (extract h v).cost=4*h := by
  induction h generalizing v with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    obtain ⟨E,C⟩ := ih (v/2)
    constructor
    · simp [extract,PaddedDense.digits,E]
    · change (extract h (v/2)).cost+4=_
      rw [C,Nat.mul_succ]

theorem join (h t v : ℕ) :
    (extract h v).value.1++PaddedDense.digits t (extract h v).value.2=PaddedDense.digits (h+t) v := by
  induction h generalizing v with
  | zero => simp [extract]
  | succ h ih => simp only [extract,List.cons_append,Nat.succ_add,PaddedDense.digits,ih]

variable (ws os : List ℕ)
def decode (v : ℕ) : Run (QRACMRecovery.Input ws os) :=
  let n:=v % QRACMConcreteTable.Population ws os
  let l:=extract ws.length n
  let r:=extract os.length l.value.2
  let len (k x : ℕ) : (extract k x).value.1.length=k := by rw [(extract_spec ..).1,PaddedDense.digits_length]
  ⟨(⟨l.value.1,len ..⟩,⟨r.value.1,len ..⟩),.remainder::(l.trace++r.trace)⟩

theorem decode_spec (v : ℕ) : (decode ws os v).value=QRACMModularReadout.digits ws os v ∧
    (decode ws os v).cost=4*(ws.length+os.length)+1 := by
  let n:=v%QRACMConcreteTable.Population ws os
  let l:=extract ws.length n
  let r:=extract os.length l.value.2
  have E : l.value.1++r.value.1=PaddedDense.digits (ws.length+os.length) n := by
    rw [show r.value.1=PaddedDense.digits os.length l.value.2 from (extract_spec ..).1]; exact join ..
  have L : l.value.1.length=ws.length := by dsimp only [l]; rw [(extract_spec ..).1,PaddedDense.digits_length]
  constructor
  · apply Prod.ext <;> apply Subtype.ext
    · change l.value.1=(PaddedDense.digits _ n).take ws.length
      rw [←E,List.take_left' L]
    · change r.value.1=(PaddedDense.digits _ n).drop ws.length
      rw [←E,List.drop_left' L]
  · change (l.trace++r.trace).length+1=_
    rw [List.length_append]
    change l.cost+r.cost+1=_
    rw [(extract_spec ws.length n).2,(extract_spec os.length l.value.2).2,Nat.mul_add]

variable (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none) (z : seed ws d) (q : ℕ)
variable (r : ZMod q) (skip : Option (Mask ws os))

local notation "w₀" => QRACMModularReaderSpace.W (os:=os) hd ok z
local notation "P₀" => decoder ws os d hd ok z
local notation "D₀" => QRACMModularReader.code ws os d hd ok z q r skip
local notation "G₀" => lastCode ws os d hd ok z skip

def post (accept : Bool) (x : ℕ) : Run (Option (QRACMRecovery.Input ws os)) :=
  if accept then
    let d:=decode ws os x
    ⟨some d.value,.read::d.trace⟩
  else ⟨none,[]⟩

theorem post_spec (accept : Bool) (x : ℕ) :
    (post ws os accept x).value=(if accept then some (QRACMModularReadout.digits ws os x) else none) ∧
    (post ws os accept x).cost≤4*(ws.length+os.length)+2 := by
  cases accept with
  | false => exact ⟨rfl,Nat.zero_le _⟩
  | true =>
    have H := decode_spec ws os x
    exact ⟨congrArg some H.1,by change (decode ws os x).cost+1≤_; rw [H.2]⟩

def read (a : domain ws os d q) : Run (Option (QRACMRecovery.Input ws os)) :=
  let v : Vector (BitVec w₀) 1 := Vector.replicate 1 (BitVec.ofNat w₀ (rank ws os d q a).val)
  let result := evaluate (D₀).code v
  let vals := view result.value
  let answer := post ws os ((vals (D₀).result).getLsbD 0) ((vals (Fin.castLE (G₀).le (P₀).rank)).toNat)
  ⟨answer.value,.write::(result.trace++(.read::.compare::answer.trace))⟩

theorem read_spec (a : domain ws os d q) : (read ws os d hd ok z q r skip a).value=
    QRACMModularReadout.measured ws os d hd ok z q r skip a ∧
    (read ws os d hd ok z q r skip a).cost≤(2*(D₀).out+5)*(D₀).code.steps+4*(ws.length+os.length)+5 := by
  let D:=D₀
  let v : Vector (BitVec w₀) 1 := Vector.replicate 1 (BitVec.ofNat w₀ (rank ws os d q a).val)
  let result := evaluate D.code v
  have V : view v = (fun _=>BitVec.ofNat w₀ (rank ws os d q a).val) := by funext i; simp [v,view]
  have E : view result.value=D.code.eval (fun _=>BitVec.ofNat w₀ (rank ws os d q a).val) := (value D.code v).trans (congrArg _ V)
  have L : result.cost≤(2*D.out+5)*D.code.steps := cost D.code v
  let answer := post ws os ((view result.value D.result).getLsbD 0)
    ((view result.value (Fin.castLE (G₀).le (P₀).rank)).toNat)
  have H := post_spec ws os ((view result.value D.result).getLsbD 0)
    ((view result.value (Fin.castLE (G₀).le (P₀).rank)).toNat)
  constructor
  · change answer.value=_
    exact H.1.trans (by rw [E]; rfl)
  · have K : answer.cost≤4*(ws.length+os.length)+2 := H.2
    change (result.trace++(.read::.compare::answer.trace)).length+1≤_
    rw [List.length_append]; simp only [List.length_cons]
    unfold Run.cost at K L
    change result.trace.length+(answer.trace.length+1+1)+1≤(2*D.out+5)*D.code.steps+4*(ws.length+os.length)+5
    omega
end
end PESS.QRACMMeasuredMasks
