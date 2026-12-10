import Analysis.QRACMModularSearch
import Analysis.QRACMModularSearchRate
import Analysis.QRACMConcreteWidthWork
import Analysis.QRACMConcretePhaseWork

/-! Literal resource counters of one modular witness phase. The bound is
polynomial in the reduced prefix length, uniformly over both measured
addresses, all table seeds, residues and previous witnesses. -/
namespace PESS.QRACMModularPhaseWork
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReaderWords QRACMModularReader
open QRACMConcreteTable QRACMConcretePayload QRACMConcretePhaseWork QRACMModularSearchRate
open TableWordProgram TableWordPhaseResources FiniteAbelianPolynomial PESSProof.Dictionary
noncomputable section

def bucket (n : ℕ) := ConcreteDense.bucketCap n (2*n)
def bits (n : ℕ) := 80+5*QRACMModularSearchRate.W n+9*n+2*bucket n+5*(n+3)+4*n
def instructions (n : ℕ) := 66*n+91+26*(18+2*QRACMModularSearchRate.W n+n)
def gates (n : ℕ) := eventBound 1 (bits n) (instructions n)
def qubits (n : ℕ) := bitBound 1 (bits n) (instructions n)

theorem width_polynomial : Bounded bits := by
  let V := variable_bound
  have K : Bounded QRACMModularSearchRate.W := bound_of% 1000*(1+3*(V+1)*(2*V))
  have T : Bounded bucket := bound_of% 1+1000*(16*K)*(3*(V+1))*(2*V)
  exact bound_of% 80+5*K+9*V+2*T+5*(V+3)+4*V

theorem polynomials : Bounded instructions ∧ Bounded gates ∧ Bounded qubits := by
  let V := variable_bound
  have K : Bounded QRACMModularSearchRate.W := bound_of% 1000*(1+3*(V+1)*(2*V))
  have T : Bounded bucket := bound_of% 1+1000*(16*K)*(3*(V+1))*(2*V)
  have B : Bounded bits := bound_of% 80+5*K+9*V+2*T+5*(V+3)+4*V
  have S : Bounded instructions := bound_of% 66*V+91+26*(18+2*K+V)
  exact ⟨S,bound_of% 4000*(1+S+1)*(B+1)^2*(S+1)+393,bound_of% 200*(1+S+1)*(B+1)^2*(S+1)+54⟩

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q]
local notation "c₀" => C ws os d hd ok
local notation "z₀" => complete ws os d hd ok z
local notation "ell" => ws.length+os.length
local notation "w₀" => QRACMModularReaderSpace.W (os:=os) hd ok z

omit [NeZero q] in
theorem limits (red : ∀ a∈ws++os,a<q) (small : q<2^(ws.length+os.length)) :
    (c₀).w≤QRACMModularSearchRate.W (ell) ∧ (c₀).T≤bucket (ell) ∧
    w₀≤bits (ell) ∧ (searchBank c₀ z₀ .exact).entries.keys.length.log2≤17+2*QRACMModularSearchRate.W (ell)+ws.length := by
  have sm := QRACMSectorBudget.span red small
  have sumSize := (Nat.size_le_size (Nat.le_add_right ws.sum os.sum)).trans sm
  have h : ws.length≤ell := Nat.le_add_right ..
  have K : (c₀).w≤QRACMModularSearchRate.W (ell) := by
    apply (ConcretePrimes.cap_in_input_bits (h:=ws.length) (d:=d) ws.sum.size).trans
    unfold QRACMModularSearchRate.W ConcreteDense.width; gcongr
  have scale : (ConcreteDictionary.otherScale ws.length d).size≤ws.length+1 := by
    rw [←Nat.size_pow]; exact Nat.size_le_size (Nat.div_le_self ..)
  have T : (c₀).T≤bucket (ell) := by
    change 1+1000*(16*(c₀).w)*(3*(ConcreteDictionary.otherScale ws.length d).size)*ws.sum.size≤_
    unfold bucket ConcreteDense.bucketCap
    gcongr
    · exact K
    · exact scale.trans (Nat.succ_le_succ h)
  have sz (t : ℕ) : t.size≤t := Nat.size_le.mpr Nat.lt_two_pow_self
  have Wsize := (sz (c₀).w).trans K
  have Tsize := (sz (c₀).T).trans T
  have capSize : (c₀).cap.size = ws.length+3 := by
    change (4*2^ws.length).size=_
    rw [show 4*(2:ℕ)^ws.length=2^(ws.length+2) by rw [pow_add]; ring,Nat.size_pow]
  have ww := QRACMConcreteWidthWork.word_width c₀ z₀ .exact
  have bl := QRACMConcreteWidthWork.bankLog c₀ z₀ .exact
  exact ⟨K,T,ww.trans (by unfold bits; rw [capSize]; omega),bl.trans (by omega)⟩

omit [NeZero q] in
theorem steps (red : ∀ a∈ws++os,a<q) (small : q<2^(ws.length+os.length)) (r : ZMod q) (skip : Option (Mask ws os)) :
    let D := QRACMModularReader.code ws os d hd ok z q r skip
    D.code.steps ≤ instructions (ell) := by
  intro D
  have logCap := (limits ws os d hd ok z q red small).2.2.2
  have core := QRACMConcreteReaderWord.steps c₀ z₀ .exact (target (n:=1)) ptr
  simp only [D,QRACMModularReader.code,Program.steps_append]
  change 13+(decoder ws os d hd ok z).code.steps+6≤_
  unfold decoder instructions; omega

omit [NeZero q] in
theorem costs (red : ∀ a∈ws++os,a<q) (small : q<2^(ws.length+os.length)) (r : ZMod q) (skip : Option (Mask ws os)) :
    let D := QRACMModularReader.code ws os d hd ok z q r skip
    let selected := QRACMModularSearch.selected hd ok z q r skip
    taggedNativeEvents D.code selected≤gates (ell) ∧ taggedActiveBits D.code selected≤qubits (ell) ∧
    tableReads D.code selected≤4*instructions (ell) ∧
    TableWordQuantum.retainedRecords D.code (TableWordPhase.outputs selected)=2*QRACMConcretePhaseWork.records c₀ z₀ .exact := by
  intro D selected
  obtain ⟨_,_,width,logCap⟩ := limits ws os d hd ok z q red small
  have S := steps ws os d hd ok z q red small r skip
  have H := tagged_work D.code selected _ S
  have B : D.code.capturedRecords=QRACMConcretePhaseWork.records c₀ z₀ .exact := by
    simp only [D,QRACMModularReader.code,Program.capturedRecords_append]
    change 0+(decoder ws os d hd ok z).code.capturedRecords+0=_
    simpa only [decoder,QRACMConcretePhaseWork.records,bank,zero_add,add_zero] using QRACMConcreteReaderWord.records c₀ z₀ .exact (target (n:=1)) ptr
  refine ⟨H.1.trans ?_,H.2.1.trans ?_,H.2.2.1,H.2.2.2.trans (congrArg (2*·) B)⟩
  · unfold gates eventBound; gcongr
  · unfold qubits bitBound; gcongr

end
end PESS.QRACMModularPhaseWork
