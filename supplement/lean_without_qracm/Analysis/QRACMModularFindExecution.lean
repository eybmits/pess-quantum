import Analysis.QRACMModularSearchWork
import Analysis.QRACMMeasuredMasks
import Analysis.QRACMRawSearchMeasurement
import PESS.HybridClassicalExecution

/-! The measured native state is read exactly once. Padded and tagged
outcomes are rejected by the controller. Valid addresses execute the same
classical register program which returns the recovered mask. -/
namespace PESS.QRACMModularFindExecution
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReader QRACMModularSearchWork
open HybridExecution ClassicalCoordinates DenseBin DenseAlgorithmLaw DenseAlgorithmTape SearchExecution
open FiniteAbelianPolynomial PESSProof.Dictionary
noncomputable section
open Classical
set_option maxHeartbeats 600000

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q] (red : ∀ a∈ws++os,a<q)
variable (small : q<QRACMConcreteTable.Population ws os) (r : ZMod q) (skip : Option (Mask ws os))

local notation "A₀" => domain ws os d q
local notation "cap₀" => searchCap (domain ws os d q)
local notation "ell" => ws.length+os.length
local notation "D₀" => QRACMModularReader.code ws os d hd ok z q r skip
local notation "sel₀" => QRACMModularSearch.selected hd ok z q r skip
local notation "enc₀" => order (ws:=ws) (os:=os) (d:=d) q
local notation "f₀" => QRACMModularSearch.nativeFlag hd ok z q r skip
local notation "ph₀" => QRACMModularSearch.phase hd ok z q r skip
local notation "pf₀" => QRACMModularSearch.nativePhase hd ok z q red small.le r skip
local notation "rd₀" => QRACMModularReader.read ws os d hd ok z q r
local notation "u₀" => usage ws os d hd ok z q r skip

def readRaw (x : SearchBasis A₀) : Run (Option (Mask ws os)) :=
  let v : Run (Option (Mask ws os)) := match QRACMRawSearchMeasurement.address enc₀ x with
    | none => ⟨none,[]⟩
    | some a => QRACMMeasuredMasks.read ws os d hd ok z q r skip a
  ⟨v.value,[.read,.compare,.read,.compare]++v.trace⟩

def classicalTime (n : ℕ) := (2*(1+QRACMModularPhaseWork.instructions n)+5)*QRACMModularPhaseWork.instructions n+4*n+9
def scratch (n : ℕ) := 2*(1+QRACMModularPhaseWork.instructions n)+4*n+12

/-- Captured tables are live through the classical readout. -/
def live := 2*QRACMConcretePhaseWork.records (C ws os d hd ok) (complete ws os d hd ok z) .exact+scratch (ell)

private theorem filter_bind {A B : Type} (f : A → Option B) (a : A) (flag : A → Bool)
    (test : flag a=(f a).isSome) : ((some a).filter flag).bind f=f a := by
  rw [Option.filter_some,test]
  cases e : f a <;> simp [e]

include red small in
theorem readRaw_spec (x : SearchBasis A₀) :
    (readRaw ws os d hd ok z q r skip x).value=
      ((QRACMRawSearchMeasurement.address enc₀ x).filter f₀).bind (QRACMRecovery.allowed rd₀ skip) ∧
    (readRaw ws os d hd ok z q r skip x).cost≤classicalTime (ell) := by
  let D:=D₀
  unfold readRaw
  cases h : QRACMRawSearchMeasurement.address enc₀ x with
  | none => exact ⟨rfl, by change 4≤_; unfold classicalTime; omega⟩
  | some a =>
    have H := QRACMMeasuredMasks.read_spec ws os d hd ok z q r skip a
    have V := QRACMModularReadout.measured_eq ws os d hd ok z q red small.le r skip a
    have F := congrFun (QRACMModularSearch.flag_eq hd ok z q red small.le r skip) a
    have S := QRACMModularPhaseWork.steps ws os d hd ok z q red small r skip
    change D.code.steps≤QRACMModularPhaseWork.instructions (ell) at S
    have O : D.out≤1+QRACMModularPhaseWork.instructions (ell) := D.code.registers_eq ▸ Nat.add_le_add_left S 1
    constructor
    · change (QRACMMeasuredMasks.read ws os d hd ok z q r skip a).value=_
      rw [H.1,V]
      exact (filter_bind _ a f₀ F).symm
    · have R := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 O) 5) S
      have T := H.2
      change (QRACMMeasuredMasks.read ws os d hd ok z q r skip a).cost+4≤_
      change _≤(2*D.out+5)*D.code.steps+4*(ell)+5 at T
      unfold classicalTime; omega

def raw :=
  letI : NeZero cap₀ := ⟨searchCap_pos.ne'⟩
  Execution.mixed (QRACMNativeRanks.law cap₀) (fun j=>Execution.atom
    (QRACMRawSearchMeasurement.born ph₀ enc₀ f₀ pf₀ j.val) [] (u₀ j))

def run := (raw ws os d hd ok z q red small r skip).processed (readRaw ws os d hd ok z q r skip) (live ws os d hd ok z)

theorem output : (run ws os d hd ok z q red small r skip).output=QRACMRecovery.find rd₀ skip := by
  let _ : NeZero cap₀ := ⟨searchCap_pos.ne'⟩
  rw [run,Execution.processed_output,raw,Execution.mixed_output,QRACMRecovery.find]
  rw [←QRACMModularSearch.search_eq hd ok z q red small.le r skip cap₀]
  apply law_eq_of_expect; intro g
  simp only [DenseAlgorithmLaw.map_expect,bind_expect,Execution.atom_output,QRACMModularSearch.search]
  apply congrArg (QRACMNativeRanks.law cap₀).expect
  funext j
  rw [←QRACMRawSearchMeasurement.checked ph₀ enc₀ f₀ pf₀ j.val,DenseAlgorithmLaw.map_expect]
  congr 1; funext x; rw [(readRaw_spec ws os d hd ok z q red small r skip x).1]

def workFactor (n : ℕ) := QRACMModularSearchWork.timeFactor n+classicalTime n
def cellFactor (n : ℕ) := QRACMModularRecordRate.factor n+scratch n

theorem polynomials : Bounded workFactor ∧ Bounded cellFactor := by
  let V:=variable_bound
  let I:=QRACMModularPhaseWork.polynomials.1
  let T:=QRACMModularSearchWork.polynomials.1
  let C:=QRACMModularRecordRate.polynomial
  let G : Bounded classicalTime := bound_of% (2*(1+I)+5)*I+4*V+9
  let S : Bounded scratch := bound_of% 2*(1+I)+4*V+12
  exact ⟨bound_of% T+G,bound_of% C+S⟩

theorem balanced (radius : d=ws.length/10) (shortest : 2^(ws.length+os.length)≤2*q)
    (left : ws.length≤os.length+1) (right : os.length≤ws.length+1)
    (h : (run ws os d hd ok z q red small r skip).History) :
    let u := (run ws os d hd ok z q red small r skip).usage h
    (u.work:ℝ)≤(workFactor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) ∧ u.activeBits≤storage (ell) ∧
    (u.retainedRecords:ℝ)≤(cellFactor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  intro u
  let j := h.1
  let x := h.2
  let b := u₀ j
  let res := QRACMModularSearchWork.balanced ws os d hd ok z q red small r skip radius shortest left right ⟨j,none⟩
  let R := (q:ℝ)^((11:ℝ)/40)
  have one : 1≤R := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have T : (b.work:ℝ)≤(timeFactor (ell):ℝ)*R := res.1
  have B : b.activeBits≤storage (ell) := res.2.1
  have M : (b.retainedRecords:ℝ)≤(QRACMModularRecordRate.factor (ell):ℝ)*R := res.2.2
  have read := (readRaw_spec ws os d hd ok z q red small r skip x).2
  have cls : ((readRaw ws os d hd ok z q r skip x).cost:ℝ)≤(classicalTime (ell):ℝ)*R :=
    (Nat.cast_le.mpr read).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (classicalTime (ell))))
  have cells : (scratch (ell):ℝ)≤(scratch (ell):ℝ)*R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (scratch (ell)))
  have arr := (QRACMModularPhaseWork.costs ws os d hd ok z q red small r skip).2.2.2
  change b.retainedRecords=_ at arr
  have U : u=b.thenUse {classicalOps:=(readRaw ws os d hd ok z q r skip x).cost,retainedRecords:=live ws os d hd ok z} := rfl
  rw [U,Usage.work_thenUse]
  constructor
  · change ((b.work+(readRaw ws os d hd ok z q r skip x).cost:ℕ):ℝ)≤(workFactor (ell):ℝ)*R
    simpa only [workFactor,Nat.cast_add,add_mul] using add_le_add T cls
  refine ⟨by simpa only [Usage.thenUse,Nat.max_zero] using B,?_⟩
  change ((max b.retainedRecords (live ws os d hd ok z):ℕ):ℝ)≤(cellFactor (ell):ℝ)*R
  unfold live
  rw [←arr,max_eq_right (Nat.le_add_right ..)]
  simpa only [cellFactor,Nat.cast_add,add_mul] using add_le_add M cells

end
end PESS.QRACMModularFindExecution
