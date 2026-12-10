import Analysis.QRACMModularWitnesses
import Analysis.QRACMModularPhaseWork
import Analysis.QRACMModularRecordRate
import Analysis.QRACMConcreteSearchWork

/-! A capped native search on the actual measured recovery domain. Its
iteration ticket controls both the Born law and the resource counters. -/
namespace PESS.QRACMModularSearchWork
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReader
open HybridExecution DenseBin DenseAlgorithmLaw SearchExecution QuantumSourceCircuit FiniteAbelianPolynomial
open QRACMModularPhaseWork PESSProof.Dictionary
noncomputable section
open Classical
set_option maxHeartbeats 600000

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q] (red : ∀ a∈ws++os,a<q)
variable (small : q<QRACMConcreteTable.Population ws os) (r : ZMod q) (skip : Option (Mask ws os))

local notation "A₀" => domain ws os d q
local notation "w₀" => QRACMModularReaderSpace.W (os:=os) hd ok z
local notation "cap₀" => searchCap (domain ws os d q)
local notation "ell" => ws.length+os.length
local notation "D₀" => QRACMModularReader.code ws os d hd ok z q r skip
local notation "sel₀" => QRACMModularSearch.selected hd ok z q r skip

private theorem ticketFit (X : Type) [Fintype X] [Nonempty X] {w : ℕ} (h : searchDimension X≤2^w) :
    indexBits (searchCap X)≤w+5 := by
  let k := Fintype.card X
  have P : 0<k := Fintype.card_pos
  have F : k≤2^w := searchDimension_bounds.1.trans h
  have g : searchCap X≤16*(Nat.sqrt k+1) := (QuantumExcessExecution.naturalIterationCap_rounding k).1
  apply NumericSamplerResources.indexBits_le _ _ searchCap_pos
  rw [pow_add]
  have s := Nat.sqrt_le_self k
  change _ ≤ 2^w*32
  omega

def ticketWidth (n : ℕ) := QRACMModularPhaseWork.bits n+5
def startup (n : ℕ) := QRACMConcreteSearchWork.searchOverhead (QRACMModularPhaseWork.bits n) (ticketWidth n)
def round (n : ℕ) := QRACMConcreteSearchWork.perRound 1 (QRACMModularPhaseWork.bits n) (instructions n)+4*instructions n
def storage (n : ℕ) := FiniteAbelianUniformExecution.bitBound (ticketWidth n)+qubits n+16*(QRACMModularPhaseWork.bits n+3)+4

def timeFactor (n : ℕ) := startup n+QRACMModularSearchRate.factor n*round n

theorem polynomials : Bounded timeFactor ∧ Bounded storage := by
  let B := QRACMModularPhaseWork.width_polynomial
  let L : Bounded ticketWidth := bound_of% B+5
  let H : Bounded (fun n=>FiniteAbelianUniformExecution.gateBound (ticketWidth n)) :=
    bound_of% 3*(L+2*(12*((L+1)+1+86*((L+1)+1)^2)+2)+8)+120*(L+1)+30
  let A : Bounded startup := bound_of% H+L+1+2*(B+2)
  let G := QRACMModularPhaseWork.polynomials.2.1
  let Q := QRACMModularPhaseWork.polynomials.2.2
  let I := QRACMModularPhaseWork.polynomials.1
  let R : Bounded round := bound_of% G+(150*(B+3)+30)+4*I
  let F := QRACMModularSearchRate.polynomial
  let E : Bounded (fun n=>FiniteAbelianUniformExecution.bitBound (ticketWidth n)) :=
    bound_of% (L+1)+3*((L+1)+1+86*((L+1)+1)^2)+2+(L+1)+16*(L+1)+4
  exact ⟨bound_of% A+F*R,bound_of% E+Q+16*(B+3)+4⟩

def usage (j : Fin cap₀) : Usage where
  nativeEvents := QRACMConcreteSearchWork.events A₀ (D₀).code sel₀ cap₀ j.val
  tableReads := j.val*TableWordPhaseResources.tableReads (D₀).code sel₀
  activeBits := QRACMConcreteSearchWork.bits A₀ (D₀).code sel₀ cap₀
  retainedRecords := TableWordQuantum.retainedRecords (D₀).code (TableWordPhase.outputs sel₀)

def run : Execution (Option A₀) :=
  letI : NeZero cap₀ := ⟨searchCap_pos.ne'⟩
  Execution.mixed (QRACMNativeRanks.law cap₀) (fun j => Execution.atom
    (TableWordSearch.searchLaw (QRACMModularSearch.phase hd ok z q r skip)
      (order (ws:=ws) (os:=os) (d:=d) q) (QRACMModularSearch.nativeFlag hd ok z q r skip)
      (QRACMModularSearch.nativePhase hd ok z q red small.le r skip) j.val) [] (usage ws os d hd ok z q r skip j))

theorem output :
    let _ : NeZero cap₀ := ⟨searchCap_pos.ne'⟩
    (run ws os d hd ok z q red small r skip).output=QRACMModularSearch.search hd ok z q red small.le r skip cap₀ := by
  dsimp only [run,QRACMModularSearch.search]
  rw [Execution.mixed_output]
  congr 1; funext j; exact Execution.atom_output ..

include red small in
theorem resources (j : Fin cap₀) :
    let u := usage ws os d hd ok z q r skip j
    u.work≤startup (ell)+cap₀*round (ell) ∧ u.activeBits≤storage (ell) ∧
    u.retainedRecords=2*QRACMConcretePhaseWork.records (C ws os d hd ok) (complete ws os d hd ok z) .exact := by
  intro u
  have fits := (range hd ok z q red).1
  have len := steps ws os d hd ok z q red small r skip
  have wfit := (limits ws os d hd ok z q red small).2.2.1
  have tw := (ticketFit A₀ fits).trans (Nat.add_le_add_right wfit 5)
  have cost := QRACMConcreteSearchWork.search_cost A₀ (D₀).code sel₀ cap₀ j.val (instructions (ell))
    (ticketWidth (ell)) len fits tw j.isLt.le
  have start : QRACMConcreteSearchWork.searchOverhead w₀ (ticketWidth (ell))≤startup (ell) := by
    unfold startup QRACMConcreteSearchWork.searchOverhead; gcongr
  have R : QRACMConcreteSearchWork.perRound 1 w₀ (instructions (ell))≤
      QRACMConcreteSearchWork.perRound 1 (QRACMModularPhaseWork.bits (ell)) (instructions (ell)) := by
    unfold QRACMConcreteSearchWork.perRound QRACMConcretePhaseWork.eventBound; gcongr
  have gate := cost.1.trans (Nat.add_le_add start (Nat.mul_le_mul_left _ R))
  refine ⟨?_,cost.2.1.trans ?_,(costs ws os d hd ok z q red small r skip).2.2.2⟩
  · have H := Nat.add_le_add gate cost.2.2
    simpa only [u,usage,Usage.work,zero_add,round,Nat.mul_add,Nat.add_assoc] using H
  · unfold QRACMConcreteSearchWork.searchBits storage qubits
    apply max_le (by omega)
    apply max_le
    · apply (show QRACMConcretePhaseWork.bitBound 1 w₀ (instructions (ell))≤
          QRACMConcretePhaseWork.bitBound 1 (QRACMModularPhaseWork.bits (ell)) (instructions (ell)) by
          unfold QRACMConcretePhaseWork.bitBound; gcongr).trans
      omega
    · omega
/-- Per reached round ticket and measured outcome, on the very execution
whose output marginal is proved above. -/
theorem balanced (radius : d=ws.length/10) (shortest : 2^(ws.length+os.length)≤2*q)
    (left : ws.length≤os.length+1) (right : os.length≤ws.length+1)
    (h : (run ws os d hd ok z q red small r skip).History) :
    let u := (run ws os d hd ok z q red small r skip).usage h
    (u.work:ℝ)≤(timeFactor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) ∧ u.activeBits≤storage (ell) ∧
    (u.retainedRecords:ℝ)≤(QRACMModularRecordRate.factor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  intro u
  obtain ⟨T,B,M⟩ := resources ws os d hd ok z q red small r skip h.1
  change u.work≤_ at T
  have capRate := QRACMModularSearchRate.iterations ws os q red small shortest left right
  have capB : (cap₀:ℝ)≤(QRACMModularSearchRate.factor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
    subst d; exact capRate
  let X := (q:ℝ)^((11:ℝ)/40)
  have x : 1≤X := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have A := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (startup (ell)) : (0:ℝ)≤_)
  have R := mul_le_mul_of_nonneg_right capB (Nat.cast_nonneg (round (ell)) : (0:ℝ)≤_)
  have w := (limits ws os d hd ok z q red small).1
  have mem := QRACMModularRecordRate.retained (C ws os d hd ok) (complete ws os d hd ok z) q radius w shortest left
  refine ⟨?_,B,?_⟩
  · apply (Nat.cast_le.mpr T).trans
    unfold timeFactor; push_cast
    change _≤(_+_)*X
    change _≤_*X*_ at R
    nlinarith only [A,R]
  · change u.retainedRecords=_ at M
    rw [M]; exact mem

end
end PESS.QRACMModularSearchWork
