import Analysis.QRACMModularPairExecution
import Analysis.QRACMRankExecution
import Analysis.QRACMModularValidation
import Analysis.QRACMModularEarly
import Analysis.QRACMModularPhysicalSetup

/-! The measured residue selects an actual recovery execution. Both searches
share the prepared array. The rank tape and early-exit decisions stay in
the history used for the time, retained records and active qubits. -/
namespace PESS.QRACMModularRunRecovery
open HybridExecution QRACMModularReaderLayout QRACMRecovery DenseBin DenseAlgorithmLaw
open PivotAccess PESSProof.Dictionary DenseAlgorithmTape
noncomputable section
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable (ws os : List ℕ) (q : ℕ) [NeZero q] (red : ∀ a∈ws++os,a<q)
variable (small : q<QRACMConcreteTable.Population ws os) (r : ZMod q)
local notation "ell" => ws.length+os.length
local notation "dist" => (ws.length/10)
local notation "hd₀" => (Nat.div_le_self ws.length 10)

def found (ab : PivotAccess.MaskPair) :=
  Execution.atom (pureLaw (packPair ws os (liftEarly os ab))) []
    {classicalOps:=8*(ell)+8,retainedRecords:=8*(ell)+8}

def body (ok : balancedTest ws dist=none) (z : seed ws dist) : Execution (Option (Witnesses ws os)) :=
  let c := C ws os dist hd₀ ok
  let early := QRACMModularEarly.run c z
  match early.1 with
  | none => QRACMModularPairExecution.run ws os dist hd₀ ok z q red small r
  | some ab => found ws os ab

theorem body_output (ok : balancedTest ws dist=none) (z : seed ws dist) :
    (body ws os q red small r ok z).output=fromSeed ws os dist q r.val z := by
  let c := C ws os dist hd₀ ok
  dsimp only [body]
  have early := (QRACMModularEarly.spec c z).1
  cases h : (QRACMModularEarly.run c z).1 with
  | none =>
    have E := early.symm.trans h
    change _ = (match PivotAccess.early (c.firstTable z) with
      | some ab => pureLaw (packPair ws os (liftEarly os ab))
      | none => searchPair (QRACMModularReader.read ws os dist hd₀ ok z q r))
    rw [E]
    exact QRACMModularPairExecution.output ..
  | some ab =>
    have E := early.symm.trans h
    change _ = (match PivotAccess.early (c.firstTable z) with
      | some ab => pureLaw (packPair ws os (liftEarly os ab))
      | none => searchPair (QRACMModularReader.read ws os dist hd₀ ok z q r))
    rw [E]
    exact Execution.atom_output ..

def seeded (ok : balancedTest ws dist=none) (z : seed ws dist) :=
  let c := C ws os dist hd₀ ok
  let rz := complete ws os dist hd₀ ok z
  let setup := QRACMModularPhysicalSetup.ops c rz
  let inspect := (QRACMModularEarly.run c z).2
  ((body ws os q red small r ok z).retain setup).prepend []
    {classicalOps:=setup+inspect,retainedRecords:=setup+inspect}

def seeds :=
  let p := QRACMNativeTableSeed.program ws dist hd₀
  let sieve := (IntegerPrimeRanks.prepare (ws.length.choose dist)).2
  ((QRACMRankExecution.execute p).retain sieve).prepend [] {classicalOps:=sieve,retainedRecords:=sieve}

theorem seeds_output : (seeds ws).output=QRACMRecovery.seeds ws dist hd₀ := by
  rw [seeds,Execution.prepend_output,Execution.retain_output]
  exact QRACMRankExecution.output_with _ (QRACMNativeTableSeed.program ws dist hd₀)

def recovery :=
  let t := IntegerShortWork.test ws dist
  let e := if clean : t.1=none then
    (seeds ws).bind (seeded ws os q red small r ((IntegerShortWork.test_value ws dist).symm.trans clean))
  else found ws os (pos (t.1.getD []),neg (t.1.getD []))
  e.prepend [] {classicalOps:=t.2,retainedRecords:=t.2}

theorem recovery_output : (recovery ws os q red small r).output=QRACMRecovery.recover ws os dist q hd₀ r.val := by
  unfold recovery QRACMRecovery.recover
  rw [Execution.prepend_output]
  simp only [IntegerShortWork.test_value]
  by_cases ok : balancedTest ws dist=none
  · rw [dite_eq_left ok,Execution.bind_output,seeds_output]
    simp only [seeded,Execution.prepend_output,Execution.retain_output,body_output,ok]
  · rw [dite_eq_right ok]
    cases he : balancedTest ws dist with
    | none => exact (ok he).elim
    | some x => exact Execution.atom_output ..

def original := (recovery ws os q red small r).processed (QRACMModularValidation.check ws os q) (16*(ell)+10)

theorem original_output : (original ws os q red small r).output=recoverOriginal ws os dist q hd₀ r.val := by
  rw [original,Execution.processed_output,recovery_output]
  unfold recoverOriginal ModularBranchLaw.push
  apply law_eq_of_expect
  intro f; simp only [DenseAlgorithmLaw.map_expect]
  apply congrArg _; funext o
  exact congrArg f (QRACMModularValidation.spec ws os q o).1

def dispatch : Option (ZMod q) → Execution (Option (ModularBranchLaw.Witness (ws++os)))
  | none => Execution.atom (pureLaw none) [] {classicalOps:=1}
  | some v => original ws os q red small v

def sampled (p : Law (Option (ZMod q))) := Execution.mixed p (dispatch ws os q red small)

theorem sampled_output (p : Law (Option (ZMod q))) :
    (sampled ws os q red small p).output=QRACMPrepared.sampledRecovery ws os dist hd₀ p := by
  rw [sampled,Execution.mixed_output,QRACMPrepared.sampledRecovery]
  congr 1; funext o
  cases o with
  | none => exact Execution.atom_output ..
  | some v => exact original_output ws os q red small v

end
end PESS.QRACMModularRunRecovery
