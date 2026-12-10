import Analysis.QRACMNearMaskLift
import Analysis.QRACMSignedPrefixWork
import Analysis.QRACMNearExecution

/-! Feed the counted signed-prefix solver into the counted original-index
decoder. The classical word traversals before and after the modular call
retain the original index labels. -/
namespace PESS.QRACMNearCheckedLift
open DenseBin DenseAlgorithmLaw HybridExecution QRACMExecutionBudget QRACMNearExecution
open Classical IntegerStructure IntegerPermutation
noncomputable section
set_option maxHeartbeats 1500000

def copy (a : Fin m → ℕ) : List (Fin m) → List ℤ × ℕ
  | [] => ([],1)
  | i::is => let t := copy a is; ((a i:ℤ)::t.1,t.2+3)

theorem copy_spec (a : Fin m → ℕ) (is : List (Fin m)) :
    (copy a is).1=is.map (fun i=>(a i:ℤ)) ∧ (copy a is).2=3*is.length+1 := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    constructor
    · simp [copy,ih.1]
    · change (copy a is).2+3=3*(is.length+1)+1; rw [ih.2]; omega

theorem signed_copy (a : Fin m → ℕ) :
    (copy a (List.finRange m)).1=signed a ∧ (copy a (List.finRange m)).2=3*m+1 := by
  simpa only [signed,List.ofFn_eq_map,List.length_finRange] using copy_spec a (List.finRange m)

def transport {j k : ℕ} (e : Fin j ↪ Fin k) (s : Finset (Fin j)) :=
  let xs := s.toList.map e
  (xs.toFinset,2*s.toList.length+1)

theorem transport_spec {j k : ℕ} (e : Fin j ↪ Fin k) (s : Finset (Fin j)) :
    (transport e s).1=s.map e ∧ (transport e s).2≤2*j+1 := by
  constructor
  · ext i; simp [transport,Finset.mem_map]
  · have c := (Finset.card_le_univ s).trans_eq (Fintype.card_fin j)
    simp only [transport,Finset.length_toList]; omega

def recast {m : ℕ} (a : Fin m → ℕ) :
    Option (Finset (Fin (signed a).length) × Finset (Fin (signed a).length)) →
      Execution (Option (Finset (Fin m) × Finset (Fin m)))
  | none => Execution.atom (pureLaw none) [] {classicalOps:=1}
  | some (s,t) => let x := transport (index a) s; let y := transport (index a) t
                  Execution.atom (pureLaw (some (x.1,y.1))) [] {classicalOps:=x.2+y.2+1,retainedRecords:=x.2+y.2+1}

theorem recast_output {m : ℕ} (a : Fin m → ℕ) (x) : (recast a x).output=
    pureLaw (x.map (fun p=>(p.1.map (index a),p.2.map (index a)))) := by
  cases x with
  | none => exact Execution.atom_output ..
  | some p => obtain ⟨s,t⟩:=p; simp only [recast,Execution.atom_output,Option.map_some,(transport_spec ..).1]

theorem recast_fits {m : ℕ} (a : Fin m → ℕ) (x) (bits : ℕ) :
    Fits (recast a x) ((4*m+3:ℕ):ℝ) bits := by
  apply of_path; intro i
  cases x with
  | none => exact ⟨by exact_mod_cast (show 1≤4*m+3 by omega),Nat.zero_le _,by exact_mod_cast Nat.zero_le _⟩
  | some p =>
    obtain ⟨s,t⟩:=p
    have X := (transport_spec (index a) s).2
    have Y := (transport_spec (index a) t).2
    have L : (signed a).length=m := List.length_ofFn
    have H : (transport (index a) s).2+(transport (index a) t).2+1≤4*m+3 := by omega
    exact ⟨by exact_mod_cast H,Nat.zero_le _,by exact_mod_cast H⟩

variable {m n : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (K : IntegerSmallPlan.Kernel b a)
local notation "Q₀" => K.q
local instance nonzero : NeZero K.q := ⟨K.positive.ne'⟩
local notation "p₀" => (QRACMModularPrefix.prepare K.q (List.get (signed b)))
local notation "l₀" => (p₀).1.1
local notation "r₀" => (p₀).1.2
variable (draw : ℕ → Execution (Option (ZMod K.q)))

def run :=
  let signedRun := QRACMSignedPrefixExecution.solve K.q (signed b) (by simpa [signed] using K.fits) draw
  let c := copy b (List.finRange m)
  (((signedRun.bind (recast b)).bind (QRACMNearMaskLift.emit K)).retain (m+1)).prepend []
    {classicalOps:=c.2,retainedRecords:=m+1}

theorem run_output (le : m≤n)
    (law : ∀G∈(QRACMModularScaleLoop.make (((l₀).length+(r₀).length)+2) 1).1,
      (draw G).output=QRACMTotalAttempt.sampler l₀ r₀ K.q G) :
    (run K draw).output=AlgorithmComposition.push (modular b K.q K.fits) (fun u=>K.liftPair u.1 u.2) := by
  rw [run,Execution.prepend_output,Execution.retain_output,Execution.bind_output,Execution.bind_output,
    QRACMSignedPrefixExecution.output _ _ _ _ law]
  unfold modular AlgorithmComposition.push
  apply DenseAlgorithmTape.law_eq_of_expect; intro f
  simp only [bind_expect,DenseAlgorithmLaw.map_expect,recast_output,QRACMNearMaskLift.emit_output K _ le,pure_expect]

theorem run_fits (le : m≤n) (t bq : ℕ → ℕ)
    (H : ∀G∈(QRACMModularScaleLoop.make (((l₀).length+(r₀).length)+2) 1).1,
      Fits (draw G) ((t (PaperModular.prefixLength K.q):ℝ)*(K.q:ℝ)^((11:ℝ)/40)) (bq (PaperModular.prefixLength K.q))) :
    let k := PaperModular.prefixLength K.q
    Fits (run K draw) ((QRACMSignedPrefixWork.runtime t k:ℝ)*(K.q:ℝ)^((11:ℝ)/40)+
      ((3*m+1)+(m+1)+(4*m+3)+QRACMNearMaskLift.fee n:ℕ)) (QRACMSignedPrefixWork.qubits bq k) := by
  intro k
  let e := QRACMSignedPrefixExecution.solve K.q (signed b) (by simpa [signed] using K.fits) draw
  have E := QRACMSignedPrefixWork.all_paths K.q (signed b) (by simpa [signed] using K.fits) draw t bq H
  let bits := QRACMSignedPrefixWork.qubits bq k
  have R := QRACMExecutionBudget.bind _ E (fun x=>recast_fits b x bits) (by positivity) (by positivity)
  have D := QRACMExecutionBudget.bind _ R (fun x=>QRACMNearMaskLift.emit_fits K x le bits) (by positivity) (by positivity)
  have L := QRACMExecutionBudget.retain D (by positivity) (m+1) le_rfl
  let header : Usage := {classicalOps:=(copy b (List.finRange m)).2,retainedRecords:=m+1}
  have T : (header.work:ℝ)≤((3*m+1:ℕ):ℝ) := by change ((copy b (List.finRange m)).2:ℝ)≤_; rw [(signed_copy b).2]
  have C : (header.retainedRecords:ℝ)≤((3*m+1:ℕ):ℝ) := by exact_mod_cast (show m+1≤3*m+1 by omega)
  have Z := QRACMExecutionBudget.prepend L (by positivity) header T (Nat.zero_le bits) C
  apply mono Z _ le_rfl
  dsimp only [k]; push_cast; ring_nf; rfl

end
end PESS.QRACMNearCheckedLift
