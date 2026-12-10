import Analysis.QRACMFarSpaceWork

/-! Lift the physical trial and its per-history resources through the
bounded repetitions and original visible far schedule. -/
namespace PESS.QRACMFarScheduleWork

open QRACMFarRun QRACMFarTrialWork QRACMFarList QRACMFarMetadataWork QRACMFarSpaceWork
open DenseBin DenseAlgorithmLaw PESSProof.Dictionary IntegerStructure IntegerKey IntegerPermutation

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ)

/-- The short test either supplies a witness immediately or passes its
no-relation certificate to the measured birthday trial. -/
inductive AttemptChoice (test : Prop) (Recorded : test → Type) where
  | short (stop : ¬test)
  | measured (go : test) (ledger : Recorded go)

abbrev Attempt (t : Tag a) := AttemptChoice (balancedTest (pivot a t) (d a t)=none)
  (fun go => QRACMFarHistoryWork.ledger a t go)

def work {t : Tag a} : Attempt a t → ℕ
  | .short _ => shortOps a t
  | .measured ok h => QRACMFarHistoryWork.classicalOps a t ok h+
      QRACMFarHistoryWork.searchEvents a t ok h+QRACMFarPhysicalWork.seedFactor a t ok+
      QRACMFarSpaceWork.cells a t ok h

def workspace {t : Tag a} : Attempt a t → ℕ
  | .short _ => 0
  | .measured ok h => QRACMFarSpaceWork.workspace a t ok h

def cells {t : Tag a} : Attempt a t → ℕ
  | .short _ => 0
  | .measured ok h => QRACMFarSpaceWork.cells a t ok h

abbrev ordinaryWork (n : ℕ) := ordinaryEnvelope n+2*captureEnvelope n+sortEnvelope n*roundsEnvelope n
abbrev cellsEnvelope (n : ℕ) := 4*tableEnvelope n+2*(n+4)*roundsEnvelope n+2
abbrev trialEnvelope (n : ℕ) := ordinaryWork n+roundsEnvelope n*searchEnvelope n+seedEnvelope n+cellsEnvelope n

/-- Charge the operations and reserve a word write for each captured cell
on every reached trial, including tags with insufficient surplus. -/
theorem attempt_work (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (large : 5120≤n) (t : Tag a) (run : Attempt a t) :
    (work a run:ℝ)≤(trialEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  cases run with
  | short _ =>
    have width : (pivot a t).length≤QRACMFarBudget.block n := by simp [pivot,firstBlock]
    have time := QRACMFarShortWork.short_exponent (pivot a t) n width
    have ⟨len,span⟩ := dimensions a t promise
    have l : (pivot a t).length≤n+1 := by omega
    have s : (pivot a t).sum.size≤2*n := (Nat.size_le_size (Nat.le_add_right ..)).trans span
    have h : QRACMFarShortWork.shortCoeff (pivot a t).length (pivot a t).sum.size≤
        QRACMFarShortWork.shortCoeff (n+1) (2*n) := by unfold QRACMFarShortWork.shortCoeff; gcongr
    have grown : (2*(QRACMFarShortWork.shortCoeff (pivot a t).length (pivot a t).sum.size:ℝ))≤trialEnvelope n := by
      have b : QRACMFarShortWork.shortCoeff (pivot a t).length (pivot a t).sum.size*2≤trialEnvelope n := by
        unfold trialEnvelope ordinaryWork ordinaryEnvelope
        omega
      exact_mod_cast (show 2*QRACMFarShortWork.shortCoeff (pivot a t).length (pivot a t).sum.size≤trialEnvelope n by
        rw [Nat.mul_comm]; exact b)
    exact time.trans (mul_le_mul_of_nonneg_right grown (by positivity))
  | measured ok h =>
    have cutoff := QRACMFarCutoff.uniform_cutoff a promise large t
    have c := history_classical_bound a t ok promise far cutoff h
    have g := history_search_bound a t ok promise far cutoff h
    have s : (QRACMFarPhysicalWork.seedFactor a t ok:ℝ)≤seedEnvelope n :=
      by exact_mod_cast seed_factor_bound a t ok promise
    have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
    have se : (QRACMFarPhysicalWork.seedFactor a t ok:ℝ)≤(seedEnvelope n:ℝ)*E :=
      s.trans (le_mul_of_one_le_right (by positivity) one)
    have alloc := cells_bound a t ok promise far cutoff h
    have sum : (work a (t:=t) (.measured ok h):ℝ)=
        (QRACMFarHistoryWork.classicalOps a t ok h:ℝ)+(QRACMFarHistoryWork.searchEvents a t ok h:ℝ)+
          (QRACMFarPhysicalWork.seedFactor a t ok:ℝ)+(QRACMFarSpaceWork.cells a t ok h:ℝ) := by
      simp only [work,Nat.cast_add]
    rw [sum]
    calc
      _ ≤ ((ordinaryEnvelope n:ℝ)+2*(captureEnvelope n:ℝ)+(sortEnvelope n:ℝ)*(roundsEnvelope n:ℝ))*E+
          (roundsEnvelope n:ℝ)*(searchEnvelope n:ℝ)*E+(seedEnvelope n:ℝ)*E+
          (4*(tableEnvelope n:ℝ)+2*((n:ℝ)+4)*(roundsEnvelope n:ℝ)+2)*E :=
        add_le_add (add_le_add (add_le_add c g) se) alloc
      _ = _ := by simp only [trialEnvelope,ordinaryWork,cellsEnvelope,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,E]; ring

theorem attempt_space (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (large : 5120≤n) (t : Tag a) (run : Attempt a t) :
    workspace a run≤workspaceEnvelope n ∧ (cells a run:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  cases run with
  | short _ => exact ⟨Nat.zero_le _,by simp only [cells,Nat.cast_zero]; positivity⟩
  | measured ok h =>
    have cutoff := QRACMFarCutoff.uniform_cutoff a promise large t
    refine ⟨workspace_bound a t ok promise h,?_⟩
    have b := cells_bound a t ok promise far cutoff h
    simpa only [cells,cellsEnvelope,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add] using b

/-- Attempts actually reached for each tag. The cost sum visits only the
original visible schedule. Unreached attempts contribute no entries. -/
def scheduleWork (histories : ∀ t : Tag a, List (Attempt a t)) : ℕ :=
  ((QRACMFarRun.schedule a).map fun t => ((histories t).map (work a)).sum).sum

private theorem weight_sum_le (xs : List ℕ) (u : ℝ) (h : ∀ x∈xs,(x:ℝ)≤u) :
    (xs.sum:ℝ)≤(xs.length:ℝ)*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := h x (by simp)
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add first rest).trans_eq (by ring)

abbrev scheduleEnvelope (n : ℕ) := (n+1)*(30*Pmax n)*trialEnvelope n

/-- Sum the actual tag histories through their public repetition budget.
The resulting bound is uniform over all reached measurements. -/
theorem run_work (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (large : 5120≤n) (histories : ∀ t : Tag a, List (Attempt a t))
    (counts : ∀ t,(histories t).length≤30*P a t) :
    (scheduleWork a histories:ℝ)≤(scheduleEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let U := (trialEnvelope n:ℝ)*E
  let F := (30*(Pmax n:ℝ))*U
  let L := (QRACMFarRun.schedule a).map (fun t => ((histories t).map (work a)).sum)
  have tag (t : Tag a) : (((histories t).map (work a)).sum:ℝ)≤F := by
    have proper : ∀ x∈(histories t).map (work a),(x:ℝ)≤U := by
      intro x hx
      obtain ⟨run,_,rfl⟩ := List.mem_map.mp hx
      exact attempt_work a promise far large t run
    have h := weight_sum_le _ U proper
    rw [List.length_map] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by unfold U; positivity)
    have bound := Nat.mul_le_mul_left 30 (QRACMFarCutoff.overhead_bound a promise t)
    exact_mod_cast (counts t).trans bound
  have all : ∀ x∈L,(x:ℝ)≤F := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact tag t
  have count : (L.length:ℝ)≤n+1 := by
    have len : L.length≤n+1 := by simpa only [L,List.length_map] using QRACMFarRun.schedule_length a
    exact_mod_cast len
  calc
    _ ≤ (L.length:ℝ)*F := weight_sum_le L F all
    _ ≤ ((n:ℝ)+1)*F := mul_le_mul_of_nonneg_right count (by unfold F U; positivity)
    _ = _ := by unfold F U E scheduleEnvelope; push_cast; ring

/-- The physical far branch returns a valid original-index collision with
probability at least two thirds at the uniform cutoff. -/
theorem run_success (promise : total a+1<2^n) (large : 5120≤n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (2:ℝ)/3≤success (QRACMFarPhysical.run a) := by
  rw [QRACMFarPhysical.run_eq]
  exact QRACMFarCutoff.far_success a promise large far

end
end PESS.QRACMFarScheduleWork
