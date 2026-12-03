import Historical.IntegerQRACMPrefix
import Historical.IntegerInputWork
import Historical.MainResults

/-! Counted original-input entry into the negative-span prefix of the
QRACM refinement. Sorting stores the original indices, the dyadic scale
uses the measured deviation, and a sum scan determines prefix eligibility. -/
namespace PESS.IntegerQRACMSelectedPrefix
open scoped BigOperators
open IntegerQRACMPrefix IntegerStructure IntegerPermutation HybridExecution
open DenseBin DenseAlgorithmLaw IntegerHeadlineStructure ClassicalStructuralArithmetic
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
attribute [local irreducible] rawSolver

def measuredDistance {n : ℕ} (a : Fin n → ℕ) := deviation (two n) (IntegerInputWork.sortedRead a)

theorem distance_value {n : ℕ} (a : Fin n → ℕ) :
    (measuredDistance a).value=distance (IntegerKey.weights (sorted a) n) := by
  rw [measuredDistance,deviation_value,IntegerInputWork.sortedRead_eq,binary_distance]

def length {n : ℕ} (a : Fin n → ℕ) :=
  min n ((IntegerSmallSelections.scale (measuredDistance a).value n).first.getD 0)

theorem length_le {n : ℕ} (a : Fin n → ℕ) : length a≤n := min_le_left .. 

private theorem length_eq {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n)
    (lo : 8*distance (IntegerKey.weights (sorted a) n)≤(2:ℤ)^l)
    (hi : (2:ℤ)^l < 16*distance (IntegerKey.weights (sorted a) n)) : length a=l := by
  let A := distance (IntegerKey.weights (sorted a) n)
  have small : 8*A≤(2:ℤ)^n := lo.trans (pow_le_pow_right₀ (by norm_num) hl)
  have ex : ∃ j : ℕ, 8*A≤(2:ℤ)^j := ⟨n,small⟩
  have selected : Nat.find ex=l := (Nat.find_eq_iff ex).mpr ⟨lo,fun j hj prior => by
    have up := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) (show j+1≤l by omega)
    rw [pow_succ] at up
    change (2:ℤ)^l < 16*A at hi
    omega⟩
  unfold length
  rw [distance_value,IntegerSmallSelections.scale_select A n small]
  simp [selected,min_eq_right hl]

/-- The sorted weight array, read at the selected prefix coordinates. -/
def coefficients {n : ℕ} (a : Fin n → ℕ) : Fin (length a) → ℕ :=
  fun i => IntegerInputWork.sortedRead a (Fin.castLE (length_le a) i)

theorem coefficients_eq {n : ℕ} (a : Fin n → ℕ) :
    coefficients a=a ∘ embedding a (length_le a) := by
  funext i
  simp only [coefficients,IntegerInputWork.sortedRead_eq,IntegerPermutation.entire]
  rfl

private def sum {n : ℕ} (a : Fin n → ℕ) := PaperMain.sumProgram (length a) (coefficients a)

def eligible {n : ℕ} (a : Fin n → ℕ) := decide ((sum a).1<2^(length a))

theorem eligible_iff {n : ℕ} (a : Fin n → ℕ) :
    eligible a=true ↔ spanError (IntegerKey.weights (sorted a) (length a))<0 := by
  rw [eligible,decide_eq_true_eq]
  rw [sum,(PaperMain.sumProgram_spec ..).1]
  rw [prefix_weights a (length_le a),← coefficients_eq a]
  unfold PaperIntegerReduction.modulus spanError total
  rw [sub_neg]
  exact_mod_cast Iff.rfl

/-- Pay for sorting, deviations, the dyadic scan, the prefix sum, its reads
from the prepared array, and integer threshold comparisons. -/
def prepareWork {n : ℕ} (a : Fin n → ℕ) :=
  (IntegerInputWork.prepare a).work+(measuredDistance a).cost+
    (IntegerSmallSelections.scale (measuredDistance a).value n).cost+
    (sum a).2+12*(n+1)+1024

private theorem prepare_bound {n : ℕ} (a : Fin n → ℕ) : prepareWork a≤2048*(n+1)^2 := by
  have s := IntegerInputWork.prepare_work a
  have b := Nat.log2_le_self n
  have d := deviation_cost (two n) (IntegerInputWork.sortedRead a)
  have t := (PaperMain.sumProgram_spec (length a) (coefficients a)).2
  have k := length_le a
  dsimp only [prepareWork,measuredDistance,sum]
  rw [IntegerSmallSelections.scale_cost,t]
  nlinarith [Nat.mul_le_mul_right n (Nat.add_le_add_right b 1)]

private def getIndex {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n) (i : Fin l) : Fin n :=
  let rs := (IntegerInputWork.prepare a).entries
  (rs[i.val]?.map Prod.snd).getD (Fin.castLE hl i)

private theorem getIndex_value {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n) (i : Fin l) :
    getIndex a hl i=embedding a hl i := by
  dsimp only [getIndex]
  rw [IntegerInputWork.prepare_entries,Array.getElem?_eq_getElem (by simp; exact i.isLt.trans_le hl)]
  simp only [Array.getElem_ofFn,Option.map_some,Option.getD_some]
  rfl

private def recover {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n) (x : PaperTradeoff.Mask l) :=
  (((List.finRange l).filter fun i => x.val i=1).map (getIndex a hl)).toFinset

private theorem recover_value {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n) (x : PaperTradeoff.Mask l) :
    recover a hl x=(PaperTradeoff.subset x).map (embedding a hl) := by
  classical
  ext j
  simp [recover,PaperTradeoff.subset,getIndex_value]

/-- Reading the permutation and collecting two distinct ordered index lists
takes O(n²) even if the output finite sets use linear insertion searches. -/
private def recoverBoth {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n)
    (o : Option (IntegerKernelRun.Pair l)) : (Option (Finset (Fin n) × Finset (Fin n))) × ℕ :=
  match o with
  | none => ⟨none,1⟩
  | some xy => ⟨some (recover a hl xy.1,recover a hl xy.2),8*(l+1)^2⟩

private theorem recoverBoth_bound {n l : ℕ} (a : Fin n → ℕ) (hl : l≤n) (o : Option (IntegerKernelRun.Pair l)) :
    (recoverBoth a hl o).2 ≤ 8*(n+1)^2 := by
  cases o with
  | none => change 1≤8*(n+1)^2; nlinarith
  | some z => exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) 2)

private noncomputable def prefixCall {n : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i) (hit : eligible a=true) :=
  let c := coefficients a
  have hp : (∑ i,c i)+1<2^(length a) := by
    rw [show c=a ∘ embedding a (length_le a) from coefficients_eq a]
    exact prefix_promise a _ ((eligible_iff a).mp hit)
  have pos (i : Fin (length a)) : 0<c i := by
    rw [show c=a ∘ embedding a (length_le a) from coefficients_eq a]
    exact positive _
  NativeIntegerExecution.run (fun _ : Fin (length a) => 2) c (fun _ => by decide) pos
    (NativeBinaryExecution.promise _ c hp) (2^(length a/4)) (Nat.one_le_pow _ 2 (by decide))

private theorem prefixCall_eq {n : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i) (hit : eligible a=true) :
    prefixCall a positive hit=rawSolver a positive (length_le a) ((eligible_iff a).mp hit) := by
  simp only [prefixCall,rawSolver,coefficients_eq]

noncomputable def run {n : ℕ} (a : Fin n → ℕ) (positive : ∀ i,0<a i) (hit : eligible a=true) :=
  let E := prefixCall a positive hit
  let controller : Usage := {classicalOps := prepareWork a+8*(n+1)^2, retainedRecords := 2048*(n+1)^2}
  ((E.mapped (fun o => (recoverBoth a (length_le a) o).1)).retain (2048*(n+1)^2)).prepend [] controller

/-- The original-input subcase, including ordering, selection, guard and
return of the original subsets. Resource bounds count all those stages. -/
theorem certified {n : ℕ} (a : Fin n → ℕ) (positive : ∀i,0<a i)
    (promise : total a+1<2^n)
    (small : 8*distance (IntegerKey.weights (sorted a) n) ≤ (2:ℤ)^n)
    (refined : distance (IntegerKey.weights (sorted a) n)^500 ≤ (2:ℤ)^(401*n))
    (hit : eligible a=true) :
    let E := run a positive hit
    (∀ xy, ¬(xy.1≠xy.2 ∧ value a xy.1=value a xy.2) → E.output.weight (some xy)=0) ∧
      (2:ℝ)/3 ≤ success E.output ∧
      E.WorkBound ((2048*(n+1)^2:ℕ)+
        (8*(10^100:ℝ)*((n+11:ℕ):ℝ)^80*(2:ℝ)^(7*n/32)+(8*(n+1)^2:ℕ))) ∧
      E.SpaceBound (10^80*(n+11)^80)
        (2048*(n+1)^2+8*10^100*(n+11)^80*2^(7*n/32)) := by
  obtain ⟨l,hl,_,_,lo,hi,_,_,_,_⟩ := IntegerPermutation.from_input a promise small
  have select := length_eq a hl lo hi
  have width : 500*length a ≤ 401*n+2000 := by
    rw [select]
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
    calc
      (2:ℤ)^(500*l) = ((2:ℤ)^l)^500 := by rw [←pow_mul,Nat.mul_comm]
      _ ≤ (16*distance (IntegerKey.weights (sorted a) n))^500 := pow_le_pow_left₀ (by positivity) hi.le _
      _ ≤ (16:ℤ)^500*(2:ℤ)^(401*n) := by rw [mul_pow]; gcongr
      _ = _ := by rw [show (16:ℤ)=2^4 by decide,←pow_mul,show 4*500=2000 by decide,←pow_add,Nat.add_comm]
  let K := prefixCall a positive hit
  obtain ⟨snd,win,work,mem⟩ := negative_span_run a positive (length_le a) width ((eligible_iff a).mp hit)
  rw [←prefixCall_eq a positive hit] at snd win work mem
  let f := fun (xy : IntegerKernelRun.Pair (length a)) => (recover a (length_le a) xy.1,recover a (length_le a) xy.2)
  have val : (fun o => (recoverBoth a (length_le a) o).1)=Option.map f := by funext o; cases o <;> rfl
  have out : (run a positive hit).output=AlgorithmComposition.push K.output f := by
    rw [run,Execution.prepend_output,Execution.retain_output,Execution.mapped_output,val]
    rfl
  let bits := 10^80*(n+11)^80
  let records := 8*10^100*(n+11)^80*2^(7*n/32)
  let restored := K.mapped (fun o => (recoverBoth a (length_le a) o).1)
  let recovered := restored.retain (2048*(n+1)^2)
  let u : Usage := {classicalOps := prepareWork a+8*(n+1)^2, retainedRecords := 2048*(n+1)^2}
  change (∀ xy, _ → (run a positive hit).output.weight (some xy)=0) ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [out]
    apply AlgorithmComposition.push_support K.output f (fun xy => (f xy).1≠(f xy).2 ∧ value a (f xy).1=value a (f xy).2)
    · simpa only [K,f,IntegerKernelRun.event,recover_value] using snd
    · intro z hz; exact hz
  · rw [out,AlgorithmComposition.push_success]; exact win
  · have cap := Execution.prepend_workBound recovered [] u _ work
    apply Execution.workBound_mono (recovered.prepend [] u) cap
    have h : ((prepareWork a:ℕ):ℝ)≤(2048*(n+1)^2:ℕ) := by exact_mod_cast prepare_bound a
    let D := 8*(10^100:ℝ)*((n+11:ℕ):ℝ)^80*(2:ℝ)^(7*n/32)
    have uh : (u.work:ℝ) = ((prepareWork a:ℕ):ℝ)+(8*(n+1)^2:ℕ) := by
      change ((prepareWork a+8*(n+1)^2:ℕ):ℝ) = _
      rw [Nat.cast_add]
    rw [uh]
    change (prepareWork a:ℝ)+(8*(n+1)^2:ℕ)+D ≤ (2048*(n+1)^2:ℕ)+(D+(8*(n+1)^2:ℕ))
    linarith only [h]
  · apply Execution.prepend_space recovered [] u _ _
      (Execution.retain_space restored (2048*(n+1)^2) bits records mem)
    exact ⟨Nat.zero_le _,Nat.le_add_right _ _⟩

end PESS.IntegerQRACMSelectedPrefix
