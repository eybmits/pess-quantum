import Analysis.QRACMModularFindExecution
import Analysis.QRACMMeasuredPacking

/-! Two native measured witness searches on one table. The first mask lives
through the second search, whose predicate rejects that same original mask. -/
namespace PESS.QRACMModularPairExecution
open QRACMModularReaderLayout QRACMModularReader HybridExecution DenseBin DenseAlgorithmLaw
open QRACMMeasuredPacking ClassicalCoordinates FiniteAbelianPolynomial PESSProof.Dictionary
noncomputable section
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q] (red : ∀ a∈ws++os,a<q)
variable (small : q<QRACMConcreteTable.Population ws os) (r : ZMod q)
local notation "ell" => ws.length+os.length
local notation "lookup₀" => QRACMModularFindExecution.run ws os d hd ok z q red small r
local notation "rd₀" => QRACMModularReader.read ws os d hd ok z q r

def keep (n : ℕ) := 4*n+8

def second (x : Mask ws os) :=
  let copy := pack (x.1.val++x.2.val)
  let e := (lookup₀ (some x)).mapped (Option.map (Prod.mk x))
  (e.retain (keep (ell))).prepend [] {classicalOps:=copy.cost+ws.length+3,retainedRecords:=keep (ell)}

def continuation : Option (Mask ws os) → Execution (Option (QRACMRecovery.Witnesses ws os))
  | none => Execution.atom (pureLaw none) [] {classicalOps:=1}
  | some x => second ws os d hd ok z q red small r x

def run := (lookup₀ none).bind (continuation ws os d hd ok z q red small r)

theorem output : (run ws os d hd ok z q red small r).output=QRACMRecovery.searchPair rd₀ := by
  unfold run QRACMRecovery.searchPair
  rw [Execution.bind_output,QRACMModularFindExecution.output]
  congr 1; funext o
  cases o with
  | none => exact Execution.atom_output ..
  | some x =>
    simp only [continuation,second,Execution.prepend_output,Execution.retain_output,Execution.mapped_output,QRACMModularFindExecution.output]

def timeFactor (n : ℕ) := 2*QRACMModularFindExecution.workFactor n+(5*n+5)
def cells (n : ℕ) := QRACMModularFindExecution.cellFactor n+keep n
theorem polynomials : Bounded timeFactor ∧ Bounded cells := by
  let V:=variable_bound
  let C:=QRACMModularFindExecution.polynomials.2
  let T:=QRACMModularFindExecution.polynomials.1
  exact ⟨bound_of% 2*T+(5*V+5),bound_of% C+(4*V+8)⟩

theorem prepare_skip (x : Mask ws os) :
    (pack (x.1.val++x.2.val)).value=QRACMModularReader.skipIndex ws os (some x) ∧
    (pack (x.1.val++x.2.val)).cost+ws.length+3≤5*(ell)+4 := by
  have H := pack_spec (x.1.val++x.2.val)
  refine ⟨by simp [QRACMModularReader.skipIndex],?_⟩
  rw [H.2,List.length_append,x.1.property,x.2.property]; omega

/-- Worst reached history, including retaining the first output and
encoding it for the second physical phase. -/
theorem balanced (radius : d=ws.length/10) (shortest : 2^(ws.length+os.length)≤2*q)
    (left : ws.length≤os.length+1) (right : os.length≤ws.length+1)
    (h : (run ws os d hd ok z q red small r).History) :
    let u := (run ws os d hd ok z q red small r).usage h
    (u.work:ℝ)≤(timeFactor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) ∧ u.activeBits≤QRACMModularSearchWork.storage (ell) ∧
    (u.retainedRecords:ℝ)≤(cells (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  intro u
  let R := (q:ℝ)^((11:ℝ)/40)
  let T := (QRACMModularFindExecution.workFactor (ell):ℝ)*R
  let M := (QRACMModularFindExecution.cellFactor (ell):ℝ)*R
  let B := QRACMModularSearchWork.storage (ell)
  let extra := 5*(ell)+5
  have one : 1≤R := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have pay (k : ℕ) : (k:ℝ)≤k*R := by simpa only [mul_one] using mul_le_mul_of_nonneg_left one (Nat.cast_nonneg k)
  have bounds (o) (t : (lookup₀ o).History) := QRACMModularFindExecution.balanced ws os d hd ok z q red small r o radius shortest left right t
  have next (o : Option (Mask ws os)) (t : (continuation ws os d hd ok z q red small r o).History) :
      let v := (continuation ws os d hd ok z q red small r o).usage t
      (v.work:ℝ)≤T+extra ∧ v.activeBits≤B ∧ (v.retainedRecords:ℝ)≤M+keep (ell) := by
    cases o with
    | none =>
      intro v
      simp only [v,continuation,Execution.atom,Usage.work,Nat.add_zero,Nat.cast_one,Nat.cast_zero]
      have ht : 0≤T := by dsimp only [T,R]; positivity
      have hm : 0≤M := by dsimp only [M,R]; positivity
      have e : 1≤extra := by dsimp only [extra]; omega
      exact ⟨(by exact_mod_cast e : (1:ℝ)≤extra).trans (le_add_of_nonneg_left ht),Nat.zero_le _,by positivity⟩
    | some x =>
      intro v
      let v' := (lookup₀ (some x)).usage t
      have H := bounds (some x) t
      have p := (prepare_skip ws os x).2
      have ex : (pack (x.1.val++x.2.val)).cost+ws.length+3≤extra := by dsimp only [extra]; omega
      have W : v.work=(pack (x.1.val++x.2.val)).cost+ws.length+3+v'.work := by
        let k := (pack (x.1.val++x.2.val)).cost+ws.length+3
        let header : Usage := {classicalOps:=k,retainedRecords:=keep (ell)}
        dsimp only [v,continuation,second,Execution.prepend,Execution.retain,Execution.mapped]
        rw [Usage.work_thenUse,Usage.work_retain]
        rfl
      have S : v.retainedRecords=max (keep (ell)) (keep (ell)+v'.retainedRecords) := by
        dsimp only [v,continuation,second,Execution.prepend,Execution.retain,Execution.mapped,Usage.thenUse,Usage.retain,v']
      refine ⟨?_,?_,?_⟩
      · rw [W,Nat.cast_add]; exact (add_le_add (by exact_mod_cast ex) H.1).trans_eq (add_comm ..)
      · simpa only [v,continuation,second,Execution.prepend,Execution.retain,Execution.mapped,Usage.thenUse,Usage.retain,Nat.zero_max] using H.2.1
      · rw [S,max_eq_right (Nat.le_add_right ..),Nat.cast_add]; exact (add_le_add (le_refl _) H.2.2).trans_eq (add_comm ..)
  let a := (lookup₀ none).usage h.1
  let b := (continuation ws os d hd ok z q red small r ((lookup₀ none).flow.result h.1)).usage h.2
  have A := bounds none h.1
  have K := next _ h.2
  have W : u.work=a.work+b.work := Usage.work_thenUse a b
  have Mbound : (max a.retainedRecords b.retainedRecords:ℝ)≤M+keep (ell) :=
    max_le (A.2.2.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) K.2.2
  refine ⟨?_,max_le A.2.1 K.2.1,?_⟩
  · rw [W,Nat.cast_add]
    apply (add_le_add A.1 K.1).trans
    change T+(T+(extra:ℝ))≤(timeFactor (ell):ℝ)*R
    have e := pay extra
    change (QRACMModularFindExecution.workFactor (ell):ℝ)*R + ((QRACMModularFindExecution.workFactor (ell):ℝ)*R+extra)≤_
    change _≤((2*QRACMModularFindExecution.workFactor (ell)+extra:ℕ):ℝ)*R
    push_cast; linarith
  · change ((max a.retainedRecords b.retainedRecords:ℕ):ℝ)≤(cells (ell):ℝ)*R
    rw [Nat.cast_max]
    apply Mbound.trans
    unfold cells; rw [Nat.cast_add,add_mul]; exact add_le_add (le_refl _) (pay _)

end
end PESS.QRACMModularPairExecution
