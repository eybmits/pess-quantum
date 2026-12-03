import Analysis.IntegerPermutation
import Historical.WindowOriginal
import Historical.NoReadOriginal

/-! Apply the native modular solvers to the small-distance key from an
arbitrarily ordered integer instance. The resource bounds in this file are
for the modular calls; the index interpretation is given explicitly. -/
namespace PESS.IntegerKernelRun
open scoped BigOperators
open PaperModular IntegerKey IntegerPermutation IntegerStructure
open CarryCore KernelDomain StabilityProfile CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open PESSProof.Historical.ModularCost

abbrev Pair (m : ℕ) := PaperTradeoff.Mask m × PaperTradeoff.Mask m

def event {n m : ℕ} (a : Fin n → ℕ) (output : Pair m → Finset (Fin n) × Finset (Fin n))
    (E : Execution (Option (Pair m))) :=
  ∀ xy, ¬((output xy).1 ≠ (output xy).2 ∧ IntegerStructure.value a (output xy).1 =
    IntegerStructure.value a (output xy).2) → E.output.weight (some xy)=0

private theorem transfer {n l m q : ℕ} [NeZero q] (a : Fin n → ℕ) (c : Fin l → ℕ) (hm : m≤l)
    (g : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n))
    (valid : ∀ s t,s≠t → IntegerStructure.value c s%q=IntegerStructure.value c t%q →
      (g s t).1 ≠ (g s t).2 ∧ IntegerStructure.value a (g s t).1 = IntegerStructure.value a (g s t).2)
    (E : Execution (Option (Pair m)))
    (law : ∀ xy, ¬(indices hm xy.1 ≠ indices hm xy.2 ∧ (∑i ∈ indices hm xy.1,(c i:ZMod q)) =
        ∑i ∈ indices hm xy.2,(c i:ZMod q)) → E.output.weight (some xy)=0) :
    event a (fun xy => g (indices hm xy.1) (indices hm xy.2)) E := by
  intro xy bad
  apply law
  rintro ⟨ne,eq⟩
  apply bad
  apply valid _ _ ne
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simpa [IntegerStructure.value] using eq

noncomputable def ordinaryBound (m : ℕ) (q : ℝ) : ℝ :=
  ((5*m+1:ℕ):ℝ)+(initWork m:ℝ)+4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*q))*
    ((localWork m+PaperNoReadTarget.surcharge (queryScale m):ℕ):ℝ)

/-- Both verified modular algorithms on the *same* derived key. In each case
the original integer subsets and their exact equality are part of the claim. -/
theorem small_distance {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hs : 8*distance (weights (sorted a) n) ≤ 2^n) :
    ∃ l ≤ n, ∃ q : ℕ, 0<q ∧ q<2^l ∧ (2:ℤ)^l < 16*distance (weights (sorted a) n) ∧
      let m := prefixLength q
      ∃ output : Pair m → Finset (Fin n) × Finset (Fin n),
      ∃ free tab : Execution (Option (Pair m)),
        event a output free ∧ (2:ℝ)/3 ≤ success free.output ∧
        free.WorkBound (ordinaryBound m q) ∧
        free.SpaceBound (bitCap m + PaperNoReadTarget.surcharge (queryScale m)) (m+40*(m+1)+16) ∧
        (∀z,(free.usage z).tableReads=0) ∧
        event a output tab ∧ (2:ℝ)/3 ≤ success tab.output ∧
        tab.WorkBound ((PaperWindowModular.polynomial m:ℝ)*(6*(q:ℝ)^(1/3:ℝ))) ∧
        tab.SpaceBound (PaperWindowModular.bits m) (m+PaperWindowModular.records m (PaperWindowModular.budget m)) := by
  obtain ⟨l,hl,q,g,_,size,hq,hp',_,valid⟩ := from_input a hp hs
  let : NeZero q := ⟨hq.ne'⟩
  let c := weights (sorted a) l
  let hm := (prefix_bounds hq hp').1
  let out (xy : Pair (prefixLength q)) := g (indices hm xy.1) (indices hm xy.2)
  obtain ⟨s₁,p₁,w₁,b₁,r₁⟩ := PaperNoReadOriginal.original_modular_no_reads l q (fun i => (c i:ℤ)) hp'
  obtain ⟨s₂,p₂,w₂,b₂⟩ := PaperWindowOriginal.cube_root l q (fun i => (c i:ℤ)) hp'
  exact ⟨l,hl,q,hq,hp',size,out,_,_,transfer a c hm g valid _ (by simpa only [Int.cast_natCast] using s₁),
    p₁,w₁,b₁,r₁,transfer a c hm g valid _ (by simpa only [Int.cast_natCast] using s₂),p₂,w₂,b₂⟩
end PESS.IntegerKernelRun
