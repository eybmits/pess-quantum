import Historical.NoReadModular
import Historical.ModularPrefix

/-! The original signed-input modular PESS endpoint. Its input pass and
chosen-table preprocessing, native sampler, and both measured searches
are included in one execution. Scalar access to one signed integer and
Euclidean remainder cost one word operation each. Subsets of the original
index type are decoded from the two returned binary masks by `indices`.
All table accesses after a measurement are ordinary classical operations. -/
namespace PESS.PaperNoReadOriginal

open scoped BigOperators
open CarryCore KernelDomain StabilityProfile CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open PaperModular PESSProof.Historical.ModularCost

/-- A uniform cubic envelope for the additional local events and wires. -/
theorem literal_gate_overhead_bound (B : ℕ) : PaperNoReadTarget.surcharge B ≤ 700000*(B+1)^3 := by
  unfold PaperNoReadTarget.surcharge PaperMarkerRead.baseCost PaperMarkerRead.recordCost
  nlinarith only [Nat.zero_le B,Nat.zero_le (B^2),Nat.zero_le (B^3)]

/-- Bounded error, polynomial-times-square-root work, polynomial active
quantum space, linearly many retained classical records, and zero coherent
table reads on every execution history. The modulus one is included. -/
theorem original_modular_no_reads (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q < 2^n) :
    let m := prefixLength q
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    let d := fun _ : Fin m => 2
    let hd : ∀ i, 1 ≤ d i := fun _ => by decide
    let hP : 1 < boxPopulation d := by
      rw [show boxPopulation d = 2^m from BinaryResourceBounds.binary_population m]
      exact lt_of_le_of_lt (show 1 ≤ q from NeZero.pos q) (prefix_bounds (NeZero.pos q) hp).2.1
    let r := prefixRun q m a
    let w : Fin m → ZMod q := fun i => (r.data[i.val]! : ZMod q)
    let E := withPrefix r (PaperNoReadModular.small d w hd hP)
    (∀ xy, ¬ (indices hm xy.1 ≠ indices hm xy.2 ∧
       (∑ i ∈ indices hm xy.1, (a i : ZMod q)) = ∑ i ∈ indices hm xy.2, (a i : ZMod q)) →
       E.output.weight (some xy) = 0) ∧
    (2:ℝ)/3 ≤ success E.output ∧
    E.WorkBound (((5*m+1:ℕ):ℝ)+(initWork m : ℝ)+
      4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*
        ((localWork m+PaperNoReadTarget.surcharge (queryScale m):ℕ):ℝ)) ∧
    E.SpaceBound (bitCap m + PaperNoReadTarget.surcharge (queryScale m)) (m+40*(m+1)+16) ∧
    (∀ z, (E.usage z).tableReads = 0) := by
  dsimp only
  let m := prefixLength q
  obtain ⟨hm,hqp,hpq⟩ := prefix_bounds (NeZero.pos q) hp
  let d := fun _ : Fin m => 2
  let hd : ∀ i, 1 ≤ d i := fun _ => by decide
  have pop : boxPopulation d = 2^m := BinaryResourceBounds.binary_population m
  have hP : 1 < boxPopulation d := by rw [pop]; exact lt_of_le_of_lt (NeZero.pos q) hqp
  let r := prefixRun q m a
  let w : Fin m → ZMod q := fun i => (r.data[i.val]! : ZMod q)
  let newRun := PaperNoReadModular.small d w hd hP
  let oldRun := NativeSmallBoxExecution.small d w hd 1 (by decide) hP (boxPopulation d)
  have hsound := original_modular n q a hp
  dsimp only at hsound
  have lift : newRun.output = oldRun.output := by
    unfold oldRun; rw [pop]; exact PaperNoReadModular.small_output d w hd hP
  have hvec := prefix_vector (q:=q) hm a
  have ho : oldRun.output = (NativeSmallBoxExecution.small d
      (fun i : Fin m => (a (embedIndex hm i) : ZMod q)) hd 1 (by decide) hP (boxPopulation d)).output := by
    unfold oldRun w r; rw [hvec]
  have hsize : r.data.size = m := reduce_size _ _ _ _
  have hwork : r.scalarOps = 5*m+1 := by unfold r prefixRun; rw [reduce_ops]; omega
  have bounds := PaperNoReadModular.small_resources d w hd hP pop hqp.le hpq
  change (∀ xy, _ → (withPrefix r newRun).output.weight (some xy) = 0) ∧
    (2:ℝ)/3 ≤ success (withPrefix r newRun).output ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro xy hb
    rw [withPrefix_output,lift,ho]
    exact hsound.1 xy hb
  · rw [withPrefix_output,lift,ho]; exact hsound.2.1
  · have he := withPrefix_work r newRun _ bounds.1
    rwa [hwork,←add_assoc] at he
  · have he := withPrefix_space r newRun _ _ bounds.2 (by omega)
    rwa [hsize,←Nat.add_assoc] at he
  · intro z
    change 0+(newRun.usage z).tableReads = 0
    rw [Nat.zero_add]; exact PaperNoReadModular.small_zero d w hd hP z

end PESS.PaperNoReadOriginal
