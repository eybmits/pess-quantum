import Historical.Modular
import Historical.ModularCost

/-! One original-input endpoint for modular PESS in the archived native
execution ledger. The descriptor bound counts records of the actual marker
program and does not itself compile a table operation into elementary gates. -/
namespace PESS.PaperModular

open scoped BigOperators
open CarryCore KernelDomain StabilityProfile CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open PaperTradeoff PESSProof.Historical.ModularCost

/-- With table budget one, every concrete witness-marker program captures at
most three literal record references, even when it excludes the previous hit. -/
theorem marker_captured_le_three {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (w : Fin m → ZMod q)
    (hd : ∀ i, 1 ≤ d i) (hP : 1 < boxPopulation d) (target : ZMod q) (exclude : Option ℕ) :
    let c := choose d hd 1 (by decide) hP
    let tab := NativeCompactCost.chosenTable d w hd 1 (by decide) hP
    (CompactWordPredicate.code d w c.index c.lowSize tab target exclude).code.capturedRecords ≤ 3 := by
  dsimp only
  rw [CompactWordPredicateResources.code_records]
  let tab := NativeCompactCost.chosenTable d w hd 1 (by decide) hP
  have hN : tab.data.size ≤ 1 := NativeCompactCost.chosenTable_size d w hd 1 (by decide) hP
  have hL := CoreResourceExecution.log2_le_of_le_power tab.data.size 0 (by simpa using hN)
  change tab.data.size * (tab.data.size.log2 + 2) + 1 ≤ 3
  rw [show tab.data.size.log2=0 by omega]; omega

/-- Soundness and success on the original signed weights, the actual table
and marker caps, and polynomial-times-square-root native work on the very
same execution. The modulus one case is included. -/
theorem original_modular_native (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q < 2^n) :
    let m := prefixLength q
    let hm := (prefix_bounds (Nat.pos_of_ne_zero (NeZero.ne q)) hp).1
    let d := fun _ : Fin m => 2
    let w : Fin m → ZMod q := fun i => (a ((embedIndex hm) i) : ZMod q)
    let hd : ∀ i, 1 ≤ d i := fun _ => by decide
    let pop := boxPopulation d
    let hP : 1 < pop := by
      rw [show pop = 2^m from BinaryResourceBounds.binary_population m]
      exact lt_of_le_of_lt (show 1 ≤ q from Nat.pos_of_ne_zero (NeZero.ne q))
        (prefix_bounds (Nat.pos_of_ne_zero (NeZero.ne q)) hp).2.1
    let E := NativeSmallBoxExecution.small d w hd 1 (by decide) hP pop
    let c := choose d hd 1 (by decide) hP
    let tab := NativeCompactCost.chosenTable d w hd 1 (by decide) hP
    (∀ xy, ¬ (indices hm xy.1 ≠ indices hm xy.2 ∧
       (∑ i ∈ indices hm xy.1, (a i : ZMod q)) = ∑ i ∈ indices hm xy.2, (a i : ZMod q)) →
       E.output.weight (some xy) = 0) ∧
    (2:ℝ)/3 ≤ success E.output ∧ tab.data.size ≤ 1 ∧
    (∀ target exclude, (CompactWordPredicate.code d w c.index c.lowSize tab target exclude).code.capturedRecords ≤ 3) ∧
    E.WorkBound ((initWork m : ℝ)+4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*(localWork m)) ∧
    E.SpaceBound (bitCap m) (40*(m+1)+16) ∧
    (QuantumNumericBoxSchedule.iterationBudget d hd 1 (by decide) hP : ℝ)
      ≤ 524288 * ((m+2:ℕ):ℝ) * Real.sqrt q := by
  dsimp only
  let m := prefixLength q
  let d := fun _ : Fin m => 2
  have hq0 := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨hm,hqP,hPq⟩ := prefix_bounds hq0 hp
  have pop : boxPopulation d = 2^m := BinaryResourceBounds.binary_population m
  have hP : 1 < boxPopulation d := by rw [pop]; exact lt_of_le_of_lt (show 1 ≤ q from hq0) hqP
  let hd : ∀ i, 1 ≤ d i := fun _ => by decide
  let w : Fin m → ZMod q := fun i => (a ((embedIndex hm) i) : ZMod q)
  have prior := original_modular n q a hp
  dsimp only at prior
  refine ⟨prior.1,prior.2.1,prior.2.2.1,marker_captured_le_three d w hd hP,?_,?_,prior.2.2.2.2⟩
  · change (NativeSmallBoxExecution.small d w hd 1 _ hP (boxPopulation d)).WorkBound _
    rw [pop]; exact modular_work d w hd pop hqP.le hPq hP
  · change (NativeSmallBoxExecution.small d w hd 1 _ hP (boxPopulation d)).SpaceBound _ _
    rw [pop]; exact modular_space d w hd pop hqP.le hP

end PESS.PaperModular
