import Historical.Tradeoff
import PESS.NativeSmallBoxExecution

/-! Modular correctness on the original signed input, a cap on the chosen
table, and the primitive iterations for the actual finite-precision schedule. -/
namespace PESS.PaperModular

open scoped BigOperators
open CarryCore KernelDomain StabilityProfile CompactBoxSplit
open DenseBin DenseAlgorithmLaw HybridExecution PaperTradeoff

def prefixLength (q : ℕ) := q.log2 + 1

theorem prefix_bounds {q n : ℕ} (hq : 0 < q) (hp : q < 2^n) :
    prefixLength q ≤ n ∧ q < 2^(prefixLength q) ∧ 2^(prefixLength q) ≤ 2*q := by
  refine ⟨(Nat.log2_lt (by omega)).2 hp, Nat.lt_log2_self, ?_⟩
  unfold prefixLength
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))

def embedIndex {m n : ℕ} (hm : m ≤ n) : Fin m ↪ Fin n :=
  ⟨Fin.castLE hm, fun _ _ h => Fin.ext (congrArg (fun j : Fin n => j.val) h)⟩

def indices {m n : ℕ} (hm : m ≤ n) (x : Mask m) := (subset x).map (embedIndex hm)

private theorem indices_inj {m n : ℕ} (hm : m ≤ n) : Function.Injective (indices hm) := by
  intro x y h
  apply subset_injective
  exact Finset.map_injective _ h

private theorem value_eq {m n q : ℕ} [NeZero q] (hm : m ≤ n) (a : Fin n → ℤ)
    (x : Mask m) :
    value (fun i => (a ((embedIndex hm) i) : ZMod q)) x.val =
      ∑ i ∈ indices hm x, (a i : ZMod q) := by
  unfold indices subset value
  rw [Finset.sum_map, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hx : x.val i < 2 := x.property i
  by_cases h : x.val i = 1
  · simp [h]
  · have hz : x.val i = 0 := by omega
    simp [hz]

theorem original_modular (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q < 2^n) :
    let m := prefixLength q
    let hm := (prefix_bounds (Nat.pos_of_ne_zero (NeZero.ne q)) hp).1
    let d := fun _ : Fin m => 2
    let w : Fin m → ZMod q := fun i => (a ((embedIndex hm) i) : ZMod q)
    let hd : ∀ i, 1 ≤ d i := fun _ => by decide
    let pop := boxPopulation d
    let hP : 1 < pop := by
      rw [show pop = 2^m from BinaryResourceBounds.binary_population m]
      exact Nat.lt_of_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
        (prefix_bounds (Nat.pos_of_ne_zero (NeZero.ne q)) hp).2.1
    let E := NativeSmallBoxExecution.small d w hd 1 (by decide) hP pop
    (∀ xy, ¬ (indices hm xy.1 ≠ indices hm xy.2 ∧
       (∑ i ∈ indices hm xy.1, (a i : ZMod q)) = ∑ i ∈ indices hm xy.2, (a i : ZMod q)) →
       E.output.weight (some xy) = 0) ∧
    (2:ℝ)/3 ≤ success E.output ∧
    (NativeCompactCost.chosenTable d w hd 1 (by decide) hP).data.size ≤ 1 ∧
    E.WorkBound (NativeSmallBoxExecution.workBudget d w hd 1 (by decide) hP pop : ℝ) ∧
    (QuantumNumericBoxSchedule.iterationBudget d hd 1 (by decide) hP : ℝ)
      ≤ 524288 * ((m+2:ℕ):ℝ) * Real.sqrt q := by
  dsimp only
  set m := prefixLength q
  let d := fun _ : Fin m => 2
  have hq0 := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨hm,hqP,hPq⟩ := prefix_bounds hq0 hp
  have pop : boxPopulation d = 2^m := BinaryResourceBounds.binary_population m
  have hqP' : q < boxPopulation d := by rw [pop]; exact hqP
  have hP : 1 < boxPopulation d := by omega
  let hd : ∀ i, 1 ≤ d i := fun _ => by decide
  let w : Fin m → ZMod q := fun i => (a ((embedIndex hm) i) : ZMod q)
  have out := (NativeSmallBoxExecution.small_output d w hd 1 (by decide) hP (boxPopulation d)).trans
    (NativeCompactSchedule.smallLaw_correct d w hd 1 (by decide) hP (boxPopulation d))
  refine ⟨?_, ?_, NativeCompactCost.chosenTable_size d w hd 1 (by decide) hP,
    NativeSmallBoxExecution.small_workBound d w hd 1 (by decide) hP _, ?_⟩
  · intro xy bad
    rw [out]
    apply QuantumNumericBoxSchedule.smallLaw_support
    rintro ⟨hne,heq⟩
    apply bad
    exact ⟨fun h => hne (indices_inj hm h), (value_eq hm a xy.1).symm.trans
      (heq.trans (value_eq hm a xy.2))⟩
  · rw [out]
    apply QuantumNumericBoxSchedule.smallLaw_success _ _ _ _ _ _ _ hqP'
    simpa only [digitBox_card] using QuantumUniformSolver.excess_le_population
      (fun x : DigitBox d => value w x.val)
  · have hiter := QuantumNumericBoxSchedule.iterationBudget_bound d hd 1 (by decide) hP
    have hv : ModularBoxSchedule.threshold (boxPopulation d) 1 = 2^m := by
      simp [ModularBoxSchedule.threshold, pop]
    rw [hv, Nat.log2_two_pow, Nat.cast_one, div_one] at hiter
    have hs : Real.sqrt (boxPopulation d) ≤ 2*Real.sqrt q := by
      have hn : (boxPopulation d : ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast (pop ▸ hPq)
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (boxPopulation d)),
        Real.sq_sqrt (Nat.cast_nonneg q), Real.sqrt_nonneg q, Real.sqrt_nonneg (boxPopulation d)]
    apply hiter.trans
    calc
      _ ≤ 262144 * ((m+2:ℕ):ℝ) * (2 * Real.sqrt q) := by gcongr
      _ = _ := by ring

end PESS.PaperModular
