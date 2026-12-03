import Historical.ModularNative

/-! Signed-input prefix preparation in a scalar word RAM. A reader fetches
one signed input word by its index. Euclidean remainder by the given positive
modulus is one scalar operation. Each loop iteration charges a fetch, a
remainder, an array write, and a loop update. Reserving `m` cells is charged
`m+1` units. These charges do not bound the bit complexity of reading or
dividing arbitrary-length signed integers. The compiled quantum ledger begins
after these input operations. -/
namespace PESS.PaperModular
open scoped BigOperators
open CarryCore KernelDomain StabilityProfile CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open PaperTradeoff PESSProof.Historical.ModularCost

structure PrefixRun where
  data : Array ℤ
  scalarOps : ℕ
  deriving Repr

/-- Fill the reserved array by increasing original input index. -/
def reduceRun (q capacity : ℕ) (read : ℕ → ℤ) : ℕ → PrefixRun
  | 0 => ⟨Array.emptyWithCapacity capacity,capacity+1⟩
  | k+1 => let prev := reduceRun q capacity read k
           ⟨prev.data.push (read k % (q:ℤ)),prev.scalarOps+4⟩

theorem reduce_size (q cap : ℕ) (rd : ℕ → ℤ) (k : ℕ) : (reduceRun q cap rd k).data.size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reduceRun,ih]

theorem reduce_ops (q cap : ℕ) (rd : ℕ → ℤ) (k : ℕ) :
    (reduceRun q cap rd k).scalarOps = cap+1+4*k := by
  induction k with
  | zero => simp [reduceRun]
  | succ k ih => simp [reduceRun,ih]; omega

theorem reduce_get (q cap : ℕ) (rd : ℕ → ℤ) (k i : ℕ) (hi : i < k) :
    (reduceRun q cap rd k).data[i]! = rd i % (q:ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hs := reduce_size q cap rd k
    rw [getElem!_pos _ _ (by rw [reduce_size]; exact hi)]
    simp only [reduceRun,Array.getElem_push]
    split
    next h =>
      rw [← getElem!_pos (reduceRun q cap rd k).data i h]; exact ih (by omega)
    next h => congr 2; omega

def signedReader {n : ℕ} (a : Fin n → ℤ) (i : ℕ) : ℤ := if h : i<n then a ⟨i,h⟩ else 0

def prefixRun {n : ℕ} (q m : ℕ) (a : Fin n → ℤ) := reduceRun q m (signedReader a) m

/-- Every prepared word is a canonical nonnegative Euclidean remainder. -/
theorem prefix_record {n m q : ℕ} (hq : 0 < q) (hm : m ≤ n) (a : Fin n → ℤ) (i : Fin m) :
    let z := (prefixRun q m a).data[i.val]!
    0 ≤ z ∧ z < (q : ℤ) ∧ z = a (embedIndex hm i) % (q:ℤ) := by
  dsimp only [prefixRun]
  rw [reduce_get _ _ _ _ _ i.isLt]
  have hl : i.val<n := lt_of_lt_of_le i.isLt hm
  simp only [signedReader,hl,↓reduceDIte]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),rfl⟩

/-- The native weights read from the materialized prefix are exactly the
weights in `original_modular_native`. -/
theorem prefix_vector {n m q : ℕ} [NeZero q] (hm : m ≤ n) (a : Fin n → ℤ) :
    (fun i : Fin m => ((prefixRun q m a).data[i.val]! : ZMod q)) =
    (fun i : Fin m => (a (embedIndex hm i) : ZMod q)) := by
  funext i
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
  rw [(prefix_record (NeZero.pos q) hm a i).2.2,Int.emod_emod]

/-- The records remain available throughout the native execution. -/
noncomputable def withPrefix {X : Type} [Fintype X] (r : PrefixRun) (e : Execution X) : Execution X :=
  (e.retain r.data.size).prepend [] {classicalOps := r.scalarOps,retainedRecords := r.data.size+6}

@[simp] theorem withPrefix_output {X : Type} [Fintype X] [DecidableEq X]
    (r : PrefixRun) (e : Execution X) : (withPrefix r e).output = e.output := by
  rw [withPrefix,Execution.prepend_output,Execution.retain_output]

theorem withPrefix_work {X : Type} [Fintype X] (r : PrefixRun) (e : Execution X) (b : ℝ)
    (hb : e.WorkBound b) : (withPrefix r e).WorkBound ((r.scalarOps : ℝ)+b) := by
  have hh : (e.retain r.data.size).WorkBound b := by
    intro h; change ((e.usage h |>.retain r.data.size).work : ℝ) ≤ b
    rw [Usage.work_retain]; exact hb h
  exact Execution.prepend_workBound _ [] _ b hh

theorem withPrefix_space {X : Type} [Fintype X] (r : PrefixRun) (e : Execution X) (b s : ℕ)
    (hs : e.SpaceBound b s) (h6 : 6 ≤ s) :
    (withPrefix r e).SpaceBound b (r.data.size+s) := by
  apply Execution.prepend_space
  · exact Execution.retain_space e _ b s hs
  · exact ⟨Nat.zero_le _,by change r.data.size+6 ≤ r.data.size+s; omega⟩

/-- Original signed-input modular endpoint including the input-prefix scalar
pass. `E` is driven by the prepared array, not by an unreduced input oracle. -/
theorem prepared_original_modular (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q < 2^n) :
    let m := prefixLength q
    let hm := (prefix_bounds (Nat.pos_of_ne_zero (NeZero.ne q)) hp).1
    let d := fun _ : Fin m => 2
    let hd : ∀ i, 1 ≤ d i := fun _ => by decide
    let pop := boxPopulation d
    let hP : 1 < pop := by
      rw [show pop = 2^m from BinaryResourceBounds.binary_population m]
      exact lt_of_le_of_lt (show 1 ≤ q from NeZero.pos q) (prefix_bounds (NeZero.pos q) hp).2.1
    let r := prefixRun q m a
    let w : Fin m → ZMod q := fun i => (r.data[i.val]! : ZMod q)
    let E := withPrefix r (NativeSmallBoxExecution.small d w hd 1 (by decide) hP pop)
    (∀ xy, ¬ (indices hm xy.1 ≠ indices hm xy.2 ∧
       (∑ i ∈ indices hm xy.1, (a i : ZMod q)) = ∑ i ∈ indices hm xy.2, (a i : ZMod q)) →
       E.output.weight (some xy) = 0) ∧ (2:ℝ)/3 ≤ success E.output ∧
    E.WorkBound (((5*m+1:ℕ):ℝ)+(initWork m : ℝ)+
      4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*(localWork m)) ∧
    E.SpaceBound (bitCap m) (m+40*(m+1)+16) := by
  dsimp only
  let m := prefixLength q
  let hm := (prefix_bounds (NeZero.pos q) hp).1
  let r := prefixRun q m a
  have hvec := prefix_vector (q:=q) hm a
  have hsize : r.data.size = m := reduce_size _ _ _ _
  have hwork : r.scalarOps = 5*m+1 := by unfold r prefixRun; rw [reduce_ops]; omega
  let d := fun _ : Fin m => 2
  let hd : ∀ i, 1 ≤ d i := fun _ => by decide
  have hP : 1 < boxPopulation d := (BinaryResourceBounds.binary_population m) ▸
    lt_of_le_of_lt (show 1 ≤ q from NeZero.pos q) (prefix_bounds (NeZero.pos q) hp).2.1
  let w : Fin m → ZMod q := fun i => (a (embedIndex hm i) : ZMod q)
  let E := NativeSmallBoxExecution.small d w hd 1 (by decide) hP (boxPopulation d)
  have prior := original_modular_native n q a hp
  dsimp only at prior
  rw [hvec]
  change (∀ xy, _ → (withPrefix r E).output.weight (some xy) = 0) ∧
    (2:ℝ)/3 ≤ success (withPrefix r E).output ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [withPrefix_output] using prior.1
  · simpa only [withPrefix_output] using prior.2.1
  · have hw := withPrefix_work r E _ prior.2.2.2.2.1
    rwa [hwork,←add_assoc] at hw
  · have hs := withPrefix_space r E _ _ prior.2.2.2.2.2.1 (by omega)
    rwa [hsize,←Nat.add_assoc] at hs

end PESS.PaperModular
