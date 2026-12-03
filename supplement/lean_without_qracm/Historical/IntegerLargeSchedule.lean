import Analysis.IntegerVisibleFamily
import Historical.IntegerHeadlineMasks
import PESS.AlgorithmComposition
import Historical.IntegerHeadlineDense

/-! Sequentially try the visibly generated integer keys, stopping after the first
valid output. The dense algorithm is passed as a subroutine; the actual instance
of this composition is given in IntegerLargeRun. -/
namespace PESS.IntegerLargeSchedule
open IntegerVisibleFamily IntegerHeadlineBudget IntegerStructure IntegerKey IntegerPermutation
open DenseBin DenseAlgorithmLaw AlgorithmComposition
open scoped BigOperators

abbrev Pair (m : ℕ) := Finset (Fin m) × Finset (Fin m)
abbrev Solver := (n : ℕ) → (ws : List ℕ) → Law (Option (Pair ws.length))

def realCollision {n : ℕ} (a : Fin n → ℕ) (z : Pair n) : Prop :=
  z.1 ≠ z.2 ∧ value a z.1 = value a z.2

def originalIndex {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin (List.ofFn w).length)) : Finset (Fin n) :=
  s.map (finCongr (List.length_ofFn (f:=w))).toEmbedding

theorem originalIndex_spec {m : ℕ} (w : Fin m → ℕ) (z : Pair (List.ofFn w).length)
    (valid : realCollision (List.ofFn w).get z) :
    realCollision w (originalIndex w z.1, originalIndex w z.2) := by
  have h (s : Finset (Fin (List.ofFn w).length)) :
      value w (originalIndex w s) = value (List.ofFn w).get s := by
    simp [originalIndex, value, List.get_eq_getElem]
    rfl
  exact ⟨fun eq => valid.1 (Finset.map_injective _ eq), (h _).trans (valid.2.trans (h _).symm)⟩

noncomputable def arm (dense : Solver) {n : ℕ} (c : Candidate n) : Law (Option (Pair n)) :=
  push (dense n (List.ofFn c.weight)) (fun z =>
    (c.decode (originalIndex c.weight z.1), c.decode (originalIndex c.weight z.2)))

noncomputable def run (dense : Solver) {n : ℕ} (a : Fin n → ℕ) : Law (Option (Pair n)) :=
  schedule ((family a).map (arm dense))

theorem run_sound (dense : Solver)
    (good : ∀ n ws z, (dense n ws).weight (some z) ≠ 0 → realCollision ws.get z)
    {n : ℕ} (a : Fin n → ℕ) (z : Pair n) (hz : (run dense a).weight (some z) ≠ 0) :
    realCollision a z := by
  classical
  by_contra bad
  apply hz
  apply schedule_support _ (realCollision a) _ z bad
  intro law hlaw
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hlaw
  apply push_support _ _ (realCollision (List.ofFn c.weight).get)
  · intro y hy
    by_contra nz
    exact hy (good _ _ _ nz)
  · intro y hy
    obtain ⟨hne,hs⟩ := originalIndex_spec c.weight y hy
    exact (family_spec a c hc).2 _ _ hne hs

theorem run_success (dense : Solver)
    (wins : ∀ n ws,
      (2^ws.length)^2 ≤ 64^2*(2*n+1)^2*2^n*IntegerHeadlineDense.excess ws →
      (2^ws.length)^2*(2^budgetBits n)^2 ≤ 64^2*(2*n+1)^4*2^n*(IntegerHeadlineDense.excess ws)^2 →
      (2:ℝ)/3 ≤ success (dense n ws))
    {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (large : ((2^budgetBits n:ℕ):ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    (2:ℝ)/3 ≤ success (run dense a) := by
  obtain ⟨c,inside,one,two⟩ := family_dense a promise large
  have ex : IntegerHeadlineDense.excess (List.ofFn c.weight) = CarryCore.totalExcess (value c.weight) :=
    (IntegerHeadlineMasks.excess_ofFn c.weight).symm
  have w := wins n (List.ofFn c.weight) (by simpa only [List.length_ofFn,ex] using one)
    (by simpa only [List.length_ofFn,ex] using two)
  apply le_trans _ (schedule_success_member ((family a).map (arm dense)) (arm dense c) (List.mem_map_of_mem inside))
  rw [arm,push_success]
  exact w

end PESS.IntegerLargeSchedule
