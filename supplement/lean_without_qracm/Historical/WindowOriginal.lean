import Historical.WindowModular

/-! The signed input theorem for the QRACM cube-root algorithm. The same
execution includes reduced-prefix materialization and charges the coherent
reads performed by both low- and high-excess subprograms. -/
namespace PESS.PaperWindowOriginal
open scoped BigOperators
open CarryCore StabilityProfile CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open PaperTradeoff PaperModular PaperWindowModular
set_option maxRecDepth 4000
set_option maxHeartbeats 1700000

private theorem weight_indices {n m q : ℕ} [NeZero q] (hm : m≤n) (a : Fin n → ℤ) (x : Mask m) :
    (weightedSum (fun i : Fin m => (prefixRun q m a).data[i.val]!) x.val:ZMod q) =
    ∑i ∈ indices hm x,(a i:ZMod q) := by
  rw [←ModularProductSolver.value_cast,show (fun i : Fin m => ((prefixRun q m a).data[i.val]! : ZMod q)) =
    (fun i : Fin m => (a (embedIndex hm i):ZMod q)) from prefix_vector hm a]
  unfold indices subset value
  rw [Finset.sum_map,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hv : x.val i<2 := x.property i
  by_cases h : x.val i=1
  · simp [h]
  · have h' : x.val i=0 := by omega
    simp [h']

def reduced {n : ℕ} (q m : ℕ) (a : Fin n → ℤ) (i : Fin m) := (prefixRun q m a).data[i.val]!

noncomputable def prepared (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (S : ℕ) (hS : 1≤S)
    (hM : S<2^(prefixLength q)) :=
  withPrefix (prefixRun q (prefixLength q) a) (PaperWindowModular.run (q:=q)
    (reduced q (prefixLength q) a) S hS hM)

/-- All table budgets below the padded population; the returned pair consists
of masks on original indices. The memory parameter counts coherent records. -/
theorem all_budgets (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (S : ℕ) (hS : 1≤S) (hM : S<2^(prefixLength q)) :
    let m := prefixLength q
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    let E := prepared n q a S hS hM
    (∀xy, ¬(indices hm xy.1 ≠ indices hm xy.2 ∧ (∑i ∈ indices hm xy.1,(a i:ZMod q)) =
      ∑i ∈ indices hm xy.2,(a i:ZMod q)) → E.output.weight (some xy)=0) ∧
    (2:ℝ)/3 ≤ success E.output ∧
    E.WorkBound ((polynomial m:ℝ)*((S:ℝ)+Real.sqrt ((2^m:ℕ)/(S:ℝ)))) ∧
    E.SpaceBound (bits m) (m+records m S) := by
  dsimp only
  let m := prefixLength q
  let hm := (prefix_bounds (NeZero.pos q) hp).1
  let a' := reduced q m a
  let r := prefixRun q m a
  let e := PaperWindowModular.run (q:=q) a' S hS hM
  have hq := (prefix_bounds (NeZero.pos q) hp).2.1
  have law := PaperWindowModular.correctness a' S hS hM hq
  have cost := PaperWindowModular.resources a' S hS hM hq.le
  have hrs : r.data.size = m := reduce_size _ _ _ _
  have hro : r.scalarOps = 5*m+1 := by unfold r prefixRun; rw [reduce_ops]; omega
  change (∀xy, _ → (withPrefix r e).output.weight (some xy)=0) ∧
    (2:ℝ)/3 ≤ success (withPrefix r e).output ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro xy bad
    rw [withPrefix_output]; apply law.1
    rintro ⟨hne,hkeys⟩; apply bad
    exact ⟨fun he => hne (subset_injective (Finset.map_injective _ he)),
      (weight_indices hm a xy.1).symm.trans (hkeys.trans (weight_indices hm a xy.2))⟩
  · rw [withPrefix_output]; exact law.2
  · apply Execution.workBound_mono _ (withPrefix_work r e _ cost.1)
    rw [hro]
    let T := Real.sqrt (((2^m:ℕ):ℝ)/(S:ℝ))
    have hSr : (1:ℝ) ≤ S := by exact_mod_cast hS
    have hT : 0 ≤ T := Real.sqrt_nonneg _
    have hscale : 1 ≤ (S:ℝ)+T := by linarith
    have hS' : (S:ℝ) ≤ S+T := by linarith
    have hT' : T ≤ (S:ℝ)+T := by linarith
    have widen (C : ℕ) : (C:ℝ) ≤ C*((S:ℝ)+T) := by simpa using mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg C)
    have h1 := widen (5*m+1)
    have h2 := mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg (PaperWindowSmall.setup m) : (0:ℝ) ≤ _)
    have h3 := mul_le_mul_of_nonneg_left hT' (Nat.cast_nonneg (PaperWindowSmall.searchTime m) : (0:ℝ) ≤ _)
    have h4 := widen (PaperWindowDense.setup m)
    change ((5*m+1:ℕ):ℝ) + ((PaperWindowSmall.setup m:ℝ)*S +
      (PaperWindowSmall.searchTime m:ℝ)*T +
      ((PaperWindowDense.setup m:ℝ)+(PaperWindowDense.time m:ℝ)*((S:ℝ)+T))) ≤
      (polynomial m:ℝ)*((S:ℝ)+T)
    unfold polynomial
    push_cast at h1 ⊢
    linarith
  · have hs := withPrefix_space r e _ _ cost.2 (by unfold records; omega)
    rwa [hrs] at hs

/-- One explicit cube-root QRACM endpoint, after the standard signed-word
prefix pass. No promise on the distribution or excess of the weights. -/
theorem cube_root (n q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    let m := prefixLength q
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    let S := budget m
    let E := prepared n q a S (budget_pos m) (budget_lt (by dsimp [m,prefixLength]; omega))
    (∀xy, ¬(indices hm xy.1 ≠ indices hm xy.2 ∧ (∑i ∈ indices hm xy.1,(a i:ZMod q)) =
      ∑i ∈ indices hm xy.2,(a i:ZMod q)) → E.output.weight (some xy)=0) ∧
    (2:ℝ)/3 ≤ success E.output ∧ E.WorkBound ((polynomial m:ℝ)*(6*(q:ℝ)^(1/3:ℝ))) ∧
    E.SpaceBound (bits m) (m+records m S) := by
  dsimp only
  let m := prefixLength q
  have ht : budget m < 2^m := budget_lt (by dsimp [m,prefixLength]; omega)
  have h := all_budgets n q a hp (budget m) (budget_pos m) ht
  exact ⟨h.1,h.2.1,Execution.workBound_mono _ h.2.2.1
    (mul_le_mul_of_nonneg_left (budget_scale (prefix_bounds (NeZero.pos q) hp).2.2) (Nat.cast_nonneg _)),h.2.2.2⟩

end PESS.PaperWindowOriginal
