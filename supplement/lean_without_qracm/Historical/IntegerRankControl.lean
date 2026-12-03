import Historical.IntegerRankDraw

/-! Finite fair-bit draws, including adaptive choices of the upper bound.
Each deadline applies on every history. A timeout aborts the current run. -/
namespace PESS.IntegerRankControl
open IntegerRankDraw DenseBin DenseAlgorithmLaw DenseAlgorithmRejection PrimeHash
open scoped BigOperators

def narrow (m : ℕ) : Option (Rank m) → Option (Fin m)
  | none => none
  | some x => if h : x.val < m then some ⟨x.val,h⟩ else none

noncomputable def rankLaw (m t : ℕ) := mapLaw (draw m t) (narrow m)

private theorem narrow_iff {m : ℕ} (s : Option (Rank m)) (x : Fin m) :
    narrow m s = some x ↔ s = some (Fin.castLE (Nat.lt_size_self m).le x) := by
  cases s with
  | none => simp [narrow]
  | some y =>
    by_cases h : y.val<m
    · simp [narrow,h,Fin.ext_iff]
    · simp [narrow,h]
      exact fun eq => h (by rw [eq]; exact x.isLt)

theorem rank_weight (m t : ℕ) (hm : 0<m) (x : Fin m) :
    (rankLaw m t).weight (some x) = (1-(draw m t).weight none)/m := by
  let w := Fin.castLE (Nat.lt_size_self m).le x
  change (∑ s, (draw m t).weight s * (if narrow m s=some x then 1 else 0))=_
  rw [Finset.sum_eq_single (some w)]
  · rw [ite_eq_left ((narrow_iff _ _).mpr rfl),mul_one,per_rank _ _ hm, ite_eq_left (show accept m w from x.isLt)]
  · intro s _ h
    rw [ite_eq_right (fun e => h ((narrow_iff _ _).mp e)),mul_zero]
  · simp

/-- A leaf carries a bounded success probability for the remaining experiment.
Every internal node samples an integer in a range known at that point. -/
inductive Choice : ℕ → Type
  | stop (p : Set.Icc (0:ℝ) 1) : Choice 0
  | choose (last : ℕ) {d : ℕ} (next : Fin (last+1) → Choice d) : Choice (d+1)

noncomputable def ideal : {d : ℕ} → Choice d → ℝ
  | _, .stop p => p.val
  | _, .choose last next => (uniformLaw (Fin (last+1))).expect fun i => ideal (next i)

noncomputable def bounded (calls : ℕ) : {d : ℕ} → Choice d → ℝ
  | _, .stop p => p.val
  | _, .choose last next =>
    (rankLaw (last+1) (rejectionCap calls)).expect fun o =>
      match o with
      | none => 0
      | some i => bounded calls (next i)

private theorem step (last calls : ℕ) (f : Fin (last+1) → ℝ) :
    (rankLaw (last+1) (rejectionCap calls)).expect (fun o => match o with
      | none => 0 | some i => f i) =
      (1-(draw (last+1) (rejectionCap calls)).weight none)*(uniformLaw (Fin (last+1))).expect f := by
  simp only [Law.expect,Fintype.sum_option,mul_zero,zero_add,
    rank_weight _ _ (Nat.succ_pos last), uniformLaw,Fintype.card_fin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem bounded_unit (calls : ℕ) {d : ℕ} (tree : Choice d) :
    0 ≤ bounded calls tree ∧ bounded calls tree ≤ 1 := by
  induction tree with
  | stop p => exact p.property
  | choose last next ih =>
    let law := rankLaw (last+1) (rejectionCap calls)
    let F (o : Option (Fin (last+1))) : ℝ := match o with | none => 0 | some i => bounded calls (next i)
    rw [bounded]
    change 0 ≤ law.expect F ∧ law.expect F ≤ 1
    refine ⟨law.expect_nonneg ?_, (law.expect_mono (f:=F) (g:=fun _ => 1) ?_).trans_eq (law.expect_const 1)⟩
    · rintro (_|i)
      · exact le_rfl
      · exact (ih i).1
    · rintro (_|i)
      · exact zero_le_one
      · exact (ih i).2

/-- Uniform bound over all adapters of a given depth. The cardinality used
by each node can depend on every previous draw. -/
theorem deficiency (calls : ℕ) {d : ℕ} (tree : Choice d) :
    ideal tree - bounded calls tree ≤ (d:ℝ)/(32*(calls+1)) := by
  induction tree with
  | stop p => simp [ideal,bounded]
  | @choose last d next ih =>
    let L := uniformLaw (Fin (last+1))
    let err := (draw (last+1) (rejectionCap calls)).weight none
    have h := L.expect_mono (fun i => (sub_le_iff_le_add).mp (ih i))
    rw [L.expect_add,L.expect_const] at h
    have b : L.expect (fun i => bounded calls (next i)) ≤ 1 :=
      (L.expect_mono fun i => (bounded_unit calls (next i)).2).trans_eq (L.expect_const 1)
    have nonneg : 0≤err := (draw _ _).weight_nonneg none
    have small : err ≤ 1/(32*((calls:ℝ)+1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have e := timeout (last+1) calls (Nat.succ_pos _)
      dsimp [err]
      nlinarith only [e]
    change L.expect _ - _ ≤ _
    rw [bounded,step]
    change L.expect _ - (1-err)*L.expect _ ≤ _
    have le := mul_le_mul_of_nonneg_left b nonneg
    push_cast
    rw [add_div]
    linarith

theorem bounded_wins {d : ℕ} (tree : Choice d) (wins : (2:ℝ)/3 ≤ ideal tree) :
    (1:ℝ)/2 ≤ bounded d tree := by
  have h := deficiency d tree
  have small : (d:ℝ)/(32*((d:ℝ)+1)) ≤ 1/32 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith

end PESS.IntegerRankControl
