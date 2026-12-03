import Historical.IntegerCandidateRecovery

/-! Counted preparation of the entire fixed list consumed by the large branch.
The sorted weights and the visible plan are the outputs of input preprocessing. -/
namespace PESS.IntegerCandidateWork
open IntegerVisibleFamily IntegerHeadlineStructure CoreFamilyUniform IntegerKey IntegerPermutation

theorem tags_in_order {n : ℕ} (p : Plan (two n)) :
    (ClassicalCoreCandidates.tags p).value = visit p := by
  rw [ClassicalCoreCandidates.tags_value]
  cases p with
  | full => rfl
  | split i b => simp [IntegerCoreSchedule.tagList,visit,List.ofFn_eq_map]

def allWeights {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) : List (List ℕ) × ℕ :=
  let ts := ClassicalCoreCandidates.tags p
  let rs := ts.value.map (fun t => let c := prepare b p t; (c.natural,c.work))
  (rs.map Prod.fst, ts.cost+(rs.map Prod.snd).sum+3*rs.length+2)

theorem allWeights_values {n : ℕ} (a : Fin n → ℕ) :
    (allWeights (weights (sorted a) n) (visiblePlan a)).1 =
      (family a).map (fun c => List.ofFn c.weight) := by
  let p := visiblePlan a
  simp only [allWeights,tags_in_order,List.map_map,family]
  let f := fun t : Tag p => (prepare (weights (sorted a) n) p t).natural
  calc
    _ = (visit p).map f := rfl
    _ = (visit p).attach.map (fun z => f z.val) := by simp
    _ = _ := by
      apply List.map_congr_left
      intro z _
      exact prepare_values a p z.val ((visit_mem p z.val).mp z.property)

theorem allWeights_work {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) :
    (allWeights b p).2 ≤ 7*(n+1)+(n+1)*(41*(n+1)+4)+3*(n+1)+2 := by
  have bnd (ts : List (Tag p)) :
      (ts.map (fun t => (prepare b p t).work)).sum ≤ ts.length*(41*(n+1)+4) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have m := prepare_cost b p t
      rw [List.length_cons,Nat.add_one_mul]
      exact (Nat.add_le_add m ih).trans_eq (Nat.add_comm ..)
  have dims := visit_length p
  have cost := ClassicalCoreCandidates.tags_cost p
  have w := (bnd (visit p)).trans (Nat.mul_le_mul_right _ dims)
  simp only [allWeights,List.map_map,Function.comp_def,tags_in_order,List.length_map]
  omega

end PESS.IntegerCandidateWork
