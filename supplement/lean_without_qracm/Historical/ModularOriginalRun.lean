import Historical.ModularBranchResult
import Historical.ModularOriginalMasks

/-! Push the actual combined finite experiment to two subsets of the
original ordered input. The public law includes its failure outcome. -/
namespace PESS.ModularOriginalRun
open scoped BigOperators
open DenseBin DenseAlgorithmLaw ModularOriginalMasks PaddedDense ModularBranchLaw

/-- Rounding the threshold on its logarithmic scale increases it by less than
a factor of two. All schedule parameters are computed from the chosen prefix. -/
def blockSize (m : ℕ) := 1439*m/2000
def radius (h : ℕ) := 11*h/100
def threshold (m : ℕ) := 2^((18*m+24)/25)

private theorem block_le (m : ℕ) : blockSize m ≤ m := by unfold blockSize; omega
private theorem radius_le (h : ℕ) : radius h ≤ h := by unfold radius; omega

abbrev OriginalPair (n : ℕ) := Finset (Fin n) × Finset (Fin n)

noncomputable section

private def maskRun (ws : List ℕ) (q : ℕ) [NeZero q] :=
  let h := blockSize ws.length
  let l := ws.take h
  let r := ws.drop h
  let d := fun i : Fin (h+1) => radius i.val
  ModularBranchResult.run l r q (radius h) h (radius h) (threshold ws.length)
    (by simp [l,List.length_take,Nat.min_eq_left (block_le ws.length),h,radius_le]) d
    (by
      intro i
      have j : i.val ≤ h := by omega
      have L : h ≤ (padded (l++r) q).length := by
        simp only [l,r,List.take_append_drop,padded_length]
        exact (block_le _).trans (Nat.le_add_right _ _)
      simp only [d,List.length_take,Nat.min_eq_left (j.trans L)]
      exact radius_le i.val)

private theorem maskRun_correct (ws : List ℕ) (q : ℕ) [NeZero q]
    (reduced : ∀a∈ws,a<q) (small : q<2^ws.length) :
    (2:ℝ)/3 ≤ success (maskRun ws q) ∧
      ∀ u, ¬originalSolution ws q (raw u) → (maskRun ws q).weight (some u)=0 := by
  let h := blockSize ws.length
  let l := ws.take h
  let r := ws.drop h
  let d := fun i : Fin (h+1) => radius i.val
  have lr : l++r=ws := List.take_append_drop ..
  have cap : h ≤ (padded (l++r) q).length := by
    rw [lr,padded_length]
    exact (block_le _).trans (Nat.le_add_right _ _)
  have vl (i : Fin (h+1)) : d i ≤ ((padded (l++r) q).take i.val).length := by
    have ii : i.val≤h := by omega
    simp only [List.length_take,Nat.min_eq_left (ii.trans cap)]
    exact radius_le _
  have lo : radius h≤l.length := by
    simp [l,List.length_take,Nat.min_eq_left (block_le ws.length),h,radius_le]
  have hi (i : Fin (h+1)) : d i≤radius h := by
    have ii := i.isLt
    dsimp [d,radius]; omega
  have H := ModularBranchResult.all_deficits l r q (radius h) h (radius h) (threshold ws.length)
    lo d vl (by rwa [lr]) (by rwa [lr]) cap hi (by unfold threshold; positivity)
  refine ⟨H.1,?_⟩
  intro u bad
  exact H.2 u (by simpa only [lr] using bad)

private def decode {n q : ℕ} [NeZero q] (hp : q<2^n) {xs : List ℕ} (u : Witness xs) : OriginalPair n :=
  let hm := (PaperModular.prefix_bounds (NeZero.pos q) hp).1
  (indexSet hm (raw u).1,indexSet hm (raw u).2)

/-- This is a marginal of the actual small-then-large experiment. The function
that pushes it forward simply converts the two returned masks into indices. -/
def run {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) : Law (Option (OriginalPair n)) :=
  AlgorithmComposition.push (maskRun (words q a) q) (decode hp)

private theorem run_correct_for {n q : ℕ} [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (good : OriginalPair n → Prop)
    (lift : ∀ (ab : PivotAccess.Mask × PivotAccess.Mask),originalSolution (words q a) q ab →
      let hm := (PaperModular.prefix_bounds (NeZero.pos q) hp).1
      good (indexSet hm ab.1,indexSet hm ab.2)) :
    (2:ℝ)/3 ≤ success (run q a hp) ∧ ∀ u, ¬good u → (run q a hp).weight (some u)=0 := by
  have hr := reduced_prefix a (NeZero.pos q) hp
  have h := maskRun_correct (words q a) q hr.2.2.2 hr.2.1
  refine ⟨?_,?_⟩
  · rw [run,AlgorithmComposition.push_success]; exact h.1
  · exact AlgorithmComposition.push_support (maskRun (words q a) q) (decode hp)
      (fun u => originalSolution (words q a) q (raw u)) good h.2 (fun u hu => lift (raw u) hu)

/-- Unconditional on the deficit, every signed promised list has at least
two-thirds success, and every invalid pair of original subsets has zero mass. -/
theorem signed_list (a : List ℤ) (q : ℕ) [NeZero q] (hp : q<2^a.length) :
    let E := run q a.get hp
    (2:ℝ)/3 ≤ success E ∧ ∀ u : OriginalPair a.length,
      ¬(u.1≠u.2 ∧ (∑ i∈u.1,(a.get i:ZMod q))=∑ i∈u.2,(a.get i:ZMod q)) →
      E.weight (some u)=0 :=
  run_correct_for a.get hp _ (signed_list_solution a q hp)

/-- The same law, now at q=1+sum a, returns two distinct original subsets
with equal integer sums on every nonnegative integer PESS input. -/
theorem integer_list (a : List ℕ) (hp : a.sum+1<2^a.length) :
    let E := run (a.sum+1) (fun i : Fin a.length => (a.get i:ℤ)) hp
    (2:ℝ)/3 ≤ success E ∧ ∀ u : OriginalPair a.length,
      ¬(u.1≠u.2 ∧ (∑ i∈u.1,a.get i)=∑ i∈u.2,a.get i) → E.weight (some u)=0 :=
  run_correct_for (fun i : Fin a.length => (a.get i:ℤ)) hp _ (integer_list_solution a hp)

end
end PESS.ModularOriginalRun
