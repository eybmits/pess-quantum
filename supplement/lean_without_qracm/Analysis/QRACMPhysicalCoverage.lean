import Historical.WindowCappedTables

/-! Simultaneous raw coverage, before choosing a physical address order. -/
namespace PESS.QRACMPrepared
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape DenseAlgorithmSampling ModularBranchLaw
open WindowCappedHalves WindowCappedPivot WindowCappedTables WindowCappedCoverage PivotAccess PaperWindowValidated
noncomputable section
open Classical

private theorem pair_events {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : Law A) (q : Law B) (e : A → Prop) (f : B → Prop) :
    let pair := bindLaw p (fun a => mapLaw q (Prod.mk a))
    pair.mass (fun s => e s.1) = p.mass e ∧ pair.mass (fun s => f s.2) = q.mass f := by
  intro pair
  constructor
  · simp only [pair,Law.mass,Law.restricted,bind_expect,DenseAlgorithmLaw.map_expect]
    congr 1
    funext a
    by_cases h : e a <;> simp [h,Law.expect_const]
  · simp only [pair,Law.mass,Law.restricted,bind_expect,DenseAlgorithmLaw.map_expect]
    trans p.expect (fun _ => q.mass f)
    · congr 1
    · exact p.expect_const _

def bothCovered (l r : List ℕ) (dl dr q : ℕ) [NeZero q] {k : ℕ}
    (seeds : Tape (Seeds l r dl dr) k) : Prop :=
  Covered (key l q) (readAt (lread l r dl dr q) seeds) ∧
  Covered (key r q) (readAt (rread l r dl dr q) seeds)

theorem pivot_covers (l r : List ℕ) (dl dr q : ℕ) [NeZero q]
    (hl : dl≤l.length) (hr : dr≤r.length)
    (il : Function.Injective (key l q)) (ir : Function.Injective (key r q)) (n : ℕ) :
    1-((Fintype.card (Word l):ℝ)+Fintype.card (Word r))*(2/1001:ℝ)^(n+1) ≤
      (tapeLaw (pairLaw l r dl dr hl hr) (n+1)).mass (bothCovered l r dl dr q) := by
  let L (x : Word l) (s : Settings l dl) := ∃ i, WindowCappedPivot.raw l dl q s (key l q x) i=some x
  let R (x : Word r) (s : Settings r dr) := ∃ i, WindowCappedPivot.raw r dr q s (key r q x) i=some x
  let hit : Word l ⊕ Word r → Seeds l r dl dr → Prop :=
    Sum.elim (fun x s => L x s.1) (fun x s => R x s.2)
  have each (x) : 1-(2/1001:ℝ) ≤ (pairLaw l r dl dr hl hr).mass (hit x) := by
    cases x with
    | inl a =>
      apply le_trans (by norm_num : (1:ℝ)-2/1001≤999/1001)
      exact (marginal l dl q hl il a).trans_eq
        (pair_events (law l dl hl) (law r dr hr) (L a) (fun _ => True)).1.symm
    | inr a =>
      apply le_trans (by norm_num : (1:ℝ)-2/1001≤999/1001)
      exact (marginal r dr q hr ir a).trans_eq
        (pair_events (law l dl hl) (law r dr hr) (fun _ => True) (R a)).2.symm
  have H := all_words (pairLaw l r dl dr hl hr) hit (n+1) (2/1001) each
  rw [Fintype.card_sum,Nat.cast_add] at H
  apply H.trans (mass_mono _ _ _ ?_)
  intro s good
  constructor
  · intro x
    obtain ⟨i,j,h⟩ := good (Sum.inl x)
    exact ⟨(i,Sum.inl j),h⟩
  · intro x
    obtain ⟨i,j,h⟩ := good (Sum.inr x)
    exact ⟨(i,Sum.inr j),h⟩

end
end PESS.QRACMPrepared
