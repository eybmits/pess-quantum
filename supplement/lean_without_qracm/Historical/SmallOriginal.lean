import Historical.SmallSchedule

/-! The complete bounded-deficit probability statement for original modular
masks. The deterministic short-relation and random lookup branches share
one explicit return type and one validity condition. -/
namespace PESS.SmallOriginal
open scoped BigOperators
open PivotAccess PaperSimpleSampler DenseBin DenseAlgorithmLaw ProbabilisticControl
open PESSProof.Dictionary

variable (ws os : List ℕ) (q d : ℕ) [NeZero q]
abbrev Tag := Unit ⊕ SmallSchedule.History ws q d

noncomputable def result (tag : Tag ws q d) : Option (MaskPair × MaskPair) :=
  match tag with
  | .inl _ => (balancedTest ws d).map (fun z => liftEarly os (pos z,neg z))
  | .inr h => afterSample ws os d (SmallSchedule.w ws d) (SmallSchedule.P ws d)
      (SmallSchedule.pr ws d) h.2 h.1

open Classical in
noncomputable def run (hd : d≤ws.length) (bound : ℕ) : Law (Option (Tag ws q d)) :=
  match balancedTest ws d with
  | some _ => pureLaw (some (Sum.inl ()))
  | none => mapLaw (SmallSchedule.run ws os q d hd (QuantumUniformSolver.guessSchedule bound)) (Option.map Sum.inr)

omit [NeZero q] in
private theorem interpreted (z : List Sign) (eq : balancedTest ws d=some z) :
    validPair ws os (residue q) (liftEarly os (pos z,neg z)) := by
  obtain ⟨hp,hn,ne,e⟩ := balancedTest_sound eq
  refine ⟨hp,by simp [liftEarly],hn,by simp [liftEarly],fun H => ne (congrArg Prod.fst H),?_⟩
  apply congrArg (residue q)
  change ((PESSProof.Integer.selectedSum ws (pos z):ℕ):ℤ)+_ = ((PESSProof.Integer.selectedSum ws (neg z):ℕ):ℤ)+_
  rw [e]
  rfl

theorem verified {hd : d≤ws.length} (bound : ℕ) (out : Tag ws q d)
    (nonzero : (run ws os q d hd bound).weight (some out)≠0) :
    ∃ xy,result ws os q d out=some xy ∧ validPair ws os (residue q) xy := by
  classical
  unfold run at nonzero
  split at nonzero
  next z H =>
    have e : (Sum.inl () : Tag ws q d)=out := by
      by_contra ne
      exact nonzero (by simp [pureLaw,ne])
    subst out
    exact ⟨_,by simp [result,H],interpreted ws os q d z H⟩
  next _ =>
    cases out with
    | inl a =>
      exact False.elim (nonzero (map_weight_zero _ _ _ (fun h => by cases h <;> simp)))
    | inr h =>
      change SmallSchedule.valid ws os q d h
      by_contra bad
      apply nonzero
      apply map_weight_zero_of_support
      intro prev he
      cases prev with
      | none => contradiction
      | some z =>
        have hz : z=h := by simpa using he
        subst z
        exact SmallSchedule.support ws os q d hd _ h bad

/-- Starting from one ordered list split into two blocks and a proposed
deficit threshold. The actual input and algorithm determine the sieve,
guess schedule, tables, and whether a short relation solves the input. -/
theorem small_deficit (hd : d≤ws.length) (bound : ℕ) (hq : q<2^(ws++os).length)
    (threshold : binaryExcess (residueWeights (q:=q) (ws++os)) ≤ bound) :
    let E := run ws os q d hd bound
    (2:ℝ)/3 ≤ success E ∧ ∀ h,E.weight (some h)≠0 →
      ∃ xy, result ws os q d h=some xy ∧ validPair ws os (residue q) xy := by
  classical
  refine ⟨?_, verified ws os q d bound⟩
  unfold run
  split
  · rw [success_expect,pure_expect]; norm_num
  · next H =>
    have law := (SmallSchedule.bounded ws os q d hd H hq bound threshold).1
    rw [success_expect,DenseAlgorithmLaw.map_expect]
    change (2:ℝ)/3 ≤ (SmallSchedule.run ws os q d hd (QuantumUniformSolver.guessSchedule bound)).expect _
    rw [show (fun o : Option (SmallSchedule.History ws q d) =>
      if (o.map (Sum.inr (α:=Unit))).isSome then (1:ℝ) else 0) =
      (fun o => if o.isSome then 1 else 0) by funext o; cases o <;> rfl,←success_expect]
    exact law
end PESS.SmallOriginal
