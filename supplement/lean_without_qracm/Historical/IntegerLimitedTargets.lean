import Historical.ResidueFamilyDense

/-! Count a represented input at its canonical target only. The concrete
prime pools may contain small primes, so the padded target alphabet can
contain several representatives of the same congruence class. The guard
preserves the coverage event at the label used in the birthday proof. -/
namespace PESS.IntegerLimitedTargets

open PaperBirthday DenseBin
open scoped BigOperators

variable {W : Type}

def canonical (B : DensePlan W) (key : W → ℤ) : DensePlan W :=
  { B with decode := fun z v a => (B.decode z v a).bind fun x =>
      if B.label z (key x)=v then some x else none }

theorem decode_iff (B : DensePlan W) (key : W → ℤ) (z : B.Table)
    (v : B.Target) (a : B.Address) (x : W) :
    (canonical B key).decode z v a=some x ↔ B.decode z v a=some x ∧ B.label z (key x)=v := by
  change (Option.bind _ _) = _ ↔ _
  cases h : B.decode z v a with
  | none => simp
  | some w =>
    constructor
    · intro hit
      by_cases lab : B.label z (key w)=v
      · have eq : w=x := by simpa [lab] using hit
        subst x; exact ⟨rfl,lab⟩
      · simp [lab] at hit
    · rintro ⟨eq,lab⟩
      have eq' : w=x := Option.some.inj eq
      subst x; simp [lab]

theorem coverage (B : DensePlan W) (key : W → ℤ) (x : W) :
    (canonical B key).tableLaw.mass (fun z =>
      (canonical B key).early z≠none ∨
        ∃ a, (canonical B key).decode z ((canonical B key).label z (key x)) a=some x) =
    B.tableLaw.mass (fun z => B.early z≠none ∨ ∃ a, B.decode z (B.label z (key x)) a=some x) := by
  change B.tableLaw.mass (fun z : B.Table => B.early z≠none ∨
    ∃ a : B.Address, (canonical B key).decode z (B.label z (key x)) a=some x) = _
  simp only [decode_iff,and_true]

open Classical in
/-- All addresses returning one fixed input, summed over the padded targets,
belong to one bin. Its multiplicity is exactly that of the original
dictionary at the canonical target. -/
theorem per_word_count (B : DensePlan W) (key : W → ℤ) (z : B.Table) (x : W) :
    (∑ v : B.Target, (Finset.univ.filter (fun a : B.Address =>
      (canonical B key).decode z v a=some x)).card) =
      (Finset.univ.filter (fun a : B.Address => B.decode z (B.label z (key x)) a=some x)).card := by
  classical
  rw [Finset.sum_eq_single (B.label z (key x))]
  · simp [decode_iff]
  · intro v _ other
    simp [decode_iff,Ne.symm other]
  · simp

end PESS.IntegerLimitedTargets
