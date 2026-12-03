module

public import PESS.IntegerAlgorithm

@[expose] public section

open scoped BigOperators

namespace PESS.BinarySubsetWitness

open PESS.CarryCore PESS.StabilityFourier PESS.StabilityProfile
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.AlgorithmComposition

variable {n : ℕ}

abbrev BinaryBox (n : ℕ) := DigitBox (fun _ : Fin n => 2)

def left (x y : BinaryBox n) : Finset (Fin n) := Finset.univ.filter (fun i => x.val i = 1 ∧ y.val i = 0)
def right (x y : BinaryBox n) : Finset (Fin n) := left y x

def extract (xy : BinaryBox n × BinaryBox n) : Finset (Fin n) × Finset (Fin n) :=
  (left xy.1 xy.2, right xy.1 xy.2)

theorem disjoint (x y : BinaryBox n) : Disjoint (left x y) (right x y) := by
  apply Finset.disjoint_left.mpr
  intro i hl hr
  have hx := (Finset.mem_filter.mp hl).2
  have hy := (Finset.mem_filter.mp hr).2
  omega

theorem sum_difference (a : Fin n → ℕ) (x y : BinaryBox n) :
    (∑i ∈ left x y, (a i : ℤ)) - (∑i ∈ right x y, (a i : ℤ)) =
      weightedSum (fun i => (a i : ℤ)) x.val - weightedSum (fun i => (a i : ℤ)) y.val := by
  simp only [left, right, Finset.sum_filter, weightedSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hx := x.property i
  have hy := y.property i
  change x.val i < 2 at hx
  change y.val i < 2 at hy
  have hx' : x.val i = 0 ∨ x.val i = 1 := by omega
  have hy' : y.val i = 0 ∨ y.val i = 1 := by omega
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> simp [hx', hy']

theorem sums_equal (a : Fin n → ℕ) (x y : BinaryBox n)
    (hkey : weightedSum (fun i => (a i : ℤ)) x.val = weightedSum (fun i => (a i : ℤ)) y.val) :
    (∑i ∈ left x y, a i) = ∑i ∈ right x y, a i := by
  have h := sum_difference a x y
  rw [hkey, sub_self] at h
  have heq := sub_eq_zero.mp h
  exact_mod_cast heq

theorem nonempty_either (x y : BinaryBox n) (hne : x ≠ y) :
    (left x y).Nonempty ∨ (right x y).Nonempty := by
  have hex : ∃i, x.val i ≠ y.val i := by
    by_contra hn
    push Not at hn
    exact hne (Subtype.ext (funext hn))
  obtain ⟨i, hi⟩ := hex
  have hx := x.property i
  have hy := y.property i
  change x.val i < 2 at hx
  change y.val i < 2 at hy
  have hc : (x.val i = 1 ∧ y.val i = 0) ∨ (y.val i = 1 ∧ x.val i = 0) := by omega
  rcases hc with hc | hc
  · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩

theorem sum_positive (a : Fin n → ℕ) (ha : ∀i, 0 < a i) (s : Finset (Fin n)) (hs : s.Nonempty) :
    0 < ∑i ∈ s, a i := by
  obtain ⟨i, hi⟩ := hs
  exact (ha i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi)

theorem witness_correct (a : Fin n → ℕ) (ha : ∀i, 0 < a i) (x y : BinaryBox n)
    (hne : x ≠ y)
    (hkey : weightedSum (fun i => (a i : ℤ)) x.val = weightedSum (fun i => (a i : ℤ)) y.val) :
    Disjoint (left x y) (right x y) ∧ (left x y).Nonempty ∧ (right x y).Nonempty ∧
      (∑i ∈ left x y, a i) = ∑i ∈ right x y, a i := by
  have heq := sums_equal a x y hkey
  have hpos : 0 < ∑i ∈ left x y, a i := by
    rcases nonempty_either x y hne with hl | hr
    · exact sum_positive a ha _ hl
    · rw [heq]; exact sum_positive a ha _ hr
  have hl : (left x y).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hpos
  have hr : (right x y).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [heq, he] at hpos
    simp at hpos
  exact ⟨disjoint x y, hl, hr, heq⟩

def Valid (a : Fin n → ℕ) (uv : Finset (Fin n) × Finset (Fin n)) : Prop :=
  Disjoint uv.1 uv.2 ∧ uv.1.Nonempty ∧ uv.2.Nonempty ∧ (∑i ∈ uv.1, a i) = ∑i ∈ uv.2, a i

theorem binary_promise (a : Fin n → ℕ) (hpess : (∑i, a i) + 1 < 2 ^ n) :
    boxSpan (fun _ : Fin n => 2) a + 1 < boxPopulation (fun _ : Fin n => 2) := by
  simpa [boxSpan, boxPopulation] using hpess

/-- Literal subset-valued PESS algorithm with common elements cancelled. -/
noncomputable def solverLaw (a : Fin n → ℕ) (ha : ∀i, 0 < a i)
    (hpess : (∑i, a i) + 1 < 2 ^ n) (S : ℕ) (hS : 1 ≤ S) :
    Law (Option (Finset (Fin n) × Finset (Fin n))) :=
  push (PESS.IntegerAlgorithm.solverLaw (fun _ => 2) a (fun _ => le_rfl) ha
    (binary_promise a hpess) S hS) extract

/-- Full functional endpoint in the usual PESS output format: two nonempty,
disjoint subsets with exactly equal natural-number sums. -/
theorem solverLaw_correct (a : Fin n → ℕ) (ha : ∀i, 0 < a i)
    (hpess : (∑i, a i) + 1 < 2 ^ n) (S : ℕ) (hS : 1 ≤ S) :
    (∀uv, ¬Valid a uv → (solverLaw a ha hpess S hS).weight (some uv) = 0) ∧
    (2 : ℝ) / 3 ≤ success (solverLaw a ha hpess S hS) := by
  have hc := PESS.IntegerAlgorithm.solverLaw_correct (fun _ => 2) a (fun _ => le_rfl) ha
    (binary_promise a hpess) S hS
  refine ⟨?_, ?_⟩
  · apply push_support _ _
      (fun z => z.1 ≠ z.2 ∧ PESS.IntegerCoreSchedule.originalKey (fun _ => 2) a z.1 =
        PESS.IntegerCoreSchedule.originalKey (fun _ => 2) a z.2)
      (Valid a) hc.1
    intro z hz
    exact witness_correct a ha z.1 z.2 hz.1 hz.2
  · rw [solverLaw, push_success]
    exact hc.2

end PESS.BinarySubsetWitness
