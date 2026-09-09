import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega

/-!
# Exact witness verification

The executable filter below never reports an incorrect equal-sum pair.
Common elements can be cancelled, and positive original weights imply two
nonempty disjoint sets. These facts do not assert that a fast search procedure
produces a candidate, or bound the gate cost of implementing this filter.
-/

namespace PESS.WitnessVerification

abbrev Pair (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def Valid {n : ℕ} (w : Fin n → ℤ) (p : Pair n) : Prop :=
  p.1 ≠ p.2 ∧ ∑ i ∈ p.1, w i = ∑ i ∈ p.2, w i

instance {n : ℕ} (w : Fin n → ℤ) (p : Pair n) : Decidable (Valid w p) :=
  inferInstanceAs (Decidable (_ ∧ _))

def verify {n : ℕ} (w : Fin n → ℤ) (p : Pair n) : Option (Pair n) :=
  if Valid w p then some p else none

theorem verify_sound {n : ℕ} (w : Fin n → ℤ) (p q : Pair n)
    (h : verify w p = some q) : Valid w q := by
  unfold verify at h
  split_ifs at h with hp
  · have he : p = q := Option.some.inj h
    simpa only [← he] using hp

theorem verify_complete {n : ℕ} (w : Fin n → ℤ) (p : Pair n)
    (h : Valid w p) : verify w p = some p := by
  simp [verify, h]

def cancel {n : ℕ} (p : Pair n) : Pair n := (p.1 \ p.2, p.2 \ p.1)

theorem cancel_disjoint {n : ℕ} (p : Pair n) :
    Disjoint (cancel p).1 (cancel p).2 := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1

theorem cancel_preserves_difference {n : ℕ} (w : Fin n → ℤ) (p : Pair n) :
    (∑ i ∈ (cancel p).1, w i) - ∑ i ∈ (cancel p).2, w i =
      (∑ i ∈ p.1, w i) - ∑ i ∈ p.2, w i := by
  have hA := Finset.sum_sdiff (Finset.inter_subset_left : p.1 ∩ p.2 ⊆ p.1) (f := w)
  have hB := Finset.sum_sdiff (Finset.inter_subset_right : p.1 ∩ p.2 ⊆ p.2) (f := w)
  simp only [Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right] at hA hB
  simp only [cancel]
  omega

theorem cancel_preserves_equality {n : ℕ} (w : Fin n → ℤ) (p : Pair n)
    (h : ∑ i ∈ p.1, w i = ∑ i ∈ p.2, w i) :
    ∑ i ∈ (cancel p).1, w i = ∑ i ∈ (cancel p).2, w i := by
  have := cancel_preserves_difference w p
  omega

theorem cancel_nontrivial {n : ℕ} (p : Pair n) (h : p.1 ≠ p.2) :
    (cancel p).1 ≠ (cancel p).2 := by
  intro he
  have hd := cancel_disjoint p
  rw [he] at hd
  have hb : p.2 \ p.1 = ∅ := disjoint_self.mp hd
  have ha : p.1 \ p.2 = ∅ := he.trans hb
  apply h
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp ha)
    (Finset.sdiff_eq_empty_iff_subset.mp hb)

theorem cancel_valid {n : ℕ} (w : Fin n → ℤ) (p : Pair n)
    (h : Valid w p) : Valid w (cancel p) :=
  ⟨cancel_nontrivial p h.1, cancel_preserves_equality w p h.2⟩

theorem positive_sum_zero_iff_empty {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ i, 0 < w i) (A : Finset (Fin n)) :
    (∑ i ∈ A, w i) = 0 ↔ A = ∅ := by
  constructor
  · intro hs
    by_contra hn
    have hpos : 0 < ∑ i ∈ A, w i :=
      Finset.sum_pos (fun i _ => hw i) (Finset.nonempty_iff_ne_empty.mpr hn)
    omega
  · intro he
    simp [he]

theorem valid_positive_nonempty {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ i, 0 < w i) (p : Pair n) (h : Valid w p) :
    p.1.Nonempty ∧ p.2.Nonempty := by
  have hA : p.1 ≠ ∅ := by
    intro he
    have hz : (∑ i ∈ p.2, w i) = 0 := by simpa [he] using h.2.symm
    exact h.1 (he.trans ((positive_sum_zero_iff_empty w hw p.2).mp hz).symm)
  have hB : p.2 ≠ ∅ := by
    intro he
    have hz : (∑ i ∈ p.1, w i) = 0 := by simpa [he] using h.2
    exact h.1 (((positive_sum_zero_iff_empty w hw p.1).mp hz).trans he.symm)
  exact ⟨Finset.nonempty_iff_ne_empty.mpr hA, Finset.nonempty_iff_ne_empty.mpr hB⟩

theorem verified_positive_witness {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ i, 0 < w i) (p q : Pair n) (h : verify w p = some q) :
    Valid w (cancel q) ∧ Disjoint (cancel q).1 (cancel q).2 ∧
      (cancel q).1.Nonempty ∧ (cancel q).2.Nonempty := by
  have hv := cancel_valid w q (verify_sound w p q h)
  exact ⟨hv, cancel_disjoint q, valid_positive_nonempty w hw (cancel q) hv⟩

end PESS.WitnessVerification
