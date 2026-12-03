module

public import PESS.PrimeHash
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Deterministic extraction of a dyadic multiplicity tier. -/
namespace PESS.PaperBirthday

open scoped BigOperators

variable {V : Type*} [Fintype V]

def tier (f : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun v => 2 ≤ f v ∧ (f v).log2 = j)

theorem tier_bounds {f : V → ℕ} {j : ℕ} {v : V} (h : v ∈ tier f j) :
    2 ≤ 2^j ∧ 2^j ≤ f v ∧ f v < 2*2^j := by
  obtain ⟨hv, he⟩ := (Finset.mem_filter.mp h).2
  subst j
  have hpos : f v ≠ 0 := by omega
  have hlog : 1 ≤ (f v).log2 := (Nat.le_log2 hpos).2 (by simpa using hv)
  refine ⟨?_,Nat.log2_self_le hpos,?_⟩
  · exact (Nat.one_lt_two_pow (by omega : (f v).log2 ≠ 0))
  · simpa [pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := f v))

/-- If all fibers have size at most 2ⁿ, one actual nonempty tier has
m distinct values at a common dyadic scale b≥2 with F ≤ 2(n+1)mb. -/
theorem dyadic_tier (f : V → ℕ) (n : ℕ) (hf : ∀ v, f v ≤ 2^n)
    (hF : 0 < ExcessProfile.excess f) :
    ∃ j : Fin (n+1), (tier f j).Nonempty ∧ 2 ≤ 2^(j:ℕ) ∧
      ExcessProfile.excess f ≤ 2*(n+1)*(tier f j).card*2^(j:ℕ) := by
  classical
  let g : Fin (n+1) → ℕ := fun j => (tier f j).card * 2^(j:ℕ)
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1))) g
    Finset.univ_nonempty
  have hid (j : Fin (n+1)) : g j =
      ∑ v : V, if v ∈ tier f j then 2^(j:ℕ) else 0 := by
    simp [g]
  have hone (v : V) : f v - 1 ≤ 2*(∑ j : Fin (n+1),
      if v ∈ tier f j then 2^(j:ℕ) else 0) := by
    by_cases h : 2 ≤ f v
    · have hn : f v ≠ 0 := by omega
      have hlog : (f v).log2 < n+1 := (Nat.log2_lt hn).2
        ((hf v).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)))
      let j : Fin (n+1) := ⟨(f v).log2,hlog⟩
      have mem : v ∈ tier f j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,rfl⟩
      have term := Finset.single_le_sum (f := fun j : Fin (n+1) =>
        if v ∈ tier f j then 2^(j:ℕ) else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [mem, ↓reduceIte] at term
      have hupper := (tier_bounds mem).2.2
      omega
    · omega
  have hsum : ExcessProfile.excess f ≤ 2 * ∑ l, g l := by
    unfold ExcessProfile.excess
    calc
      _ ≤ _ := Finset.sum_le_sum (fun v _ => hone v)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [hid]
  have hb : ExcessProfile.excess f ≤ 2*(n+1)*(tier f j).card*2^(j:ℕ) := calc
    _ ≤ 2*∑ l, g l := hsum
    _ ≤ 2*∑ _l : Fin (n+1), g j := Nat.mul_le_mul_left 2
      (Finset.sum_le_sum (fun l hl => hmax l hl))
    _ = _ := by simp [g]; ring
  have hne : (tier f j).Nonempty := by
    by_contra! h
    simp [h] at hb
    omega
  obtain ⟨v,hv⟩ := hne
  exact ⟨j,⟨v,hv⟩,(tier_bounds hv).1,hb⟩

end PESS.PaperBirthday
