module

public import Historical.BirthdayBin

@[expose] public section

/-! Pair collisions of two independent prime moduli and the subsequent
independent padded residue. The padding keeps the label domain fixed when
the chosen primes vary. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin PrimeHash DenseAlgorithmSampling

noncomputable section

theorem uniform_pair_mass {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (p : A → Prop) (q : B → Prop) :
    (uniformLaw (A × B)).mass (fun t => p t.1 ∧ q t.2) =
    (uniformLaw A).mass p * (uniformLaw B).mass q := by
  classical
  let s := Finset.univ.filter p
  let t := Finset.univ.filter q
  have hs : (fun a => a ∈ s) = p := by funext a; simp [s]
  have ht : (fun b => b ∈ t) = q := by funext b; simp [t]
  have hst : (fun ab : A × B => ab ∈ s ×ˢ t) = (fun ab => p ab.1 ∧ q ab.2) := by
    funext ab; simp [s,t]
  rw [← hst, ← hs, ← ht, freq_mass, freq_mass, freq_mass, freq_prod]

/-- Pair collision probability for the actual product modulus. Independent
prime choices give a product of two inverse prime-list sizes. Equal primes
would cause no problem for this upper bound. -/
theorem double_prime_collision (P R : Finset ℕ) [Nonempty P] [Nonempty R]
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, r.Prime)
    {u v : ℤ} (hne : u ≠ v) {L : ℕ} (hL : (v-u).natAbs < 2^L) :
    (uniformLaw (P × R)).mass (fun pr =>
      u % ((pr.1.val*pr.2.val : ℕ) : ℤ) = v % ((pr.1.val*pr.2.val : ℕ) : ℤ)) ≤
      ((L:ℝ) / P.card) * ((L:ℝ) / R.card) := by
  classical
  calc
    _ ≤ (uniformLaw (P × R)).mass (fun pr =>
        u%(pr.1.val:ℤ) = v%(pr.1.val:ℤ) ∧ u%(pr.2.val:ℤ) = v%(pr.2.val:ℤ)) := by
      apply mass_mono
      intro pr h
      have hprod := equal_remainders_iff.mp h
      exact ⟨equal_remainders_iff.mpr (dvd_trans (Nat.dvd_mul_right _ _) hprod),
             equal_remainders_iff.mpr (dvd_trans (Nat.dvd_mul_left _ _) hprod)⟩
    _ = _ := uniform_pair_mass (fun r : P => u%(r.val:ℤ) = v%(r.val:ℤ))
      (fun r : R => u%(r.val:ℤ) = v%(r.val:ℤ))
    _ ≤ _ := mul_le_mul (prime_collision_mass_le P hp hne hL) (prime_collision_mass_le R hr hne hL)
      ((uniformLaw R).mass_nonneg _) (by positivity)

variable {Ω T : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [DecidableEq T]

theorem label_mass (p : Law Ω) (eligible : Ω → Prop) (label : Ω → T) :
    (HashMoments.withUniformLabel (T:=T) p).mass (fun z => eligible z.1 ∧ label z.1 = z.2) =
      p.mass eligible / Fintype.card T := by
  classical
  unfold Law.mass Law.restricted
  calc
    _ = (HashMoments.withUniformLabel (T:=T) p).expect
        (fun z => if eligible z.1 ∧ label z.1 = z.2 then 1 else 0) := by
      congr 1
      funext z
      by_cases h : eligible z.1 ∧ label z.1 = z.2 <;> simp [h]
    _ = p.expect (fun w => ∑ t, if eligible w ∧ label w = t then 1 else 0) / Fintype.card T :=
      HashMoments.expect_uniform_label p (fun w t => if eligible w ∧ label w = t then 1 else 0)
    _ = _ := by
      congr 2
      funext w
      by_cases h : eligible w <;> simp [h]

def inBin {m : ℕ} (good : Ω → Finset (Fin m)) (label : Ω → Fin m → T) (z : Ω × T) :
    Finset (Fin m) := (good z.1).filter (fun i => label z.1 i = z.2)

/-- Eligibility may depend on the same primes used in the label. The fresh
uniform padded residue converts single-key coverage to an exact marginal and
a joint pair collision estimate to the corresponding bin probability. -/
theorem bin_probabilities {m : ℕ} (p : Law Ω) (good : Ω → Finset (Fin m)) (label : Ω → Fin m → T)
    (η : ℝ) (hpair : ∀ i j, i ≠ j → p.mass (fun w => label w i = label w j) ≤ η) :
    (∀ i, (HashMoments.withUniformLabel (T:=T) p).mass (fun z => i ∈ inBin good label z) =
      p.mass (fun w => i ∈ good w) / Fintype.card T) ∧
    (∀ i j, i ≠ j → (HashMoments.withUniformLabel (T:=T) p).mass
      (fun z => i ∈ inBin good label z ∧ j ∈ inBin good label z) ≤ η / Fintype.card T) := by
  constructor
  · intro i
    simpa only [inBin, Finset.mem_filter] using label_mass p (fun w => i ∈ good w) (fun w => label w i)
  · intro i j hij
    calc
      _ ≤ (HashMoments.withUniformLabel (T:=T) p).mass
          (fun z => label z.1 i = label z.1 j ∧ label z.1 i = z.2) := by
        apply mass_mono
        rintro z ⟨hi,hj⟩
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨hi'.trans hj'.symm,hi'⟩
      _ = _ := label_mass p (fun w => label w i = label w j) (fun w => label w i)
      _ ≤ _ := div_le_div_of_nonneg_right (hpair i j hij) (by positivity)

end
end PESS.PaperBirthday
