import Analysis.RandomLine
import Analysis.RandomCentralRates

/-! The one-dimensional uniform local limit theorem for the high digits in
Appendix B. The alphabet can be as small as the original number of rows. -/
namespace PESSAnalysis.RandomLine
open scoped BigOperators
open RandomPlane (occurrences)

theorem planar_mass {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) (u : ℤ) :
    RandomCentralRates.mass r (leftRow c) (rightRow c) u u = ((mass r c u ^ 2 : ℝ) : ℂ) := by
  unfold RandomCentralRates.mass mass
  rw [independent_square]
  push_cast
  rfl

/-- Uniformity in every balanced ternary row with at least gamma*n signed
units, the alphabet r ≥ n, and every integer target |u| ≤ n. The main term
is sqrt(6/pi)/(r sqrt(sum_i c_i^2)). -/
theorem uniform_one (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I : Type} [Fintype I], N ≤ Fintype.card I →
      ∀ r : ℕ, Fintype.card I ≤ r →
      ∀ c : I → ℤ, (∑ i,c i) = 0 → (∀ i, |(c i:ℝ)| ≤ 1) →
        γ*(Fintype.card I : ℝ) ≤ units c →
      ∀ u : ℤ, |(u:ℝ)| ≤ Fintype.card I → |mass r c u - main r c| / main r c < ε := by
  obtain ⟨N,hN⟩ := RandomCentralRates.uniform_two_extended (γ/2) ε (by positivity) hε
  refine ⟨max 1 N,?_⟩
  intro I fi hn r nr c cb cc ax u hu
  have npos : 0 < Fintype.card I := (le_max_left 1 N).trans hn
  have rp : 0 < (r : ℝ) := by exact_mod_cast npos.trans_le nr
  have hN' : N ≤ Fintype.card (I ⊕ I) := by rw [Fintype.card_sum]; omega
  have nr' : Fintype.card (I ⊕ I) ≤ 2*r := by rw [Fintype.card_sum]; omega
  have ax' : γ/2*(Fintype.card (I ⊕ I) : ℝ) ≤ units c := by
    rw [Fintype.card_sum,Nat.cast_add]; linarith
  have ur : |(u : ℝ)| ≤ r := hu.trans (by exact_mod_cast nr)
  have ab := both_axes c
  have ba := both_balanced c cb
  have bd := both_bounded c cc
  have pr := hN hN' r nr' _ _ ba.1 ba.2 bd.1 bd.2 (ab.1.symm ▸ ax') (ab.2.symm ▸ ax') u u ur ur
  have one : 1 ≤ units c := by
    have unpos : 0 < (units c : ℝ) := (mul_pos hγ (by exact_mod_cast npos)).trans_le ax
    exact_mod_cast unpos
  have dp := (RandomCentralGaussian.det_pos _ _ 1 Nat.zero_lt_one (ab.1.symm ▸ one) (ab.2.symm ▸ one)).2
  have ep : 0 < energy c := gram_doubling c ▸ Real.sqrt_pos.mpr dp
  have mp : 0 < main r c := by unfold main; positivity
  have em : RandomCentralRates.paperMain r (leftRow c) (rightRow c) = main r c ^ 2 := (main_squared r c).symm
  rw [planar_mass,em,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at pr
  exact (recover_relative _ _ (mass_nonneg r c u) mp).trans_lt pr

/-- The one-dimensional denominator written with the manuscript's normalized
Gram matrix G = (sum c_i^2)/n. -/
theorem main_normalized {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) (hn : 0 < Fintype.card I) :
    main r c = Real.sqrt (6/Real.pi) /
      ((r:ℝ) * Real.sqrt (Fintype.card I : ℝ) * Real.sqrt (energy c / (Fintype.card I : ℝ))) := by
  have np : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  rw [main, Real.sqrt_div (energy_nonneg c)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr np)]

/-- The positive-axis hypothesis stated in the manuscript implies the signed
unit-count hypothesis used above. -/
theorem positive_le_units {I : Type*} [Fintype I] (c : I → ℤ) :
    (Finset.univ.filter (fun i => c i = 1)).card ≤ units c :=
  Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,Or.inl (Finset.mem_filter.mp hi).2⟩

end PESSAnalysis.RandomLine
