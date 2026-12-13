import Combined
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Isolating one level by reducing modulo its chosen prime power. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open Parameters ClassicalMass Typical Fibre Finset
noncomputable section
set_option maxHeartbeats 500000

variable {m : ℕ} (P : Params) (v w : Columns m)

def scale (k : Fin 4) := ∏ t ∈ univ.erase k, modulus P t

theorem scale_mul (k : Fin 4) :
    scale P k * modulus P k = P.a * P.b * P.c * P.d := by
  rw [scale, prod_erase_mul _ _ (mem_univ k), Fin.prod_univ_four]
  rfl

theorem scale_off {k l : Fin 4} (h : k ≠ l) : modulus P k ∣ scale P l :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

private theorem pair_prime {a b p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q)
    (ha : chosen p r m a) (hb : chosen q s m b) : a.Coprime b := by
  obtain ⟨i,rfl,_⟩ := ha
  obtain ⟨j,rfl,_⟩ := hb
  exact Nat.coprime_pow_primes _ _ hp hq h.ne

theorem coprime_levels (hs : Sizes P p₀ p₁ p₂ p₃ m) (k l : Fin 4) (h : k ≠ l) :
    (modulus P k).Coprime (modulus P l) := by
  obtain ⟨_,h01,h12,h23,hp,hq,hr,ht⟩ := primes
  have ab := pair_prime hp hq h01 hs.level0 hs.level1
  have ac := pair_prime hp hr (h01.trans h12) hs.level0 hs.level2
  have ad := pair_prime hp ht ((h01.trans h12).trans h23) hs.level0 hs.level3
  have bc := pair_prime hq hr h12 hs.level1 hs.level2
  have bd := pair_prime hq ht (h12.trans h23) hs.level1 hs.level3
  have cd := pair_prime hr ht h23 hs.level2 hs.level3
  fin_cases k <;> fin_cases l <;>
    first | exact False.elim (h rfl) | exact ab | exact ac | exact ad |
      exact bc | exact bd | exact cd | exact ab.symm | exact ac.symm |
      exact ad.symm | exact bc.symm | exact bd.symm | exact cd.symm

theorem coprime_scale (hs : Sizes P p₀ p₁ p₂ p₃ m) (k : Fin 4) :
    (modulus P k).Coprime (scale P k) := by
  have aux (s : Finset (Fin 4)) (ht : k ∉ s) :
      (modulus P k).Coprime (∏ t ∈ s, modulus P t) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [mem_insert,not_or] at ht
      rw [prod_insert ha]
      exact (coprime_levels P hs k a ht.1).mul_right (ih ht.2)
  exact aux _ (notMem_erase _ _)

private theorem below_prime {p r a d : ℕ} (h : chosen p r m a)
    (hp : p.Prime) (hd : 0 < d) (hb : d < p) : a.Coprime d := by
  obtain ⟨k,rfl,_⟩ := h
  exact (hp.coprime_iff_not_dvd.mpr (fun he => hb.not_ge (Nat.le_of_dvd hd he))).pow_left _

theorem coprime_det (hs : Sizes P p₀ p₁ p₂ p₃ m) (k : Fin 4)
    {d : ℤ} (hne : d ≠ 0) (hd : d.natAbs ≤ detBound) :
    (modulus P k).Coprime d.natAbs := by
  obtain ⟨h,h01,h12,h23,hp,hq,hr,ht⟩ := primes
  have hpos := Int.natAbs_pos.mpr hne
  have ha := hd.trans_lt h
  fin_cases k
  · exact below_prime hs.level0 hp hpos ha
  · exact below_prime hs.level1 hq hpos (ha.trans h01)
  · exact below_prime hs.level2 hr hpos ((ha.trans h01).trans h12)
  · exact below_prime hs.level3 ht hpos (((ha.trans h01).trans h12).trans h23)

theorem residue_inj (hs : Sizes P p₀ p₁ p₂ p₃ m) (k : Fin 4)
    {d : ℤ} (hne : d ≠ 0) (hd : d.natAbs ≤ detBound)
    (x y : Fin (modulus P k))
    (h : (scale P k : ℤ) * (d * x.val) ≡ (scale P k : ℤ) * (d * y.val)
      [ZMOD (modulus P k : ℤ)]) : x = y := by
  rw [← mul_assoc, ← mul_assoc] at h
  have hg : Int.gcd (modulus P k) ((scale P k:ℤ)*d) = 1 := by
    rw [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (coprime_scale P hs k).mul_right (coprime_det P hs k hne hd)
  have he := Int.ModEq.cancel_left_div_gcd
    (show (0:ℤ) < modulus P k by exact_mod_cast (Nat.zero_le _).trans_lt x.isLt) h
  rw [hg,Nat.cast_one,Int.ediv_one, Int.natCast_modEq_iff] at he
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at he
  exact Fin.ext he

set_option pp.fullNames true
#print axioms scale_mul
#print axioms coprime_levels
#print axioms coprime_scale
#print axioms coprime_det
#print axioms residue_inj
end
end PESS.ClassicalBridge.Matrices.Pivot
