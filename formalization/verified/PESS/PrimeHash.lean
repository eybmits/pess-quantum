module
public import PESS.HashMoments
public import PESS.ExcessProfile
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

@[expose] public section

/-!
# Concrete prime-modulus collision bounds

This file discharges the arithmetic hashing assumption for a finite set of
actual distinct primes: a nonzero integer key difference of magnitude below
`2^L` is divisible by fewer than `L` of them. Uniform selection therefore
has collision probability at most `L / J`.

Generating a sufficiently large prime list within the manuscript's charged
bit-time/storage budget is a separate obligation. No prime-counting estimate
or unproved fast prime generator is assumed in this file.
-/

namespace PESS.PrimeHash

open scoped BigOperators
open PESS.DenseBin

/-- Distinct prime divisors are few when the integer has a known bit bound. -/
theorem primeFactors_card_lt {n L : ℕ} (hn : n ≠ 0) (hbound : n < 2 ^ L) :
    n.primeFactors.card < L := by
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hle : 2 ^ n.primeFactors.card ≤ n :=
    hprod.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp (hle.trans_lt hbound)

/-- Concrete residue equality is equivalent to divisibility of the key difference. -/
theorem equal_remainders_iff {p : ℕ} {u v : ℤ} :
    u % (p : ℤ) = v % (p : ℤ) ↔ p ∣ (v - u).natAbs := by
  change Int.ModEq (p : ℤ) u v ↔ _
  rw [Int.modEq_iff_dvd, Int.natCast_dvd]

theorem collision_primes_subset (ps : Finset ℕ) (hp : ∀ p ∈ ps, p.Prime)
    {u v : ℤ} (huv : u ≠ v) :
    ps.filter (fun p : ℕ => u % (p : ℤ) = v % (p : ℤ)) ⊆ (v - u).natAbs.primeFactors := by
  intro p h
  obtain ⟨hp_mem, heq⟩ := Finset.mem_filter.mp h
  exact Nat.mem_primeFactors.mpr ⟨hp p hp_mem,
    equal_remainders_iff.mp heq, by simpa using sub_ne_zero.mpr huv.symm⟩

theorem collision_primes_card_lt (ps : Finset ℕ) (hp : ∀ p ∈ ps, p.Prime)
    {u v : ℤ} (huv : u ≠ v) {L : ℕ} (hbound : (v - u).natAbs < 2 ^ L) :
    (ps.filter (fun p : ℕ => u % (p : ℤ) = v % (p : ℤ))).card < L := by
  exact (Finset.card_le_card (collision_primes_subset ps hp huv)).trans_lt
    (primeFactors_card_lt (by simpa using sub_ne_zero.mpr huv.symm) hbound)

/-- A padded prime residue label, represented by an actual bounded natural index. -/
def residueLabel (p P : ℕ) (hp : 0 < p) (hpP : p ≤ P) (u : ℤ) : Fin P :=
  ⟨(u % (p : ℤ)).toNat, by
    have hz : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (by exact_mod_cast hp.ne')
    have hlt : u % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos u (by exact_mod_cast hp)
    rw [Int.toNat_lt hz]
    exact hlt.trans_le (by exact_mod_cast hpP)⟩

theorem residueLabel_eq_iff (p P : ℕ) (hp : 0 < p) (hpP : p ≤ P) (u v : ℤ) :
    residueLabel p P hp hpP u = residueLabel p P hp hpP v ↔
      u % (p : ℤ) = v % (p : ℤ) := by
  constructor
  · intro h
    have hz := congrArg (fun x : Fin P => (x.val : ℤ)) h
    have hu : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (by exact_mod_cast hp.ne')
    have hv : 0 ≤ v % (p : ℤ) := Int.emod_nonneg v (by exact_mod_cast hp.ne')
    simpa only [residueLabel, Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv] using hz
  · intro h
    apply Fin.ext
    exact congrArg Int.toNat h

/-- A bit-additive integer key, including signed place increments. -/
def bitKey {ι : Type*} [Fintype ι] (c : ι → ℤ) (x : ι → Bool) : ℤ :=
  ∑ i, if x i then c i else 0

theorem bitKey_difference_bound {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (x y : ι → Bool) :
    |bitKey c y - bitKey c x| ≤ ∑ i, |c i| := by
  unfold bitKey
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp

noncomputable section

/-- Uniform finite law, with an explicit nonempty type. -/
def uniformLaw (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  weight _ := 1 / (Fintype.card Ω : ℝ)
  weight_nonneg _ := by positivity
  weight_sum := by
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hc]

theorem uniform_mass (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) [DecidablePred E] :
    (uniformLaw Ω).mass E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  simp only [Law.mass, Law.restricted, Law.expect, uniformLaw]
  simp_rw [← Finset.mul_sum, Finset.sum_boole]
  ring

/-- The actual probability under a uniform choice from a prime set. -/
theorem prime_collision_mass (ps : Finset ℕ) [Nonempty ps] (u v : ℤ) :
    (uniformLaw ps).mass (fun p => u % (p.val : ℤ) = v % (p.val : ℤ)) =
      ((ps.filter (fun p : ℕ => u % (p : ℤ) = v % (p : ℤ))).card : ℝ) / ps.card := by
  simp only [Law.mass, Law.restricted, Law.expect, uniformLaw, Fintype.card_coe]
  rw [← Finset.mul_sum]
  rw [Finset.sum_coe_sort ps (fun p : ℕ => if u % (p : ℤ) = v % (p : ℤ) then (1 : ℝ) else 0)]
  rw [Finset.sum_boole]
  ring

/-- Prime binning supplies the pairwise collision hypothesis in `HashMoments`. -/
theorem prime_collision_mass_le (ps : Finset ℕ) [Nonempty ps]
    (hp : ∀ p ∈ ps, p.Prime) {u v : ℤ} (huv : u ≠ v)
    {L : ℕ} (hbound : (v - u).natAbs < 2 ^ L) :
    (uniformLaw ps).mass (fun p => u % (p.val : ℤ) = v % (p.val : ℤ)) ≤
      (L : ℝ) / ps.card := by
  rw [prime_collision_mass]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (collision_primes_card_lt ps hp huv hbound).le

theorem prime_collision_mass_le_inv (ps : Finset ℕ) [Nonempty ps]
    (hp : ∀ p ∈ ps, p.Prime) {u v : ℤ} (huv : u ≠ v)
    {L : ℕ} (hbound : (v - u).natAbs < 2 ^ L)
    {S : ℝ} (hS : 0 < S) (hsize : S * L ≤ ps.card) :
    (uniformLaw ps).mass (fun p => u % (p.val : ℤ) = v % (p.val : ℤ)) ≤ 1 / S := by
  have hc : (0 : ℝ) < ps.card := by
    exact_mod_cast (show 0 < ps.card by simpa using (Fintype.card_pos (α := ps)))
  refine (prime_collision_mass_le ps hp huv hbound).trans ?_
  apply (div_le_div_iff₀ hc hS).mpr
  simpa [mul_comm] using hsize

/-- Concrete prime hashing composed with the joint good-bin theorem. -/
theorem prime_good_bin_mass {V : Type*} [Fintype V]
    (ps : Finset ℕ) [Nonempty ps] (hp : ∀ p ∈ ps, p.Prime)
    (P : ℕ) [NeZero P] (hP : ∀ p ∈ ps, p ≤ P)
    (key : V → ℤ) (hkey : Function.Injective key) (L : ℕ)
    (hbound : ∀ u v, u ≠ v → (key v - key u).natAbs < 2 ^ L)
    (n w : V → ℝ) (S Δ : ℝ)
    (hn : ∀ v, 0 ≤ n v) (hw : ∀ v, 0 ≤ w v)
    (hM : 0 < ∑ v, n v) (hF : 0 < ∑ v, w v) (hS : 0 < S)
    (hΔ0 : 0 ≤ Δ) (hΔF : Δ ≤ ∑ v, w v)
    (hsize : S * L ≤ ps.card)
    (hdiag : (∑ v, (w v) ^ 2) ≤ (∑ v, w v) ^ 2 / S) :
    S / (8 * P) ≤
      (PESS.HashMoments.withUniformLabel (T := Fin P) (uniformLaw ps)).mass (fun z =>
        PESS.HashMoments.bin
          (fun v => residueLabel z.1.val P (hp _ z.1.property).pos (hP _ z.1.property) (key v))
          n z.2 ≤ 32 * (∑ v, n v) / S ∧
        Δ / (4 * P) ≤ PESS.HashMoments.bin
          (fun v => residueLabel z.1.val P (hp _ z.1.property).pos (hP _ z.1.property) (key v))
          w z.2) := by
  have hpair : ∀ u v, u ≠ v →
      (uniformLaw ps).mass (fun p =>
        residueLabel p.val P (hp _ p.property).pos (hP _ p.property) (key u) =
        residueLabel p.val P (hp _ p.property).pos (hP _ p.property) (key v)) ≤ 1 / S := by
    intro u v huv
    simp_rw [residueLabel_eq_iff]
    exact prime_collision_mass_le_inv ps hp (fun h => huv (hkey h))
      (hbound u v huv) hS hsize
  simpa using PESS.HashMoments.good_bin_mass_of_hashing
    (uniformLaw ps)
    (fun p v => residueLabel p.val P (hp _ p.property).pos (hP _ p.property) (key v))
    n w S Δ hn hw hM hF hS hΔ0 hΔF hpair hdiag

/-- The actual few-pairs branch supplies the diagonal bound from representation counts. -/
theorem profile_diagonal_of_few_pairs {V : Type*} [Fintype V]
    (f : V → ℕ) {S Δ : ℝ} (hS : 0 < S) (hΔ : 0 ≤ Δ)
    (hΔF : Δ ≤ PESS.ExcessProfile.excess f)
    (hfew : (PESS.ExcessProfile.orderedPairs f : ℝ) < Δ ^ 2 / S) :
    (∑ v, ((f v - 1 : ℕ) : ℝ) ^ 2) ≤
      (∑ v, ((f v - 1 : ℕ) : ℝ)) ^ 2 / S := by
  have hp := PESS.ExcessProfile.orderedPairs_eq_positiveEnergy_add_excess f
  have hpe : (PESS.ExcessProfile.positiveEnergy f : ℝ) ≤
      PESS.ExcessProfile.orderedPairs f := by exact_mod_cast (show
        PESS.ExcessProfile.positiveEnergy f ≤ PESS.ExcessProfile.orderedPairs f by omega)
  have hsq : Δ ^ 2 ≤ (PESS.ExcessProfile.excess f : ℝ) ^ 2 := by nlinarith
  have hbound := hpe.trans (hfew.le.trans (div_le_div_of_nonneg_right hsq hS.le))
  simpa [PESS.ExcessProfile.positiveEnergy, PESS.ExcessProfile.excess] using hbound

end

end PESS.PrimeHash
