module

public import PESS.KernelDomain

@[expose] public section

/-!
# The actual small modular-kernel constructor

A kernel stores its explicit product-domain description, integer modulus,
and executable collision-recovery function. The certificate verifies the
pigeonhole promise, the population bound, and every recovered witness.
-/

namespace PESS.KernelConstruction

open PESS.CarryCore PESS.KernelStructure PESS.KernelDomain PESS.KernelLifting
open PESS.StabilityFourier PESS.StabilityProfile

inductive Shape (m : ℕ) where
  | full
  | low (i : Fin m) (t : ℕ)

abbrev Input {m : ℕ} (d : Fin m → ℕ) (s : Shape m) :=
  match s with
  | .full => DigitBox d
  | .low i t => LowDigits d i t

instance inputFintype {m : ℕ} (d : Fin m → ℕ) (s : Shape m) : Fintype (Input d s) := by
  cases s <;> infer_instance

def coords {m : ℕ} {d : Fin m → ℕ} {s : Shape m} (x : Input d s) : Fin m → ℕ :=
  match s with
  | .full => x.val
  | .low _ _ => x.val

def population {m : ℕ} (d : Fin m → ℕ) (s : Shape m) : ℕ :=
  match s with
  | .full => boxPopulation d
  | .low i t => place d i * t

theorem population_eq_card {m : ℕ} (d : Fin m → ℕ) (s : Shape m) :
    population d s = Fintype.card (Input d s) := by
  cases s with
  | full => exact (PESS.KernelDomain.digitBox_card d).symm
  | low i t => exact (lowDigits_card d i t).symm

def key {m : ℕ} (d a : Fin m → ℕ) (s : Shape m) (x : Input d s) : ℤ :=
  weightedSum (fun h => (a h : ℤ)) (coords x)

structure Data {m : ℕ} (d a : Fin m → ℕ) where
  shape : Shape m
  modulus : ℤ
  recover : Input d shape → Input d shape → DigitBox d × DigitBox d

def Valid {m : ℕ} (d a : Fin m → ℕ) (k : Data d a) : Prop :=
  0 < k.modulus ∧ k.modulus < (population d k.shape : ℤ) ∧
    (population d k.shape : ℤ) < 16 * A d a ∧
    ∀ x y : Input d k.shape, x ≠ y →
      key d a k.shape x % k.modulus = key d a k.shape y % k.modulus →
      (k.recover x y).1 ≠ (k.recover x y).2 ∧
        weightedSum (fun h => (a h : ℤ)) (k.recover x y).1.val =
          weightedSum (fun h => (a h : ℤ)) (k.recover x y).2.val

abbrev Certified {m : ℕ} (d a : Fin m → ℕ) := {k : Data d a // Valid d a k}

def fullData {m : ℕ} (d a : Fin m → ℕ) : Data d a where
  shape := .full
  modulus := (boxSpan d a : ℤ) + 1
  recover x y := (x, y)

theorem fullData_valid {m : ℕ} (d a : Fin m → ℕ)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (hsize : (boxPopulation d : ℤ) < 16 * A d a) : Valid d a (fullData d a) := by
  dsimp only [Valid, fullData, population, key, coords]
  refine ⟨by positivity, ?_, hsize, ?_⟩
  · exact_mod_cast hpess
  · intro x y hne hmod
    refine ⟨hne, ?_⟩
    obtain ⟨hx0, hxW⟩ := fullSum_bounds d a x
    obtain ⟨hy0, hyW⟩ := fullSum_bounds d a y
    exact no_wrap_collision hx0 hy0 (by omega) (by omega) hmod

def noWrapData {m : ℕ} (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀ h, 1 ≤ d h) (htd : t ≤ d i) : Data d a where
  shape := .low i t
  modulus := truncatedSpan d a i t + 1
  recover x y := (includeLow d i t hd htd x, includeLow d i t hd htd y)

theorem noWrapData_valid {m : ℕ} (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀ h, 1 ≤ d h) (htd : t ≤ d i)
    (hslack : truncatedSlack d a i t < 0)
    (hsize : ((place d i * t : ℕ) : ℤ) < 16 * A d a) :
    Valid d a (noWrapData d a i t hd htd) := by
  dsimp only [Valid, noWrapData, population, key, coords]
  have hW0 : 0 ≤ truncatedSpan d a i t := by
    unfold truncatedSpan prefixSpan prefixSum
    positivity
  refine ⟨by omega, ?_, hsize, ?_⟩
  · unfold truncatedSlack at hslack
    omega
  · intro x y hne hmod
    constructor
    · exact fun h => hne (includeLow_injective d i t hd htd h)
    · change weightedSum (fun h => (a h : ℤ)) x.val = weightedSum (fun h => (a h : ℤ)) y.val
      obtain ⟨hx0, hxW⟩ := lowSum_bounds d a i t x
      obtain ⟨hy0, hyW⟩ := lowSum_bounds d a i t y
      exact no_wrap_collision hx0 hy0 (by omega) (by omega) hmod

def prefixData {m : ℕ} (d a : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) (ha : 0 < a i)
    (hspan : prefixSpan d a i < (d i : ℤ) * (a i : ℤ)) : Data d a where
  shape := .low i 1
  modulus := a i
  recover x y := liftPrefixPair (fun h => (a h : ℤ)) d i hd x y
    (by exact_mod_cast ha) (lowSum_bounds d a i 1 x).1 (lowSum_bounds d a i 1 y).1
    (by have h := (lowSum_bounds d a i 1 x).2; simp only [truncatedSpan, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h; exact lt_of_le_of_lt h hspan)
    (by have h := (lowSum_bounds d a i 1 y).2; simp only [truncatedSpan, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h; exact lt_of_le_of_lt h hspan)

theorem prefixData_valid {m : ℕ} (d a : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) (ha : 0 < a i)
    (hspan : prefixSpan d a i < (d i : ℤ) * (a i : ℤ))
    (hmod : a i < place d i) (hsize : (place d i : ℤ) < 16 * A d a) :
    Valid d a (prefixData d a i hd ha hspan) := by
  refine ⟨by change (0 : ℤ) < a i; exact_mod_cast ha, ?_, ?_, ?_⟩
  · change (a i : ℤ) < ((place d i * 1 : ℕ) : ℤ)
    simpa only [Nat.mul_one] using (show (a i : ℤ) < (place d i : ℤ) by exact_mod_cast hmod)
  · simpa only [prefixData, population, Nat.mul_one] using hsize
  · intro x y hne hmodxy
    exact liftPrefixPair_correct _ _ _ _ _ _ _ _ _ _ _ hne hmodxy

def carryData {m : ℕ} (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hd : ∀ h, 2 ≤ d h) (hij : i < j) (htd : t ≤ d i)
    (_hc : 0 < selectorWeight (fun h => (a h : ℤ)) d i j t)
    (_hspan : truncatedSpan d a i t < 2 * selectorWeight (fun h => (a h : ℤ)) d i j t) : Data d a where
  shape := .low i t
  modulus := selectorWeight (fun h => (a h : ℤ)) d i j t
  recover x y := liftKernelPair (fun h => (a h : ℤ)) d i j t hd hij htd x y

theorem carryData_valid {m : ℕ} (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hd : ∀ h, 2 ≤ d h) (hij : i < j) (htd : t ≤ d i)
    (hc : 0 < selectorWeight (fun h => (a h : ℤ)) d i j t)
    (hspan : truncatedSpan d a i t < 2 * selectorWeight (fun h => (a h : ℤ)) d i j t)
    (hmod : selectorWeight (fun h => (a h : ℤ)) d i j t < ((place d i * t : ℕ) : ℤ))
    (hsize : ((place d i * t : ℕ) : ℤ) < 16 * A d a) :
    Valid d a (carryData d a i j t hd hij htd hc hspan) := by
  refine ⟨hc, hmod, hsize, ?_⟩
  intro x y hne hmodxy
  obtain ⟨hx0, hxW⟩ := lowSum_bounds d a i t x
  obtain ⟨hy0, hyW⟩ := lowSum_bounds d a i t y
  exact liftKernelPair_correct _ _ _ _ _ _ _ _ _ _ hne hc hx0 hy0
    (lt_of_le_of_lt hxW hspan) (lt_of_le_of_lt hyW hspan) hmodxy

/-- One uniform, explicit modular-kernel construction for every integer
pigeonhole box. Every branch uses only visible integer input arithmetic;
all its promise, size, and recovery obligations are discharged here. -/
def construct {m : ℕ} (d a : Fin m → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) : Certified d a := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hA : 1 ≤ A d a := by
    have h := PESS.StabilityOrdering.deviation_span_gap d a hd1
    have hneg : (boxSpan d a : ℤ) + 1 - (boxPopulation d : ℤ) < 0 := by omega
    rw [abs_of_neg hneg] at h
    change 1 ≤ PESS.StabilityOrdering.deviation d a
    omega
  let E := (A d a).toNat
  have hEcast : (E : ℤ) = A d a := by
    dsimp [E]
    exact Int.toNat_of_nonneg (by omega)
  have hEpos : 1 ≤ E := by omega
  by_cases hsmall : boxPopulation d < 8 * E
  · refine ⟨fullData d a, fullData_valid d a hpess ?_⟩
    have hz : (boxPopulation d : ℤ) < 8 * (E : ℤ) := by exact_mod_cast hsmall
    rw [hEcast] at hz
    omega
  · cases m with
    | zero =>
        have hfalse : ¬ boxSpan d a + 1 < boxPopulation d := by simp [boxSpan, boxPopulation]
        exact False.elim (hfalse hpess)
    | succ n =>
        have hN : 8 * E ≤ boxPopulation d := by omega
        let i := firstCrossing d (8 * E) hN
        have hbefore : place d i < 8 * E := firstCrossing_before d (8 * E) hN (by omega)
        have hreach : 8 * E ≤ place d i * d i := firstCrossing_reaches d (8 * E) hN
        have hP : 0 < place d i := place_positive d hd1 i
        have hbeforeZ : (place d i : ℤ) < 8 * A d a := by
          have h : (place d i : ℤ) < 8 * (E : ℤ) := by exact_mod_cast hbefore
          rwa [hEcast] at h
        have hreachZ : 8 * A d a ≤ (place d i : ℤ) * (d i : ℤ) := by
          have h : 8 * (E : ℤ) ≤ (place d i : ℤ) * (d i : ℤ) := by exact_mod_cast hreach
          rwa [hEcast] at h
        by_cases hneg : eta d a i < 0
        · have hmod : a i < place d i := by unfold eta at hneg; omega
          have hW : prefixSpan d a i ≤ (place d i : ℤ) - 1 + A d a := by
            have h := (abs_le.mp (prefixSlack_bound d a hd1 i)).2
            unfold prefixSlack at h
            omega
          have hdev : ((d i : ℤ) - 1) * ((place d i : ℤ) - (a i : ℤ)) ≤ A d a := by
            have h := coordinate_deviation_bound d a i
            rw [abs_of_neg hneg] at h
            have hcap : ((d i - 1 : ℕ) : ℤ) = (d i : ℤ) - 1 := by have := hd i; omega
            rw [hcap] at h
            simpa only [eta, neg_sub] using h
          have hspan := negative_branch_arithmetic (place d i : ℤ) (d i : ℤ) (a i : ℤ)
            (prefixSpan d a i) (A d a)
            (by exact_mod_cast (show 1 ≤ place d i by omega))
            (by exact_mod_cast hd i) hA hreachZ (by exact_mod_cast hmod) hdev hW
          exact ⟨prefixData d a i hd (ha i) hspan,
            prefixData_valid d a i hd (ha i) hspan hmod (by omega)⟩
        · let t := crossingDigits (8 * E) (place d i)
          obtain ⟨ht2, htd, hLlo, hLhi⟩ := crossingDigits_bounds (8 * E) (place d i) (d i) hP hbefore hreach
          change 2 ≤ t at ht2
          change t ≤ d i at htd
          change 8 * E ≤ place d i * t at hLlo
          change place d i * t < 8 * E + place d i at hLhi
          have ht1 : 1 ≤ t := by omega
          have hsize : ((place d i * t : ℕ) : ℤ) < 16 * A d a := by
            have h : place d i * t < 16 * E := by omega
            have hz : ((place d i * t : ℕ) : ℤ) < 16 * (E : ℤ) := by exact_mod_cast h
            rwa [hEcast] at hz
          by_cases hu : truncatedSlack d a i t < 0
          · exact ⟨noWrapData d a i t hd1 htd, noWrapData_valid d a i t hd1 htd hu hsize⟩
          · have he : 0 ≤ truncatedSlack d a i t := by omega
            have hi : truncatedSlack d a i t ≤ completedSlack d a i :=
              completedSlack_ge_truncated d a i t ht1 htd (by omega)
            have hne := slackCrossSet_nonempty d a hd1 i (truncatedSlack d a i t) hpess he hi
            let j := firstSlackCrossing d a i (truncatedSlack d a i t) hne
            have hscale : 8 * A d a ≤ ((place d i * t : ℕ) : ℤ) := by
              have h : 8 * (E : ℤ) ≤ ((place d i * t : ℕ) : ℤ) := by exact_mod_cast hLlo
              rwa [hEcast] at h
            obtain ⟨hij, hc, hmod, hspan⟩ := selected_selector_bounds d a hd i t ht1 htd hA hscale hi hne
            exact ⟨carryData d a i j t hd hij htd hc hspan,
              carryData_valid d a i j t hd hij htd hc hspan hmod hsize⟩

/-- The completed constructor supplies a modular pigeonhole promise,
population `<16A`, and correct lifts for every returned modular collision. -/
theorem construct_correct {m : ℕ} (d a : Fin m → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    Valid d a (construct d a hd ha hpess).val :=
  (construct d a hd ha hpess).property

theorem construct_population_bound {m : ℕ} (d a : Fin m → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    (Fintype.card (Input d (construct d a hd ha hpess).val.shape) : ℤ) < 16 * A d a := by
  rw [← population_eq_card]
  exact (construct_correct d a hd ha hpess).2.2.1

end PESS.KernelConstruction
