module

public import PESS.CarryCore
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

@[expose] public section

/-!
# Explicit witness lifting for the partial-digit modular kernel

These executable maps recover genuine original collisions from the two
modular-kernel forms in Section 4.2. The construction of a kernel with
small population is a separate structural obligation.
-/

namespace PESS.KernelLifting

open PESS.CarryCore

theorem remainder_two_layers {x c : ℤ} (_hc : 0 < c)
    (hx0 : 0 ≤ x) (hx2 : x < 2 * c) :
    x % c = if x < c then x else x - c := by
  by_cases h : x < c
  · simp [h, Int.emod_eq_of_lt hx0 h]
  · rw [ite_eq_right h, Int.emod_eq_sub_self_emod]
    apply Int.emod_eq_of_lt <;> omega

/-- In an interval of span less than twice the modulus, equal residues
are equal or differ by exactly one modulus. -/
theorem equal_remainder_three_cases {x y c : ℤ} (hc : 0 < c)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx2 : x < 2 * c) (hy2 : y < 2 * c)
    (hmod : x % c = y % c) :
    x = y ∨ x + c = y ∨ y + c = x := by
  rw [remainder_two_layers hc hx0 hx2, remainder_two_layers hc hy0 hy2] at hmod
  split_ifs at hmod <;> omega

variable {m : ℕ}

def selectorWeight (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (t : ℕ) : ℤ :=
  a j - weightedSum a (beforeOffset d i j t)

/-- Choose two selector layers using exact comparisons of integer sums. -/
def orientedCorePair (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (t : ℕ) (x y : LowDigits d i t) :
    (LowDigits d i t × Bool) × (LowDigits d i t × Bool) :=
  if weightedSum a x.val = weightedSum a y.val then
    ((x, false), (y, false))
  else if weightedSum a x.val + selectorWeight a d i j t = weightedSum a y.val then
    ((x, true), (y, false))
  else
    ((y, true), (x, false))

theorem orientedCorePair_collision (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (t : ℕ) (x y : LowDigits d i t)
    (hne : x ≠ y)
    (hc : 0 < selectorWeight a d i j t)
    (hx0 : 0 ≤ weightedSum a x.val) (hy0 : 0 ≤ weightedSum a y.val)
    (hx2 : weightedSum a x.val < 2 * selectorWeight a d i j t)
    (hy2 : weightedSum a y.val < 2 * selectorWeight a d i j t)
    (hmod : weightedSum a x.val % selectorWeight a d i j t =
      weightedSum a y.val % selectorWeight a d i j t) :
    let pair := orientedCorePair a d i j t x y
    pair.1 ≠ pair.2 ∧ coreKey a d i j t pair.1 = coreKey a d i j t pair.2 := by
  have hcases := equal_remainder_three_cases hc hx0 hy0 hx2 hy2 hmod
  dsimp only
  unfold orientedCorePair
  split_ifs with heq hplus
  · constructor
    · intro h
      exact hne (congrArg Prod.fst h)
    · simpa [coreKey] using heq
  · constructor
    · simp
    · simpa [coreKey, selectorWeight] using hplus
  · have hminus : weightedSum a y.val + selectorWeight a d i j t =
        weightedSum a x.val := by rcases hcases with h | h | h <;> simp_all
    constructor
    · simp
    · simpa [coreKey, selectorWeight] using hminus

/-- The returned original vectors are defined explicitly by the canonical carry map. -/
def liftKernelPair (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (t : ℕ) (hd : ∀ h, 2 ≤ d h)
    (hij : i < j) (ht : t ≤ d i) (x y : LowDigits d i t) :
    DigitBox d × DigitBox d :=
  let pair := orientedCorePair a d i j t x y
  (carryMap d i j t hd hij ht pair.1, carryMap d i j t hd hij ht pair.2)

/-- Every valid modular collision under the span bound lifts by this actual map. -/
theorem liftKernelPair_correct (a : Fin m → ℤ) (d : Fin m → ℕ)
    (i j : Fin m) (t : ℕ) (hd : ∀ h, 2 ≤ d h)
    (hij : i < j) (ht : t ≤ d i) (x y : LowDigits d i t)
    (hne : x ≠ y)
    (hc : 0 < selectorWeight a d i j t)
    (hx0 : 0 ≤ weightedSum a x.val) (hy0 : 0 ≤ weightedSum a y.val)
    (hx2 : weightedSum a x.val < 2 * selectorWeight a d i j t)
    (hy2 : weightedSum a y.val < 2 * selectorWeight a d i j t)
    (hmod : weightedSum a x.val % selectorWeight a d i j t =
      weightedSum a y.val % selectorWeight a d i j t) :
    let pair := liftKernelPair a d i j t hd hij ht x y
    pair.1 ≠ pair.2 ∧ weightedSum a pair.1.val = weightedSum a pair.2.val := by
  obtain ⟨hne', heq'⟩ := orientedCorePair_collision a d i j t x y hne hc hx0 hy0 hx2 hy2 hmod
  exact carry_collision_lifts a d i j t hd hij ht hne' heq'

/-- No-wrap modular equality is literal integer equality. -/
theorem no_wrap_collision {x y q : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxq : x < q) (hyq : y < q) (hmod : x % q = y % q) : x = y := by
  simpa [Int.emod_eq_of_lt hx hxq, Int.emod_eq_of_lt hy hyq] using hmod

/-- Arithmetic of the small-kernel modulus, derived from the visible deviation. -/
theorem kernel_modulus_arithmetic {A L c W : ℤ}
    (hA : 1 ≤ A) (hL : 8 * A ≤ L) (hc : L - A ≤ c)
    (hcL : c < L) (hW : W ≤ L - 1 + A) :
    0 < c ∧ c < L ∧ W < 2 * c := by omega

/-- A prefix has a zero digit at the coordinate that will absorb its quotient. -/
def appendPrefixCoords (i : Fin m) (x : Fin m → ℕ) (r : ℕ) : Fin m → ℕ :=
  fun h => x h + if h = i then r else 0

theorem appendPrefix_valid (d : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) (x : LowDigits d i 1) (r : Fin (d i)) :
    ∀ h, appendPrefixCoords i x.val r.val h < d h := by
  intro h
  have hx0 : x.val i = 0 := by have := x.property.2.1; omega
  by_cases hi : h = i
  · subst h
    simp [appendPrefixCoords, hx0]
  · by_cases hlo : h < i
    · simpa [appendPrefixCoords, hi] using x.property.1 h hlo
    · have hhi : i < h := by omega
      simp only [appendPrefixCoords, hi, ↓reduceIte, add_zero]
      rw [x.property.2.2 h hhi]
      exact lt_of_lt_of_le (by decide : 0 < 2) (hd h)

def appendPrefix (d : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) (x : LowDigits d i 1) (r : Fin (d i)) : DigitBox d :=
  ⟨appendPrefixCoords i x.val r.val, appendPrefix_valid d i hd x r⟩

theorem appendPrefix_sum (a : Fin m → ℤ) (i : Fin m) (x : Fin m → ℕ) (r : ℕ) :
    weightedSum a (appendPrefixCoords i x r) = weightedSum a x + a i * (r : ℤ) := by
  change weightedSum a (fun h => x h + if h = i then r else 0) = _
  rw [weightedSum_add]
  simp [weightedSum, mul_ite]

theorem appendPrefix_distinct (d : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) {x y : LowDigits d i 1} (hne : x ≠ y)
    (r s : Fin (d i)) : appendPrefix d i hd x r ≠ appendPrefix d i hd y s := by
  intro h
  apply hne
  apply Subtype.ext
  funext j
  have hx0 : x.val i = 0 := by have := x.property.2.1; omega
  have hy0 : y.val i = 0 := by have := y.property.2.1; omega
  by_cases hj : j = i
  · subst j
    rw [hx0, hy0]
  · have he := congrArg (fun z : DigitBox d => z.val j) h
    simpa [appendPrefix, appendPrefixCoords, hj] using he

def quotientDigit (v c : ℤ) (d : ℕ) (hc : 0 < c)
    (hv : 0 ≤ v) (hvd : v < (d : ℤ) * c) : Fin d :=
  ⟨(v / c).toNat, by
    have hdiv0 : 0 ≤ v / c := Int.ediv_nonneg hv hc.le
    have hdivd : v / c < (d : ℤ) := (Int.ediv_lt_iff_lt_mul hc).mpr hvd
    rw [Int.toNat_lt hdiv0]
    exact hdivd⟩

theorem quotientDigit_value (v c : ℤ) (d : ℕ) (hc : 0 < c)
    (hv : 0 ≤ v) (hvd : v < (d : ℤ) * c) :
    ((quotientDigit v c d hc hv hvd).val : ℤ) = v / c := by
  exact Int.toNat_of_nonneg (Int.ediv_nonneg hv hc.le)

/-- Swapping the two integer quotients compensates equal residues exactly. -/
theorem quotient_compensation {u v c : ℤ} (hmod : u % c = v % c) :
    u + c * (v / c) = v + c * (u / c) := by
  have hu := Int.emod_add_ediv_mul u c
  have hv := Int.emod_add_ediv_mul v c
  nlinarith

/-- Explicit negative-deviation kernel lift: append the other sum's quotient. -/
def liftPrefixPair (a : Fin m → ℤ) (d : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) (x y : LowDigits d i 1) (hc : 0 < a i)
    (hx0 : 0 ≤ weightedSum a x.val) (hy0 : 0 ≤ weightedSum a y.val)
    (hxd : weightedSum a x.val < (d i : ℤ) * a i)
    (hyd : weightedSum a y.val < (d i : ℤ) * a i) : DigitBox d × DigitBox d :=
  (appendPrefix d i hd x (quotientDigit (weightedSum a y.val) (a i) (d i) hc hy0 hyd),
   appendPrefix d i hd y (quotientDigit (weightedSum a x.val) (a i) (d i) hc hx0 hxd))

theorem liftPrefixPair_correct (a : Fin m → ℤ) (d : Fin m → ℕ) (i : Fin m)
    (hd : ∀ h, 2 ≤ d h) (x y : LowDigits d i 1) (hc : 0 < a i)
    (hx0 : 0 ≤ weightedSum a x.val) (hy0 : 0 ≤ weightedSum a y.val)
    (hxd : weightedSum a x.val < (d i : ℤ) * a i)
    (hyd : weightedSum a y.val < (d i : ℤ) * a i)
    (hne : x ≠ y) (hmod : weightedSum a x.val % a i = weightedSum a y.val % a i) :
    let pair := liftPrefixPair a d i hd x y hc hx0 hy0 hxd hyd
    pair.1 ≠ pair.2 ∧ weightedSum a pair.1.val = weightedSum a pair.2.val := by
  constructor
  · exact appendPrefix_distinct d i hd hne _ _
  · dsimp only [liftPrefixPair, appendPrefix]
    rw [appendPrefix_sum, appendPrefix_sum, quotientDigit_value, quotientDigit_value]
    exact quotient_compensation hmod

end PESS.KernelLifting
