module

public import PESS.MainResourceBounds
public import PESS.DenseAlgorithmParameters

@[expose] public section

/-! # Polynomial widths of the actual generated core programs

All bounds are derived from the original bounded-digit input. Neither a
word-width certificate nor a complexity estimate for a transformed instance
is supplied by the caller.
-/

namespace PESS.CoreResourceWidths

open scoped BigOperators
open PESS.CarryCore PESS.KernelLifting PESS.CoreProductEncoding
open PESS.StabilityFourier PESS.StabilityProfile PESS.MainResourceBounds

variable {m : ℕ}

theorem digit_le_population (d : Fin m → ℕ) (hd : ∀i, 1 ≤ d i) (i : Fin m) :
    d i ≤ boxPopulation d :=
  Finset.single_le_prod (fun j _ => hd j) (Finset.mem_univ i)

theorem weight_le_span (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (i : Fin m) :
    a i ≤ boxSpan d a := by
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
    Nat.zero_le ((d j - 1) * a j)) (Finset.mem_univ i)
  have hd' := hd i
  have hm : a i ≤ (d i - 1) * a i := by
    simpa using Nat.mul_le_mul_right (a i) (show 1 ≤ d i - 1 by omega)
  exact hm.trans h

theorem beforeOffset_le (d : Fin m → ℕ) (i j : Fin m) (s : ℕ) (hs : 1 ≤ s) (h : Fin m) :
    beforeOffset d i j s h ≤ d h - 1 := by
  by_cases hi : h = i
  · subst h
    simp only [beforeOffset, ite_true, lt_self_iff_false, false_and, ite_false, add_zero]
    omega
  · unfold beforeOffset
    rw [ite_eq_right hi, zero_add]
    split_ifs <;> omega

theorem selectorWeight_abs_le_span (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (i j : Fin m) (s : ℕ) (hs : 1 ≤ s) :
    (selectorWeight (fun h => (a h : ℤ)) d i j s).natAbs ≤ boxSpan d a := by
  have hbefore0 : (0 : ℤ) ≤ weightedSum (fun h => (a h : ℤ)) (beforeOffset d i j s) := by
    unfold weightedSum
    positivity
  have hbefore : weightedSum (fun h => (a h : ℤ)) (beforeOffset d i j s) ≤ (boxSpan d a : ℤ) := by
    unfold weightedSum boxSpan
    push_cast
    apply Finset.sum_le_sum
    intro h _
    have ho : (beforeOffset d i j s h : ℤ) ≤ (d h - 1 : ℕ) := by
      exact_mod_cast beforeOffset_le d i j s hs h
    nlinarith [Int.natCast_nonneg (a h)]
  have hw : (a j : ℤ) ≤ boxSpan d a := by exact_mod_cast weight_le_span d a hd j
  have habs : |selectorWeight (fun h => (a h : ℤ)) d i j s| ≤ (boxSpan d a : ℤ) := by
    unfold selectorWeight
    dsimp only
    apply abs_le.mpr
    constructor <;> omega
  exact_mod_cast (by simpa only [Int.natCast_natAbs] using habs :
    ((selectorWeight (fun h => (a h : ℤ)) d i j s).natAbs : ℤ) ≤ boxSpan d a)

theorem family_dimension (d a : Fin m → ℕ) (hd : ∀i, 1 ≤ d i)
    (p : PESS.CoreFamilyUniform.Plan d) (tag : PESS.CoreFamilyUniform.Tag p) :
    (familyDescription d a hd p tag).dimension ≤ m + 1 := by
  cases p with
  | full => simp [familyDescription, fullDescription]
  | split i b => cases tag <;> simp [familyDescription, lowDescription, carryDescription]

theorem family_radix (d a : Fin m → ℕ) (hd : ∀i, 1 ≤ d i)
    (p : PESS.CoreFamilyUniform.Plan d) (tag : PESS.CoreFamilyUniform.Tag p)
    (h : Fin (familyDescription d a hd p tag).dimension) :
    (familyDescription d a hd p tag).radix h ≤ 2 * boxPopulation d := by
  have hN : 1 ≤ boxPopulation d := by
    exact Nat.one_le_iff_ne_zero.mpr (PESS.StabilityOrdering.population_positive d (fun h => hd h)).ne'
  cases p with
  | full =>
      change d h ≤ _
      have hh := digit_le_population d hd h
      omega
  | split i b =>
      have hs := PESS.CorePartition.scale_sizes b
      have hi := digit_le_population d hd i
      cases tag with
      | internal =>
          change lowRadix d i (b.t + b.s) h ≤ _
          unfold lowRadix
          split_ifs with hlo heq
          · exact (digit_le_population d hd h).trans (by omega)
          · omega
          · omega
      | carry j =>
          change Fin.snoc (α := fun _ : Fin (m + 1) => ℕ) (lowRadix d i b.s) 2 h ≤ _
          refine Fin.lastCases ?_ (fun k => ?_) h
          · simp only [Fin.snoc_last]
            omega
          · simp only [Fin.snoc_castSucc]
            unfold lowRadix
            split_ifs with hlo heq
            · exact (digit_le_population d hd k).trans (by omega)
            · omega
            · omega

theorem family_weight (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (p : PESS.CoreFamilyUniform.Plan d) (tag : PESS.CoreFamilyUniform.Tag p)
    (h : Fin (familyDescription d a (fun i => le_trans (by decide) (hd i)) p tag).dimension) :
    ((familyDescription d a (fun i => le_trans (by decide) (hd i)) p tag).weight h).natAbs ≤
      boxSpan d a := by
  cases p with
  | full =>
      change (a h : ℤ).natAbs ≤ _
      simpa using weight_le_span d a hd h
  | split i b =>
      cases tag with
      | internal =>
          change (a h : ℤ).natAbs ≤ _
          simpa using weight_le_span d a hd h
      | carry j =>
          change (Fin.snoc (α := fun _ : Fin (m + 1) => ℤ) (fun h => (a h : ℤ)) (selectorWeight (fun h => (a h : ℤ)) d i j b.s) h).natAbs ≤ _
          refine Fin.lastCases ?_ (fun k => ?_) h
          · simp only [Fin.snoc_last]
            exact selectorWeight_abs_le_span d a hd i j b.s
              (by have := PESS.CorePartition.scale_sizes b; omega)
          · simp only [Fin.snoc_castSucc, Int.natAbs_natCast]
            exact weight_le_span d a hd k

theorem ordinaryPlaceWidth (a : ℤ) (bits : List Bool) :
    PESS.CountingBitAdditive.placeWidth (PESS.CountingCyclic.ordinaryIntDigit a bits) ≤
      bits.length * a.natAbs * 2 ^ bits.length := by
  induction bits with
  | nil => simp [PESS.CountingBitAdditive.placeWidth, PESS.CountingCyclic.ordinaryIntDigit]
  | cons b bs ih =>
      simp only [PESS.CountingCyclic.ordinaryIntDigit, PESS.CountingBitAdditive.placeWidth,
        List.map_cons, List.sum_cons, List.length_cons, Int.natAbs_mul, Int.natAbs_pow,
        show (2 : ℤ).natAbs = 2 from rfl, pow_succ]
      change a.natAbs * 2 ^ bs.length + PESS.CountingBitAdditive.placeWidth
        (PESS.CountingCyclic.ordinaryIntDigit a bs) ≤ _
      nlinarith [Nat.zero_le (a.natAbs * 2 ^ bs.length)]

variable {X : Type*} {f : X → ℤ}

theorem description_programBits (D : Description X f) :
    PESS.CountingResource.programBits (PESS.CountingOrdinaryBridge.descriptionProgram D) =
      ∑ i, (D.radix i - 1).size := by
  simp [PESS.CountingResource.programBits, PESS.CountingOrdinaryBridge.descriptionProgram,
    PESS.CountingOrdinaryBridge.program, PESS.CoreCountingTransport.descriptionInput,
    PESS.CoreCountingTransport.input, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    PESS.CountingCyclic.ordinaryIntDigit_length, PESS.CountingEncoding.encodeBits_length]

theorem description_programBits_le (D : Description X f) (B : ℕ)
    (hr : ∀i, (D.radix i - 1).size ≤ B) :
    PESS.CountingResource.programBits (PESS.CountingOrdinaryBridge.descriptionProgram D) ≤
      D.dimension * B := by
  rw [description_programBits]
  calc
    _ ≤ ∑ _i : Fin D.dimension, B := Finset.sum_le_sum (fun i _ => hr i)
    _ = _ := by simp

theorem description_width_le (D : Description X f) (B : ℕ)
    (hr : ∀i, (D.radix i - 1).size ≤ B)
    (hw : ∀i, (D.weight i).natAbs ≤ 2 ^ B) :
    PESS.CountingBitAdditive.width (PESS.CountingOrdinaryBridge.descriptionProgram D) ≤
      D.dimension * B * 2 ^ (2 * B) := by
  have heach : ∀i, PESS.CountingBitAdditive.placeWidth
      (PESS.CountingCyclic.ordinaryIntDigit (D.weight i)
        (PESS.CountingEncoding.encodeBits (D.radix i - 1).size (D.radix i - 1))) ≤ B * 2 ^ (2 * B) := by
    intro i
    have h := ordinaryPlaceWidth (D.weight i)
      (PESS.CountingEncoding.encodeBits (D.radix i - 1).size (D.radix i - 1))
    rw [PESS.CountingEncoding.encodeBits_length] at h
    calc
      _ ≤ (D.radix i - 1).size * (D.weight i).natAbs * 2 ^ (D.radix i - 1).size := h
      _ ≤ B * 2 ^ B * 2 ^ B := by gcongr; exact hr i; exact hw i; exact hr i
      _ = B * 2 ^ (2 * B) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  simp only [PESS.CountingBitAdditive.width, PESS.CountingOrdinaryBridge.descriptionProgram,
    PESS.CountingOrdinaryBridge.program, PESS.CoreCountingTransport.descriptionInput,
    PESS.CoreCountingTransport.input, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  calc
    _ ≤ ∑ _i : Fin D.dimension, B * 2 ^ (2 * B) := Finset.sum_le_sum (fun i _ => heach i)
    _ = _ := by simp; ring

theorem description_keyBits_le (D : Description X f) (B : ℕ)
    (hr : ∀i, (D.radix i - 1).size ≤ B)
    (hw : ∀i, (D.weight i).natAbs ≤ 2 ^ B) :
    PESS.CountingBitAdditive.keyBits (PESS.CountingOrdinaryBridge.descriptionProgram D) ≤
      D.dimension + 3 * B + 3 := by
  have hwidth := description_width_le D B hr hw
  have hwPow : PESS.CountingBitAdditive.width (PESS.CountingOrdinaryBridge.descriptionProgram D) ≤
      2 ^ (D.dimension + 3 * B) := by
    calc
      _ ≤ D.dimension * B * 2 ^ (2 * B) := hwidth
      _ ≤ 2 ^ D.dimension * 2 ^ B * 2 ^ (2 * B) := by gcongr <;> exact Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hh : 2 * PESS.CountingBitAdditive.width (PESS.CountingOrdinaryBridge.descriptionProgram D) ≤
      2 ^ (D.dimension + 3 * B + 1) := by rw [pow_succ]; omega
  have hs := PESS.CountingResource.counter_size hh
  unfold PESS.CountingBitAdditive.keyBits
  omega

/-- The complete dense-program width is polynomial in the original input
length, uniformly over every actual generated family description. -/
theorem family_inputWidth (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (p : PESS.CoreFamilyUniform.Plan d) (tag : PESS.CoreFamilyUniform.Tag p) :
    let D := familyDescription d a (fun i => le_trans (by decide) (hd i)) p tag
    let program := PESS.CountingOrdinaryBridge.descriptionProgram D
    PESS.DenseAlgorithmParameters.width (PESS.CountingResource.programBits program)
      (PESS.CountingBitAdditive.keyBits program) ≤ (inputBits d a + 10) ^ 2 := by
  dsimp only
  let D := familyDescription d a (fun i => le_trans (by decide) (hd i)) p tag
  let B := digitBits d + 2
  have hN := population_le_pow_digitBits d
  have hr : ∀i, (D.radix i - 1).size ≤ B := by
    intro i
    apply Nat.size_le.mpr
    have h := family_radix d a (fun i => le_trans (by decide) (hd i)) p tag i
    change D.radix i ≤ 2 * boxPopulation d at h
    have hp : 0 < 2 ^ digitBits d := by positivity
    unfold B
    rw [pow_add]
    norm_num
    omega
  have hw : ∀i, (D.weight i).natAbs ≤ 2 ^ B := by
    intro i
    have h := family_weight d a hd p tag i
    change (D.weight i).natAbs ≤ boxSpan d a at h
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) (show digitBits d ≤ B by unfold B; omega)
    omega
  have he := description_programBits_le D B hr
  have hk := description_keyBits_le D B hr hw
  have hdim := family_dimension d a (fun i => le_trans (by decide) (hd i)) p tag
  change D.dimension ≤ m + 1 at hdim
  have hm : m + 1 ≤ inputBits d a := by unfold inputBits; omega
  have hB : B ≤ inputBits d a + 2 := by have := digitBits_le_inputBits d a; unfold B; omega
  have hprod := Nat.mul_le_mul (hdim.trans hm) hB
  change PESS.DenseAlgorithmParameters.width _ _ ≤ _
  unfold PESS.DenseAlgorithmParameters.width
  nlinarith


theorem digitBits_permutation (d : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    digitBits (fun i => d (p i)) = digitBits d := by
  unfold digitBits
  exact Equiv.sum_comp p (fun i => (d i).size)

theorem inputBits_permutation (d a : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    inputBits (fun i => d (p i)) (fun i => a (p i)) = inputBits d a := by
  unfold inputBits
  rw [digitBits_permutation, Equiv.sum_comp p (fun i => (a i).size)]

/-- The actual ordered core descriptions inherit an original-input bound. -/
theorem ordered_family_inputWidth (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (tag : PESS.CoreFamilyUniform.Tag (PESS.StabilityReductions.familyPlan d a hd ha hpess).val) :
    let D := familyDescription (PESS.StabilityReductions.orderedD d a)
      (PESS.StabilityReductions.orderedA d a)
      (fun i => le_trans (by decide) (hd (PESS.StabilityOrdering.ordering d a i)))
      (PESS.StabilityReductions.familyPlan d a hd ha hpess).val tag
    let program := PESS.CountingOrdinaryBridge.descriptionProgram D
    PESS.DenseAlgorithmParameters.width (PESS.CountingResource.programBits program)
      (PESS.CountingBitAdditive.keyBits program) ≤ (inputBits d a + 10) ^ 2 := by
  have hh := family_inputWidth (PESS.StabilityReductions.orderedD d a)
    (PESS.StabilityReductions.orderedA d a)
    (fun i => hd (PESS.StabilityOrdering.ordering d a i))
    (by simpa only [PESS.StabilityOrdering.span_permutation,
      PESS.StabilityOrdering.population_permutation] using hpess)
    (PESS.StabilityReductions.familyPlan d a hd ha hpess).val tag
  simpa only [PESS.StabilityReductions.orderedD, PESS.StabilityReductions.orderedA,
    inputBits_permutation] using hh

end PESS.CoreResourceWidths
