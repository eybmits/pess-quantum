module

public import PESS.CoreAlgorithmLaw
public import PESS.DenseAlgorithmCyclic
public import PESS.ModularBoxSchedule
public import PESS.QuantumNumericBoxSchedule

@[expose] public section

open scoped BigOperators

namespace PESS.ModularProductSolver

open PESS.CarryCore PESS.CoreProductEncoding PESS.DenseBin PESS.DenseAlgorithmLaw
open PESS.AlgorithmComposition PESS.QuantumUniformSolver

variable {q : ℕ} [NeZero q]
variable {X : Type*} [Fintype X] [DecidableEq X] {f : X → ℤ}

def modularKey (f : X → ℤ) (x : X) : ZMod q := f x

omit [DecidableEq X] in
/-- The Fourier profile excess is exactly the ordinary finite-map excess. -/
theorem profile_excess (g : X → ZMod q) :
    PESS.ExcessProfile.excess (PESS.ExcessFourier.multiplicity g) = totalExcess g := by
  rw [totalExcess, excess_eq_sum_fiber_excess]
  unfold PESS.ExcessProfile.excess PESS.ExcessFourier.multiplicity
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  have he : Finset.univ.filter (fun x : X => g x = z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  simp only [he, Finset.card_empty, Nat.zero_sub]

omit [DecidableEq X] in
theorem population (D : Description X f) : PESS.StabilityProfile.boxPopulation D.radix = Fintype.card X := by
  rw [← PESS.KernelDomain.digitBox_card]
  exact (Fintype.card_congr D.encode).symm

omit [NeZero q] in
theorem value_cast {m : ℕ} (a : Fin m → ℤ) (x : Fin m → ℕ) :
    PESS.CompactBoxSplit.value (fun i => (a i : ZMod q)) x = (weightedSum a x : ZMod q) := by
  simp only [PESS.CompactBoxSplit.value, nsmul_eq_mul, weightedSum, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, mul_comm]

omit [Fintype X] [DecidableEq X] [NeZero q] in
theorem small_key (D : Description X f) (x : X) :
    PESS.CompactBoxSplit.value (fun i => (D.weight i : ZMod q)) (D.encode x).val = modularKey (q := q) f x := by
  rw [value_cast, D.key_eq]
  rfl

theorem small_excess (D : Description X f) :
    PESS.ExcessProfile.excess (PESS.ExcessFourier.multiplicity
      (fun x : DigitBox D.radix => PESS.CompactBoxSplit.value (fun i => (D.weight i : ZMod q)) x.val)) =
      totalExcess (modularKey (q := q) f) := by
  rw [profile_excess]
  exact PESS.CountingCyclic.totalExcess_equiv _ _ D.encode id Function.injective_id (small_key D)

noncomputable def small (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) : Law (Option (X × X)) :=
  push (PESS.QuantumNumericBoxSchedule.smallLaw D.radix (fun i => (D.weight i : ZMod q)) D.positive
    S hS (by simpa only [population] using hSN) Delta)
    (fun xy => (D.encode.symm xy.1, D.encode.symm xy.2))

theorem small_support (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) (xy : X × X)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ modularKey (q := q) f xy.1 = modularKey (q := q) f xy.2)) :
    (small (q := q) D S Delta hS hSN).weight (some xy) = 0 := by
  apply push_support _ _
    (fun z => z.1 ≠ z.2 ∧ PESS.CompactBoxSplit.value (fun i => (D.weight i : ZMod q)) z.1.val =
      PESS.CompactBoxSplit.value (fun i => (D.weight i : ZMod q)) z.2.val)
    (fun z => z.1 ≠ z.2 ∧ modularKey (q := q) f z.1 = modularKey (q := q) f z.2)
    (PESS.QuantumNumericBoxSchedule.smallLaw_support _ _ _ _ _ _ _)
  · intro z hz
    refine ⟨fun he => hz.1 (D.encode.symm.injective he), ?_⟩
    have hx := small_key (q := q) D (D.encode.symm z.1)
    have hy := small_key (q := q) D (D.encode.symm z.2)
    simp only [Equiv.apply_symm_apply] at hx hy
    exact hx.symm.trans (hz.2.trans hy)
  · exact hbad

theorem small_success (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) (hq : q < Fintype.card X)
    (hF : totalExcess (modularKey (q := q) f) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (small (q := q) D S Delta hS hSN) := by
  rw [small, push_success]
  apply PESS.QuantumNumericBoxSchedule.smallLaw_success
  · simpa only [population] using hq
  · simpa only [small_excess] using hF

def digits (D : Description X f) :=
  PESS.CountingWeighted.digits q (PESS.CoreCountingTransport.descriptionInput D)

def cyclicEquiv (D : Description X f) : X ≃ PESS.DenseAlgorithmCyclic.Original (digits (q := q) D) :=
  (PESS.CoreCountingTransport.descriptionEquiv D).trans
    (PESS.CountingWeighted.boxEquiv q (PESS.CoreCountingTransport.descriptionInput D)).symm

omit [Fintype X] [DecidableEq X] in
theorem cyclic_key (D : Description X f) (x : X) :
    PESS.DenseAlgorithmCyclic.modularKey (digits (q := q) D) (cyclicEquiv (q := q) D x) =
      modularKey (q := q) f x := by
  change PESS.CountingEncoding.numericKey
    (PESS.CountingWeighted.digits q (PESS.CoreCountingTransport.descriptionInput D))
    (PESS.CountingBox.toList ((PESS.CountingWeighted.boxEquiv q _).symm
      (PESS.CoreCountingTransport.descriptionEquiv D x))) = _
  rw [PESS.CountingWeighted.digits_key, Equiv.apply_symm_apply,
    PESS.CoreCountingTransport.description_key]
  rfl

omit [DecidableEq X] in
theorem cyclic_card (D : Description X f) :
    Fintype.card (PESS.DenseAlgorithmCyclic.Original (digits (q := q) D)) = Fintype.card X :=
  (Fintype.card_congr (cyclicEquiv (q := q) D)).symm

theorem cyclic_excess (D : Description X f) :
    totalExcess (PESS.DenseAlgorithmCyclic.modularKey (digits (q := q) D)) =
      totalExcess (modularKey (q := q) f) :=
  PESS.CountingCyclic.totalExcess_equiv _ _ (cyclicEquiv (q := q) D) id Function.injective_id (cyclic_key D)

noncomputable def dense (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) : Law (Option (X × X)) :=
  push (PESS.DenseAlgorithmCyclic.solver (digits (q := q) D) S Delta hS
    (by simpa only [cyclic_card] using hSN))
    (fun xy => ((cyclicEquiv (q := q) D).symm xy.1, (cyclicEquiv (q := q) D).symm xy.2))

theorem dense_support (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) (xy : X × X)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ modularKey (q := q) f xy.1 = modularKey (q := q) f xy.2)) :
    (dense (q := q) D S Delta hS hSN).weight (some xy) = 0 := by
  apply push_support _ _
    (fun z => z.1 ≠ z.2 ∧ PESS.DenseAlgorithmCyclic.modularKey (digits (q := q) D) z.1 =
      PESS.DenseAlgorithmCyclic.modularKey (digits (q := q) D) z.2)
    (fun z => z.1 ≠ z.2 ∧ modularKey (q := q) f z.1 = modularKey (q := q) f z.2)
    (PESS.DenseAlgorithmCyclic.solver_support _ _ _ _ _)
  · intro z hz
    refine ⟨fun he => hz.1 ((cyclicEquiv (q := q) D).symm.injective he), ?_⟩
    have hx := cyclic_key (q := q) D ((cyclicEquiv (q := q) D).symm z.1)
    have hy := cyclic_key (q := q) D ((cyclicEquiv (q := q) D).symm z.2)
    simp only [Equiv.apply_symm_apply] at hx hy
    exact hx.symm.trans (hz.2.trans hy)
  · exact hbad

theorem dense_success (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) (hD : 0 < Delta)
    (hdense : Fintype.card X ≤ S * Delta) (hF : Delta ≤ totalExcess (modularKey (q := q) f)) :
    (2 : ℝ) / 3 ≤ success (dense (q := q) D S Delta hS hSN) := by
  rw [dense, push_success]
  apply PESS.DenseAlgorithmCyclic.solver_success _ _ _ _ _ hD
  · simpa only [cyclic_card] using hdense
  · simpa only [cyclic_excess] using hF

def residueCode (x : X) : ℤ := (modularKey (q := q) f x).val

omit [Fintype X] [DecidableEq X] in
theorem residueCode_eq_iff (x y : X) :
    residueCode (q := q) (f := f) x = residueCode (q := q) (f := f) y ↔
      modularKey (q := q) f x = modularKey (q := q) f y := by
  constructor
  · intro h
    apply ZMod.val_injective
    exact Int.ofNat_inj.mp h
  · intro h
    exact congrArg (fun z : ZMod q => (z.val : ℤ)) h

noncomputable def enumerate (D : Description X f) : Law (Option (X × X)) :=
  pureLaw (PESS.SortedDictionary.prepare (residueCode (q := q) (f := f)) (PESS.CoreAlgorithmLaw.inputs D)).collision

theorem enumerate_support (D : Description X f) (xy : X × X)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ modularKey (q := q) f xy.1 = modularKey (q := q) f xy.2)) :
    (enumerate (q := q) D).weight (some xy) = 0 := by
  unfold enumerate pureLaw
  apply ite_eq_right
  intro he
  have hh := PESS.SortedDictionary.prepare_sound (residueCode (q := q) (f := f))
    (PESS.CoreAlgorithmLaw.inputs D) (PESS.CoreAlgorithmLaw.inputs_nodup D) xy.1 xy.2 he
  exact hbad ⟨hh.2.2.1, (residueCode_eq_iff _ _).mp hh.2.2.2⟩

theorem enumerate_success (D : Description X f) (hq : q < Fintype.card X) :
    success (enumerate (q := q) D) = 1 := by
  cases hc : (PESS.SortedDictionary.prepare (residueCode (q := q) (f := f))
      (PESS.CoreAlgorithmLaw.inputs D)).collision with
  | some pair => simp only [enumerate, hc, pure_success, Option.isSome_some, ite_true]
  | none =>
      have hinj : Function.Injective (modularKey (q := q) f) := by
        intro x y hxy
        have heq := (residueCode_eq_iff x y).mpr hxy
        have hx := (PESS.SortedDictionary.lookup_correct (residueCode (q := q) (f := f))
          (PESS.CoreAlgorithmLaw.inputs D) hc (residueCode (q := q) (f := f) x) x).mpr
          ⟨PESS.CoreAlgorithmLaw.inputs_complete D x, rfl⟩
        have hy := (PESS.SortedDictionary.lookup_correct (residueCode (q := q) (f := f))
          (PESS.CoreAlgorithmLaw.inputs D) hc (residueCode (q := q) (f := f) x) y).mpr
          ⟨PESS.CoreAlgorithmLaw.inputs_complete D y, heq.symm⟩
        exact Option.some.inj (hx.symm.trans hy)
      have hcard := Fintype.card_le_of_injective _ hinj
      rw [ZMod.card] at hcard
      omega

/-- Complete modular solver. It computes one threshold from the population,
then executes both proved routines without knowing which excess regime holds. -/
noncomputable def solverLaw (D : Description X f) (S : ℕ) (hS : 1 ≤ S) : Law (Option (X × X)) :=
  if hsmall : Fintype.card X ≤ S then enumerate (q := q) D
  else
    let Delta := PESS.ModularBoxSchedule.threshold (Fintype.card X) S
    thenLaw (small (q := q) D S Delta hS (by omega)) (dense (q := q) D S Delta hS (by omega))

theorem solverLaw_support (D : Description X f) (S : ℕ) (hS : 1 ≤ S) (xy : X × X)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ modularKey (q := q) f xy.1 = modularKey (q := q) f xy.2)) :
    (solverLaw (q := q) D S hS).weight (some xy) = 0 := by
  unfold solverLaw
  split_ifs with hsmall
  · exact enumerate_support D xy hbad
  · exact thenLaw_support _ _
      (fun z => z.1 ≠ z.2 ∧ modularKey (q := q) f z.1 = modularKey (q := q) f z.2)
      (small_support D S _ hS _) (dense_support D S _ hS _) xy hbad

theorem solverLaw_success (D : Description X f) (S : ℕ) (hS : 1 ≤ S)
    (hq : q < Fintype.card X) :
    (2 : ℝ) / 3 ≤ success (solverLaw (q := q) D S hS) := by
  unfold solverLaw
  split_ifs with hsmall
  · rw [enumerate_success D hq]
    norm_num
  · let Delta := PESS.ModularBoxSchedule.threshold (Fintype.card X) S
    have hSN : S < Fintype.card X := by omega
    by_cases hF : totalExcess (modularKey (q := q) f) ≤ Delta
    · exact (small_success D S Delta hS hSN hq hF).trans (success_then_first _ _)
    · have hD := PESS.ModularBoxSchedule.threshold_pos (Fintype.card X) S (by omega) (by omega)
      have hden : Fintype.card X ≤ S * Delta := (ceilDiv_le_iff_le_mul (by omega : 0 < S)).mp le_rfl
      exact (dense_success D S Delta hS hSN hD hden (by omega)).trans (success_then_second _ _)

end PESS.ModularProductSolver
