module

public import PESS.ClassicalDescriptionTransport
public import PESS.IntegerAlgorithm

@[expose] public section

/-!
# Counted kernel description and cyclic-padding transports

Kernel descriptions use only full or low coordinate arrays.  Cyclic
augmentation is removed by the literal prefix projection; bound changes
are proof transports followed by materialized array copies.
-/

namespace PESS.ClassicalKernelTransport

open ClassicalCoordinates ClassicalDescriptionTransport CarryCore KernelDomain
open CoreProductEncoding KernelConstruction

set_option maxHeartbeats 1600000

variable {m : ℕ}

def kernelDecode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (x : DigitBox (kernelDescription d a hd k hk).radix) :
    Run (Input d k.shape) := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape with
  | full => exact digitCopy x
  | low i t => exact lowDecode d i t x

theorem kernelDecode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (x : DigitBox (kernelDescription d a hd k hk).radix) :
    (kernelDecode d a hd k hk x).value = (kernelDescription d a hd k hk).encode.symm x := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape <;> rfl

theorem kernelDecode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (x : DigitBox (kernelDescription d a hd k hk).radix) :
    (kernelDecode d a hd k hk x).cost = 2 * m := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape with
  | full => exact digitCopy_cost (m := m) (d := d) x
  | low i t => exact lowDecode_cost d i t x

def kernelEncode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (x : Input d k.shape) :
    Run (DigitBox (kernelDescription d a hd k hk).radix) := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape with
  | full => exact digitCopy x
  | low i t => exact digitCopy (lowBoxEquiv d i t x)

theorem kernelEncode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (x : Input d k.shape) :
    (kernelEncode d a hd k hk x).value = (kernelDescription d a hd k hk).encode x := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape <;> rfl

theorem kernelEncode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (x : Input d k.shape) :
    (kernelEncode d a hd k hk x).cost = 2 * m := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape with
  | full => exact digitCopy_cost (m := m) (d := d) x
  | low i t => exact digitCopy_cost (m := m) (d := lowRadix d i t) _

theorem kernel_dimension (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) : (kernelDescription d a hd k hk).dimension = m := by
  rcases k with ⟨shape, modulus, recover⟩
  cases shape <;> rfl

/-- Materialize the full/low radix and signed-weight arrays. The low radix
uses two index comparisons; the weight is a direct input-coordinate read. -/
def fields (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) :
    Run ((Fin (kernelDescription d a hd k hk).dimension → ℕ) ×
      (Fin (kernelDescription d a hd k hk).dimension → ℤ)) :=
  let D := kernelDescription d a hd k hk
  let radices := collect (fun j =>
    (⟨D.radix j, [.compare, .compare, .read, .write]⟩ : Run ℕ))
  let weights := collect (fun j => (⟨D.weight j, [.read, .write]⟩ : Run ℤ))
  ⟨(radices.value, weights.value), radices.trace ++ weights.trace ++ [.write, .write]⟩

theorem fields_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) :
    (fields d a hd k hk).value =
      ((kernelDescription d a hd k hk).radix, (kernelDescription d a hd k hk).weight) := rfl

theorem fields_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) : (fields d a hd k hk).cost = 6 * m + 2 := by
  let D := kernelDescription d a hd k hk
  have hr := collect_cost (fun j : Fin D.dimension =>
    (⟨D.radix j, [.compare, .compare, .read, .write]⟩ : Run ℕ))
  have hw := collect_cost (fun j : Fin D.dimension =>
    (⟨D.weight j, [.read, .write]⟩ : Run ℤ))
  simp only [Run.cost, List.length_cons, List.length_nil, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr hw
  have hm : D.dimension = m := kernel_dimension d a hd k hk
  simp only [fields, Run.cost, List.length_append, List.length_cons, List.length_nil,
    collect, D] at hr hw ⊢
  change (kernelDescription d a hd k hk).dimension = m at hm
  omega

variable {q : ℕ} [NeZero q]

def projectRun (digits : List (List (CountingDigits.Place q))) (H : ℕ) (hH : 0 < H)
    (x : CountingBitAdditive.InputBox (CountingCyclic.augmentedProgram digits H)) :
    Run (CountingBox.Box (CountingBox.bounds digits)) :=
  copyBox _ (CountingCyclic.project digits H hH x)

theorem projectRun_value (digits : List (List (CountingDigits.Place q))) (H : ℕ) (hH : 0 < H)
    (x : CountingBitAdditive.InputBox (CountingCyclic.augmentedProgram digits H)) :
    (projectRun digits H hH x).value = CountingCyclic.project digits H hH x := rfl

theorem projectRun_cost (digits : List (List (CountingDigits.Place q))) (H : ℕ) (hH : 0 < H)
    (x : CountingBitAdditive.InputBox (CountingCyclic.augmentedProgram digits H)) :
    (projectRun digits H hH x).cost = 2 * digits.length := by
  rw [projectRun, copyBox_cost]
  simp only [CountingBox.bounds, List.length_map]

def cyclicToWeighted (input : CountingWeighted.Input)
    (x : CountingBox.Box (CountingBox.bounds (CountingWeighted.digits q input))) :
    Run (CountingWeighted.InputBox input) :=
  copyBox _ (CountingWeighted.boxEquiv q input x)

theorem cyclicToWeighted_value (input : CountingWeighted.Input)
    (x : CountingBox.Box (CountingBox.bounds (CountingWeighted.digits q input))) :
    (cyclicToWeighted input x).value = CountingWeighted.boxEquiv q input x := rfl

theorem cyclicToWeighted_cost (input : CountingWeighted.Input)
    (x : CountingBox.Box (CountingBox.bounds (CountingWeighted.digits q input))) :
    (cyclicToWeighted input x).cost = 2 * input.length := by
  rw [cyclicToWeighted, copyBox_cost]
  simp only [CountingWeighted.inputBounds, List.length_map]

section General

variable {X : Type*} {f : X → ℤ}

def cyclicDecode (D : Description X f)
    (x : DenseAlgorithmCyclic.Original (ModularProductSolver.digits (q := q) D)) :
    Run (DigitBox D.radix) :=
  let weighted := cyclicToWeighted (CoreCountingTransport.descriptionInput D) x
  let result := fromWeightedRun D.radix D.weight D.positive weighted.value
  ⟨result.value, weighted.trace ++ result.trace⟩

theorem cyclicDecode_value (D : Description X f)
    (x : DenseAlgorithmCyclic.Original (ModularProductSolver.digits (q := q) D)) :
    (cyclicDecode D x).value =
      (CoreCountingTransport.boxEquiv D.radix D.weight D.positive).symm
        (CountingWeighted.boxEquiv q (CoreCountingTransport.descriptionInput D) x) := by
  simp only [cyclicDecode, fromWeightedRun_value, cyclicToWeighted_value]
  rfl

theorem cyclicDecode_cost (D : Description X f)
    (x : DenseAlgorithmCyclic.Original (ModularProductSolver.digits (q := q) D)) :
    (cyclicDecode D x).cost = 4 * D.dimension := by
  have hw := cyclicToWeighted_cost (CoreCountingTransport.descriptionInput D) x
  have hr := fromWeightedRun_cost D.radix D.weight D.positive
    (cyclicToWeighted (CoreCountingTransport.descriptionInput D) x).value
  have hlen : (CoreCountingTransport.descriptionInput D).length = D.dimension := by
    simp only [CoreCountingTransport.descriptionInput, CoreCountingTransport.input, List.length_ofFn]
  rw [hlen] at hw
  simp only [cyclicDecode, Run.cost, List.length_append] at *
  omega

theorem digits_length (D : Description X f) : (ModularProductSolver.digits (q := q) D).length = D.dimension := by
  simp only [ModularProductSolver.digits, CountingWeighted.digits, CountingEncoding.ordinaryBox,
    CountingWeighted.reducedInput, List.length_map, CoreCountingTransport.descriptionInput,
    CoreCountingTransport.input, List.length_ofFn]

end General

def kernelCyclicDecode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k)
    (x : DenseAlgorithmCyclic.Original (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk))) :
    Run (Input d k.shape) :=
  let coords := cyclicDecode (kernelDescription d a hd k hk) x
  let result := kernelDecode d a hd k hk coords.value
  ⟨result.value, coords.trace ++ result.trace⟩

theorem kernelCyclicDecode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k)
    (x : DenseAlgorithmCyclic.Original (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk))) :
    (kernelCyclicDecode d a hd k hk x).value =
      (ModularProductSolver.cyclicEquiv (q := q) (kernelDescription d a hd k hk)).symm x := by
  simp only [kernelCyclicDecode, kernelDecode_value, cyclicDecode_value]
  rfl

theorem kernelCyclicDecode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k)
    (x : DenseAlgorithmCyclic.Original (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk))) :
    (kernelCyclicDecode d a hd k hk x).cost = 6 * m := by
  have hc := cyclicDecode_cost (kernelDescription d a hd k hk) x
  have hr := kernelDecode_cost d a hd k hk (cyclicDecode (kernelDescription d a hd k hk) x).value
  simp only [kernel_dimension] at hc
  simp only [kernelCyclicDecode, Run.cost, List.length_append] at *
  omega

def kernelPaddedDecode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (H : ℕ) (hH : 0 < H)
    (x : CountingBitAdditive.InputBox (CountingCyclic.augmentedProgram
      (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk)) H)) :
    Run (Input d k.shape) :=
  let projected := projectRun _ H hH x
  let result := kernelCyclicDecode d a hd k hk projected.value
  ⟨result.value, projected.trace ++ result.trace⟩

theorem kernelPaddedDecode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (H : ℕ) (hH : 0 < H)
    (x : CountingBitAdditive.InputBox (CountingCyclic.augmentedProgram
      (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk)) H)) :
    (kernelPaddedDecode d a hd k hk H hH x).value =
      (ModularProductSolver.cyclicEquiv (q := q) (kernelDescription d a hd k hk)).symm
        (CountingCyclic.project _ H hH x) := by
  simp only [kernelPaddedDecode, kernelCyclicDecode_value, projectRun_value]

theorem kernelPaddedDecode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (k : Data d a) (hk : Valid d a k) (H : ℕ) (hH : 0 < H)
    (x : CountingBitAdditive.InputBox (CountingCyclic.augmentedProgram
      (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk)) H)) :
    (kernelPaddedDecode d a hd k hk H hH x).cost = 8 * m := by
  have hp := projectRun_cost (ModularProductSolver.digits (q := q) (kernelDescription d a hd k hk)) H hH x
  have hr := kernelCyclicDecode_cost d a hd k hk (projectRun _ H hH x).value
  rw [digits_length, kernel_dimension] at hp
  simp only [kernelPaddedDecode, Run.cost, List.length_append] at *
  omega

end PESS.ClassicalKernelTransport
