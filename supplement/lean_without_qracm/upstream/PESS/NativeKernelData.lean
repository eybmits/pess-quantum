module

public import PESS.ClassicalKernelTransport
public import PESS.ClassicalEnumeration
public import PESS.ClassicalCompactPostprocess
public import PESS.IntegerAlgorithm
public import PESS.NumericSamplerResources

@[expose] public section

/-! Counted coordinate transports and modular coefficient data for the
actual structural kernel selected from the original integer instance. -/

namespace PESS.NativeKernelData

open CarryCore StabilityProfile StabilityFourier StabilityReductions StabilityOrdering
open ClassicalCoordinates CoreProductEncoding ClassicalCoreData

variable {m : ℕ}
variable (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
variable (hpess : boxSpan d a+1 < boxPopulation d)

abbrev Input := KernelConstruction.Input (orderedD d a) (kernel d a hd ha hpess).val.shape
abbrev description := IntegerAlgorithm.kernelDescription d a hd ha hpess
abbrev modulus := IntegerAlgorithm.kernelModulus d a hd ha hpess

local instance : NeZero (modulus d a hd ha hpess) :=
  ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩

def decode (x : DigitBox (description d a hd ha hpess).radix) : Run (Input d a hd ha hpess) :=
  ClassicalKernelTransport.kernelDecode (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (ordering d a j)))
    (kernel d a hd ha hpess).val (kernel d a hd ha hpess).property x

theorem decode_value (x : DigitBox (description d a hd ha hpess).radix) :
    (decode d a hd ha hpess x).value = (description d a hd ha hpess).encode.symm x :=
  ClassicalKernelTransport.kernelDecode_value _ _ _ _ _ x

theorem decode_cost (x : DigitBox (description d a hd ha hpess).radix) :
    (decode d a hd ha hpess x).cost = 2*m :=
  ClassicalKernelTransport.kernelDecode_cost _ _ _ _ _ x

def encode (x : Input d a hd ha hpess) : Run (DigitBox (description d a hd ha hpess).radix) :=
  ClassicalKernelTransport.kernelEncode (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (ordering d a j)))
    (kernel d a hd ha hpess).val (kernel d a hd ha hpess).property x

theorem encode_value (x : Input d a hd ha hpess) :
    (encode d a hd ha hpess x).value = (description d a hd ha hpess).encode x :=
  ClassicalKernelTransport.kernelEncode_value _ _ _ _ _ x

theorem encode_cost (x : Input d a hd ha hpess) :
    (encode d a hd ha hpess x).cost = 2*m :=
  ClassicalKernelTransport.kernelEncode_cost _ _ _ _ _ x

def weights : Run (Fin (description d a hd ha hpess).dimension → ZMod (modulus d a hd ha hpess)) :=
  collect (fun j => ⟨((description d a hd ha hpess).weight j : ZMod (modulus d a hd ha hpess)),
    [.read, .remainder, .write]⟩)

theorem weights_value : (weights d a hd ha hpess).value =
    fun j => ((description d a hd ha hpess).weight j : ZMod (modulus d a hd ha hpess)) := rfl

theorem weights_cost : (weights d a hd ha hpess).cost = 3*m := by
  rw [weights, collect_cost]
  simp only [Run.cost, List.length_cons, List.length_nil, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (description d a hd ha hpess).dimension = m from NumericSamplerResources.kernel_dimension d a hd ha hpess]
  omega

def key (x : Input d a hd ha hpess) : Run ℤ :=
  let coeffs := weights d a hd ha hpess
  let digits := encode d a hd ha hpess x
  let result := ClassicalCompactPostprocess.modularValue coeffs.value digits.value.val
  ⟨result.value, coeffs.trace ++ digits.trace ++ result.trace⟩

theorem key_value (x : Input d a hd ha hpess) :
    (key d a hd ha hpess x).value =
      ModularProductSolver.residueCode (q := modulus d a hd ha hpess)
        (f := KernelConstruction.key (orderedD d a) (orderedA d a) (kernel d a hd ha hpess).val.shape) x := by
  simp only [key, ClassicalCompactPostprocess.modularValue_value, weights_value, encode_value]
  rw [ModularProductSolver.small_key (description d a hd ha hpess) x]
  rfl

theorem key_cost (x : Input d a hd ha hpess) : (key d a hd ha hpess x).cost = 12*m+3 := by
  have hw := weights_cost d a hd ha hpess
  have he := encode_cost d a hd ha hpess x
  have hk := ClassicalCompactPostprocess.modularValue_cost (weights d a hd ha hpess).value
    (encode d a hd ha hpess x).value.val
  have hk' := hk.trans (congrArg (fun n : ℕ => 7*n+3)
    (NumericSamplerResources.kernel_dimension d a hd ha hpess))
  simp only [key, Run.cost, List.length_append] at *
  omega

def decodePair := pairOption (decode d a hd ha hpess)

theorem decodePair_value (o : Option (DigitBox (description d a hd ha hpess).radix ×
    DigitBox (description d a hd ha hpess).radix)) :
    (decodePair d a hd ha hpess o).value = o.map (fun xy =>
      ((description d a hd ha hpess).encode.symm xy.1, (description d a hd ha hpess).encode.symm xy.2)) := by
  simp only [decodePair, pairOption_value, decode_value]

theorem decodePair_cost (o : Option (DigitBox (description d a hd ha hpess).radix ×
    DigitBox (description d a hd ha hpess).radix)) :
    (decodePair d a hd ha hpess o).cost ≤ 4*m+4 := by
  simpa only [decodePair, show 2*(2*m)+4=4*m+4 by ring] using
    pairOption_cost (decode d a hd ha hpess) (2*m) (fun x => (decode_cost d a hd ha hpess x).le) o

end PESS.NativeKernelData
