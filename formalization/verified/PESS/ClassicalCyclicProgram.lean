module

public import PESS.ClassicalOrdinaryProgram
public import PESS.CyclicResourceWidths

@[expose] public section

/-! Counted construction of the literal modular digits and cyclic padded program. -/

namespace PESS.ClassicalCyclicProgram

open scoped BigOperators
open CountingBitAdditive CountingDigits CountingEncoding CountingCyclic CoreProductEncoding

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {q : ℕ} [NeZero q]

def reduceDigit : List (Bool × ℤ) → List (Place q) × ℕ
  | [] => ([], 1)
  | x :: xs => let r := reduceDigit xs; ((x.1, (x.2 : ZMod q)) :: r.1, r.2 + 3)

theorem reduceDigit_value (xs : List (Bool × ℤ)) :
    (reduceDigit (q := q) xs).1 = xs.map (fun x => (x.1, (x.2 : ZMod q))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reduceDigit, List.map_cons, ih]

theorem reduceDigit_cost (xs : List (Bool × ℤ)) : (reduceDigit (q := q) xs).2 = 3 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reduceDigit, List.length_cons, ih]; omega

def reduceProgram : Program → List (List (Place q)) × ℕ
  | [] => ([], 1)
  | x :: xs => let d := reduceDigit x; let r := reduceProgram xs; (d.1 :: r.1, d.2 + r.2 + 2)

theorem reduceProgram_value (xs : Program) :
    (reduceProgram (q := q) xs).1 = xs.map (fun d => d.map (fun x => (x.1, (x.2 : ZMod q)))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reduceProgram, List.map_cons, reduceDigit_value, ih]

theorem reduceProgram_cost (xs : Program) :
    (reduceProgram (q := q) xs).2 = 3 * CountingResource.programBits xs + 3 * xs.length + 1 := by
  induction xs with
  | nil => simp [reduceProgram, CountingResource.programBits]
  | cons x xs ih => simp only [reduceProgram, reduceDigit_cost, ih, CountingResource.programBits,
      List.map_cons, List.sum_cons, List.length_cons]; omega

theorem ordinary_reduce (a : ℤ) (bits : List Bool) :
    (ordinaryIntDigit a bits).map (fun x => (x.1, (x.2 : ZMod q))) = ordinaryDigit (a : ZMod q) bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp only [ordinaryIntDigit, ordinaryDigit, List.map_cons, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, ih]

variable {X : Type*} {f : X → ℤ}

def digitsWithCost (D : Description X f) : List (List (Place q)) × ℕ :=
  let p := ClassicalOrdinaryProgram.construct D
  let r := reduceProgram p.1
  (r.1, p.2 + r.2)

theorem digits_value (D : Description X f) :
    (digitsWithCost (q := q) D).1 = ModularProductSolver.digits (q := q) D := by
  simp only [digitsWithCost, reduceProgram_value, ClassicalOrdinaryProgram.construct_value,
    CountingOrdinaryBridge.descriptionProgram, CountingOrdinaryBridge.program,
    ModularProductSolver.digits, CountingWeighted.digits, CountingWeighted.reducedInput,
    CountingEncoding.ordinaryBox, List.map_map, Function.comp_def, ordinary_reduce]

theorem digits_cost (D : Description X f) (B : ℕ) (hB : ∀j, (D.radix j - 1).size ≤ B) :
    (digitsWithCost (q := q) D).2 ≤ 50 * D.dimension * (B + 1) ^ 2 + 1 := by
  have hc := ClassicalOrdinaryProgram.construct_cost D B hB
  have hb : CountingResource.programBits (ClassicalOrdinaryProgram.construct D).1 ≤ D.dimension * B := by
    rw [ClassicalOrdinaryProgram.construct_value, CoreResourceWidths.description_programBits]
    calc
      _ ≤ ∑ _j : Fin D.dimension, B := Finset.sum_le_sum (fun j _ => hB j)
      _ = _ := by simp
  have hm : (ClassicalOrdinaryProgram.construct D).1.length = D.dimension := by
    rw [ClassicalOrdinaryProgram.construct_value]
    simp only [CountingOrdinaryBridge.descriptionProgram, CountingOrdinaryBridge.program,
      CoreCountingTransport.descriptionInput, CoreCountingTransport.input, List.length_map, List.length_ofFn]
  have hp : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hd := Nat.mul_le_mul_left D.dimension hp
  simp only [digitsWithCost, reduceProgram_cost, hm]
  nlinarith

def representativeDigit : List (Place q) → List (Bool × ℤ) × ℕ
  | [] => ([], 1)
  | x :: xs => let r := representativeDigit xs; ((x.1, (x.2.val : ℤ)) :: r.1, r.2 + 3)

theorem representativeDigit_value (d : List (Place q)) :
    (representativeDigit d).1 = d.map (fun x => (x.1, (x.2.val : ℤ))) := by
  induction d with
  | nil => rfl
  | cons x xs ih => simp only [representativeDigit, List.map_cons, ih]

theorem representativeDigit_cost (d : List (Place q)) :
    (representativeDigit d).2 = 3 * d.length + 1 := by
  induction d with
  | nil => rfl
  | cons x xs ih => simp only [representativeDigit, List.length_cons, ih]; omega

def representativeWithCost : List (List (Place q)) → Program × ℕ
  | [] => ([], 1)
  | d :: ds => let a := representativeDigit d; let r := representativeWithCost ds; (a.1 :: r.1, a.2 + r.2 + 2)

theorem representative_value (digits : List (List (Place q))) :
    (representativeWithCost digits).1 = representative digits := by
  induction digits with
  | nil => rfl
  | cons d ds ih => simp only [representativeWithCost, representative, List.map_cons, representativeDigit_value, ih]

theorem representative_cost (digits : List (List (Place q))) :
    (representativeWithCost digits).2 = 3 * bitLength digits + 3 * digits.length + 1 := by
  induction digits with
  | nil => simp [representativeWithCost, bitLength]
  | cons d ds ih => simp only [representativeWithCost, representativeDigit_cost, ih, bitLength,
      List.map_cons, List.sum_cons, List.length_cons]; omega

def augmentedWithCost (digits : List (List (Place q))) : Program × ℕ :=
  let r := representativeWithCost digits
  let pad := ClassicalOrdinaryProgram.digitWithCost (q : ℤ) (paddingHeight digits)
  (r.1 ++ [pad.1], r.2 + pad.2 + bitLength digits + 2 * digits.length + 6)

theorem augmented_value (digits : List (List (Place q))) :
    (augmentedWithCost digits).1 = augmentedProgram digits (paddingHeight digits) := by
  simp only [augmentedWithCost, representative_value, ClassicalOrdinaryProgram.digit_value,
    augmentedProgram, paddingDigit]

theorem augmented_cost (digits : List (List (Place q))) :
    (augmentedWithCost digits).2 ≤ 256 * (bitLength digits + digits.length + 3) ^ 2 := by
  have hp := ClassicalOrdinaryProgram.digit_cost (q : ℤ) (paddingHeight digits)
  have hs : (paddingHeight digits - 1).size ≤ paddingHeight digits :=
    (PrimeHashList.size_le_self _).trans (Nat.sub_le ..)
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) 2
  simp only [augmentedWithCost, representative_cost]
  unfold paddingHeight liftLevels at hp hs hsq ⊢
  nlinarith

def construct (D : Description X f) : Program × ℕ :=
  let d := digitsWithCost (q := q) D
  let p := augmentedWithCost d.1
  (p.1, d.2 + p.2)

theorem construct_value (D : Description X f) :
    (construct (q := q) D).1 = augmentedProgram (ModularProductSolver.digits (q := q) D)
      (paddingHeight (ModularProductSolver.digits (q := q) D)) := by
  simp only [construct, augmented_value, digits_value]

theorem digits_length (D : Description X f) : (ModularProductSolver.digits (q := q) D).length = D.dimension := by
  simp only [ModularProductSolver.digits, CountingWeighted.digits, ordinaryBox, CountingWeighted.reducedInput,
    CoreCountingTransport.descriptionInput, CoreCountingTransport.input, List.length_map, List.length_ofFn]

theorem construct_cost (D : Description X f) :
    (construct (q := q) D).2 ≤ 512 *
      (bitLength (ModularProductSolver.digits (q := q) D) + D.dimension + 3) ^ 3 := by
  let ell := bitLength (ModularProductSolver.digits (q := q) D)
  have hB : ∀j, (D.radix j - 1).size ≤ ell := by
    intro j
    dsimp only [ell]
    rw [CyclicResourceWidths.description_bits]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((D.radix i - 1).size)) (Finset.mem_univ j)
  have hd := digits_cost (q := q) D ell hB
  have hp := augmented_cost (digitsWithCost (q := q) D).1
  rw [digits_value, digits_length] at hp
  have hm : D.dimension ≤ ell + D.dimension + 3 := by omega
  have he : ell + 1 ≤ ell + D.dimension + 3 := by omega
  have hds := Nat.mul_le_mul hm (Nat.pow_le_pow_left he 2)
  have h23 : (ell + D.dimension + 3) ^ 2 ≤ (ell + D.dimension + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 1 ≤ (ell + D.dimension + 3) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  change (digitsWithCost (q := q) D).2 + (augmentedWithCost (digitsWithCost (q := q) D).1).2 ≤ _
  rw [digits_value]
  change (augmentedWithCost (ModularProductSolver.digits (q := q) D)).2 ≤ 256 * (ell + D.dimension + 3) ^ 2 at hp
  change _ ≤ 512 * (ell + D.dimension + 3) ^ 3
  nlinarith only [hd, hp, hds, h23, h3]

end PESS.ClassicalCyclicProgram
