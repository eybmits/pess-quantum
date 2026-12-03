module

public import PESS.ClassicalCompactChoice
public import PESS.FixedPredicateExecution
public import PESS.CoreResourceWidths

@[expose] public section

/-! Materialization of the actual signed bit-additive program from numerical fields. -/

namespace PESS.ClassicalOrdinaryProgram

open scoped BigOperators
open ClassicalCoordinates CoreProductEncoding CountingBitAdditive

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def sizeWithCost (n : ℕ) : ℕ × ℕ :=
  if n = 0 then (0, 2) else
    let r := ClassicalCompactChoice.logarithm n
    (r.value + 1, r.cost + 3)

theorem size_value (n : ℕ) : (sizeWithCost n).1 = n.size := by
  by_cases hn : n = 0
  · simp [sizeWithCost, hn]
  · simp only [sizeWithCost, hn, ↓reduceIte, ClassicalCompactChoice.logarithm_value]
    apply le_antisymm
    · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.log2_self_le hn))
    · exact Nat.size_le.mpr Nat.lt_log2_self

theorem size_cost (n : ℕ) : (sizeWithCost n).2 ≤ 8 * (n.size + 1) := by
  by_cases hn : n = 0
  · simp [sizeWithCost, hn]
  · have hs := size_value n
    simp only [sizeWithCost, hn, ↓reduceIte, ClassicalCompactChoice.logarithm_value] at hs
    simp only [sizeWithCost, hn, ↓reduceIte, ClassicalCompactChoice.logarithm_cost]
    omega

def ordinaryWithCost (a : ℤ) : List Bool → List (Bool × ℤ) × ℕ
  | [] => ([], 1)
  | b :: bs =>
      let tail := ordinaryWithCost a bs
      let pow := ClassicalCompactChoice.powerTwo bs.length
      ((b, a * pow.value) :: tail.1, tail.2 + pow.cost + bs.length + 4)

theorem ordinary_value (a : ℤ) (bits : List Bool) :
    (ordinaryWithCost a bits).1 = CountingCyclic.ordinaryIntDigit a bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
      simp only [ordinaryWithCost, ClassicalCompactChoice.powerTwo_value, CountingCyclic.ordinaryIntDigit, ih]
      norm_cast

theorem ordinary_cost (a : ℤ) (bits : List Bool) :
    (ordinaryWithCost a bits).2 ≤ 10 * (bits.length + 1) ^ 2 := by
  induction bits with
  | nil => simp [ordinaryWithCost]
  | cons b bs ih =>
      simp only [ordinaryWithCost, ClassicalCompactChoice.powerTwo_cost, List.length_cons]
      nlinarith

def digitWithCost (a : ℤ) (radix : ℕ) : List (Bool × ℤ) × ℕ :=
  let size := sizeWithCost (radix - 1)
  let bits := FixedPredicateExecution.encodeWithCost size.1 (radix - 1)
  let values := ordinaryWithCost a bits.1
  (values.1, size.2 + bits.2 + values.2 + 4)

theorem digit_value (a : ℤ) (radix : ℕ) :
    (digitWithCost a radix).1 = CountingCyclic.ordinaryIntDigit a
      (CountingEncoding.encodeBits (radix - 1).size (radix - 1)) := by
  simp only [digitWithCost, size_value, FixedPredicateExecution.encode_output, ordinary_value]

theorem digit_cost (a : ℤ) (radix : ℕ) :
    (digitWithCost a radix).2 ≤ 32 * ((radix - 1).size + 1) ^ 2 := by
  have hs := size_cost (radix - 1)
  have hv := ordinary_cost a (FixedPredicateExecution.encodeWithCost (sizeWithCost (radix - 1)).1 (radix - 1)).1
  rw [FixedPredicateExecution.encode_output, size_value, CountingEncoding.encodeBits_length] at hv
  simp only [digitWithCost, FixedPredicateExecution.encode_work, size_value, FixedPredicateExecution.encode_output]
  nlinarith

variable {X : Type*} {f : X → ℤ}

def construct (D : Description X f) : CountingBitAdditive.Program × ℕ :=
  let entries := List.ofFn (fun j => digitWithCost (D.weight j) (D.radix j))
  (entries.map Prod.fst, (entries.map Prod.snd).sum + 3 * D.dimension)

theorem construct_value (D : Description X f) :
    (construct D).1 = CountingOrdinaryBridge.descriptionProgram D := by
  simp only [construct, List.map_ofFn, Function.comp_def, digit_value,
    CountingOrdinaryBridge.descriptionProgram, CountingOrdinaryBridge.program,
    CoreCountingTransport.descriptionInput, CoreCountingTransport.input, List.map_ofFn, Function.comp_def]

theorem construct_cost (D : Description X f) (B : ℕ) (hb : ∀j, (D.radix j - 1).size ≤ B) :
    (construct D).2 ≤ 40 * D.dimension * (B + 1) ^ 2 := by
  have hs : (∑ j, (digitWithCost (D.weight j) (D.radix j)).2) ≤ D.dimension * (32 * (B + 1) ^ 2) := by
    calc
      _ ≤ ∑ _j : Fin D.dimension, (32 * (B + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (digit_cost _ _).trans (by gcongr; exact hb j)
      _ = _ := by simp
  have hp : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hm := Nat.mul_le_mul_left D.dimension hp
  simp only [construct, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  nlinarith

end PESS.ClassicalOrdinaryProgram
