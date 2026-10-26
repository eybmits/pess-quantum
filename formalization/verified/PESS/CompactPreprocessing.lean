module

public import PESS.CompactEnumerationCost
public import PESS.ClassicalCompactPostprocess
public import PESS.CountedDictionaryCost

@[expose] public section

/-!
# Concrete modular compact-table preparation

The left tuples are decoded from their compact ranks.  Balanced merge sort
executes the modular weighted-sum routine at every key comparison; the
adjacent scan and the array writes are charged by the same construction.
-/

namespace PESS.CompactPreprocessing

open CarryCore CompactBoxSplit ClassicalCoordinates KernelStructure

variable {m q : ℕ} [NeZero q]

def keyWithCost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (x : LowDigits d i h) : ℤ × ℕ :=
  let r := ClassicalCompactPostprocess.modularValue a x.val
  (r.value, r.cost)

theorem key_output (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (hh : 0 < h) (x : LowDigits d i h) :
    (keyWithCost d a i h x).1 = ModularBoxSchedule.code ((split d a i h hh).leftKey x) := by
  simp only [keyWithCost, ClassicalCompactPostprocess.modularValue_value,
    ModularBoxSchedule.code, split]

theorem key_cost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (x : LowDigits d i h) : (keyWithCost d a i h x).2 = 7*m+3 :=
  ClassicalCompactPostprocess.modularValue_cost a x.val

def prepareWithCost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) :
    SortedDictionary.Prepared (LowDigits d i h) × ℕ :=
  let entries := CompactEnumerationCost.enumerateWithCost d i h
  let prepared := CountedDictionaryCost.prepareWithCost (keyWithCost d a i h) entries.1
  (prepared.1, entries.2+prepared.2)

theorem prepare_output (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (hh : 0 < h) : (prepareWithCost d a i h).1 =
    CompactDictionary.prepared (split d a i h hh) ModularBoxSchedule.code (leftInputs d i h) := by
  simp only [prepareWithCost, CountedDictionaryCost.prepare_spec,
    CompactEnumerationCost.enumerate_output, key_output d a i h hh, CompactDictionary.prepared]

theorem prepare_cost (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) :
    (prepareWithCost d a i h).2 ≤
      200*(m+1)^2*((place d i*h).log2+1)*(place d i*h) := by
  have he := CompactEnumerationCost.enumerate_cost d i h
  have hs := CountedDictionaryCost.prepare_overhead (keyWithCost d a i h) (7*m+3)
    (fun x => (key_cost d a i h x).le) (leftInputs d i h)
  have hb := DenseAlgorithmDictionaryCost.prepare_work (fun x => (keyWithCost d a i h x).1)
    (leftInputs d i h)
  have hb' := Nat.mul_le_mul_left (2*(7*m+3)+1) hb
  have hs' := hs.trans hb'
  rw [leftInputs_length] at hs'
  have hc : 10*(m+1)^2+(2*(7*m+3)+1)*7 ≤ 200*(m+1)^2 := by nlinarith
  have hlog : 1 ≤ (place d i*h).log2+1 := by omega
  have he' := Nat.mul_le_mul_left (10*(m+1)^2*(place d i*h)) hlog
  have htotal := Nat.mul_le_mul_right (((place d i*h).log2+1)*(place d i*h)) hc
  simp only [prepareWithCost, CompactEnumerationCost.enumerate_output]
  nlinarith

end PESS.CompactPreprocessing
