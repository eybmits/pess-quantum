import Analysis.QRACMIntegerExecution
import Historical.IntegerFiniteWork

/-! Count the deterministic double scan actually used before the uniform
far cutoff. Its constant is large and independent of the input. -/
namespace PESS.QRACMFinitePrefix
open IntegerFiniteWork IntegerShortWork IntegerHeadlinePrimary IntegerStructure
open DenseBin DenseAlgorithmLaw

def comparisonCap (m : ℕ) := 4*m+6
def rowCap (m : ℕ) := (comparisonCap m+1)*2^m+3
def timeCap (m : ℕ) := (rowCap m+1)*2^m+1+(4*m+1)*2^m+4*(m+1)^2+2

theorem scan_bound {n m : ℕ} (a : Fin n → ℕ) (short : n≤m) : (IntegerFiniteWork.run a).2≤timeCap m := by
  let ws := List.ofFn a
  let xs := (domain n).1
  have len : xs.length=2^n := by simp [xs,domain_value,PESSProof.Integer.masks_length]
  have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) short
  have row (x : List Bool) (hx : x∈xs) : (batch ws xs x).2≤rowCap m := by
    have hl : x.length=n := (PESSProof.Integer.mem_masks_iff n x).mp (domain_value n ▸ hx)
    have each (y : List Bool) : (check ws x y).2≤comparisonCap m := by
      have hx := sumKey_work ws x; have hy := sumKey_work ws y
      change (sumKey ws x).2+(sumKey ws y).2+2*x.length+4≤4*m+6
      simp only [ws,List.length_ofFn] at *; omega
    have H := first_cost (check ws x) xs (comparisonCap m) (fun y _ => each y)
    rw [len] at H
    have M := Nat.mul_le_mul_left (comparisonCap m+1) cap
    change (first (check ws x) xs).2+2≤_; unfold rowCap; omega
  have H := first_cost (batch ws xs) xs (rowCap m) row
  rw [len] at H
  have inner := H.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) 1)
  have dom := (domain_work n).trans (Nat.mul_le_mul (by omega : 4*n+1≤4*m+1) cap)
  have square := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) 2)
  change (first (batch ws xs) xs).2+(domain n).2+4*(n+1)^2+2≤_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add inner dom) square) 2

/-- The probability theorem and counted computation agree on the original indices. -/
theorem execution {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) (small : n<5120) :
    QRACMIntegerExecution.run a promise = pureLaw (IntegerFiniteWork.run a).1 ∧
    (IntegerFiniteWork.run a).2≤timeCap 5120 ∧
    ∃ xy,(IntegerFiniteWork.run a).1=some xy ∧ xy.1≠xy.2 ∧
      IntegerStructure.value a xy.1=IntegerStructure.value a xy.2 := by
  rw [IntegerFiniteWork.run_value]
  refine ⟨?_,scan_bound a small.le,IntegerFiniteRun.output_correct a promise⟩
  simp only [QRACMIntegerExecution.run,not_le_of_gt small,↓reduceDIte,QRACMFiniteScan.output]

end PESS.QRACMFinitePrefix
