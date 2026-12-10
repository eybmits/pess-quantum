import Analysis.QRACMNear
import Historical.IntegerInputWork
import Analysis.FiniteAbelianPolynomial

/-! The integer near/far decision reads a sorted array of original records,
computes its deviation, and forms the public dyadic threshold by doubling. -/
namespace PESS.QRACMIntegerDispatch
open IntegerPermutation IntegerStructure ClassicalStructuralArithmetic FiniteAbelianPolynomial IntegerHeadlineStructure
noncomputable section

def power : ℕ → ℤ × ℕ
  | 0 => (1,1)
  | k+1 => let t := power k; (2*t.1,t.2+2)

theorem power_spec (k : ℕ) : (power k).1=2^k ∧ (power k).2=2*k+1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k h =>
    simp only [power,h.1,h.2,pow_succ]; constructor <;> ring

def test {n : ℕ} (a : Fin n → ℕ) :=
  let table := IntegerInputWork.prepare a
  let d := deviation (IntegerHeadlineStructure.two n) (IntegerInputWork.read table)
  let threshold := power (4*n)
  let square := d.value*d.value
  (decide (square*square*d.value≤threshold.1),table.work+d.cost+threshold.2+5)

def overhead (n : ℕ) := 5*(n+1)*n+4*n+n*(3*n+11)+8*n+6

theorem spec {n : ℕ} (a : Fin n → ℕ) :
    ((test a).1=true ↔ distance (IntegerKey.weights (sorted a) n)^5≤(2:ℤ)^(4*n)) ∧ (test a).2≤overhead n := by
  let d := deviation (two n) (IntegerInputWork.sortedRead a)
  have E : d.value=distance (IntegerKey.weights (sorted a) n) := by
    dsimp only [d]; rw [deviation_value,IntegerInputWork.sortedRead_eq,binary_distance]
  have S := IntegerInputWork.prepare_work a
  have D := deviation_cost (IntegerHeadlineStructure.two n) (IntegerInputWork.sortedRead a)
  have L := Nat.log2_le_self n
  have K := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 5 (Nat.add_le_add_right L 1))
  have P := power_spec (4*n)
  constructor
  · change decide (d.value*d.value*(d.value*d.value)*d.value≤(power (4*n)).1)=true ↔ _
    rw [decide_eq_true_eq,P.1,show d.value*d.value*(d.value*d.value)*d.value=d.value^5 by ring]
    exact Iff.of_eq (congrArg (fun x : ℤ=>x^5≤(2:ℤ)^(4*n)) E)
  · change (IntegerInputWork.prepare a).work+d.cost+(power (4*n)).2+5≤_
    change d.cost≤_ at D
    unfold overhead; rw [P.2]; omega

end
end PESS.QRACMIntegerDispatch
