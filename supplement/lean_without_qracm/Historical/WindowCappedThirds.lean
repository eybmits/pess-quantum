import Historical.WindowCappedSigns
import PESS.KernelCompactExecutionBounds
import Mathlib.Order.Interval.Finset.Fin

/-! Literal ternary prefix-table size and search population at the one-third
split for each forced-sign instance. -/
namespace PESS.WindowCappedThirds
open WindowCappedSigns CompactBoxSplit KernelStructure StabilityProfile

def index {m : ℕ} (k : Fin m) : Fin m := ⟨m/3,by have := k.isLt; omega⟩
def scale (m : ℕ) : ℕ := 3^((m+2)/3)

private theorem prod_cap {m : ℕ} (k : Fin m) (s : Finset (Fin m)) :
    ∏ j ∈ s, radix k j ≤ 3^s.card := by
  calc _ ≤ ∏ _ ∈ s, (3:ℕ) := Finset.prod_le_prod (fun j _ => by unfold radix; split <;> decide)
       _ = _ := by simp

theorem populations {m : ℕ} (k : Fin m) :
    let d := radix k
    let i := index k
    place d i ≤ scale m ∧ Fintype.card (Right d i 1) ≤ 4*(scale m)^2 ∧
      boxPopulation d ≤ 2^(2*m) ∧ place d i ≤ boxPopulation d := by
  intro d i
  have leftSize : place d i ≤ 3^i.val := by
    have z := prod_cap k (Finset.Iio i)
    rw [Fin.card_Iio] at z
    unfold place
    rw [show (Finset.univ.filter fun j : Fin m => j < i) = Finset.Iio i by ext j; simp]
    exact z
  have last : suffix d i ≤ 3^(m-1-i.val) := by
    have z := prod_cap k (Finset.Ioi i)
    rw [Fin.card_Ioi] at z
    unfold suffix
    rw [show (Finset.univ.filter fun j : Fin m => i < j) = Finset.Ioi i by ext j; simp]
    exact z
  have id : i.val=m/3 := rfl
  have c : d i≤3 := by dsimp only [d,radix]; split <;> decide
  have pop := prod_cap k Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at pop
  refine ⟨leftSize.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_,?_⟩
  · rw [right_population,Nat.div_one]
    apply Nat.mul_le_mul (by omega)
    apply last.trans
    unfold scale
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [pow_mul]
    exact pop.trans (Nat.pow_le_pow_left (by decide : 3≤2^2) m)
  · rw [population_factor d i]
    have di := positive k i
    have suff : 0<suffix d i := Finset.prod_pos (fun j _ => positive k j)
    calc place d i ≤ place d i*d i := by simpa using Nat.mul_le_mul_left (place d i) di
         _ ≤ place d i*d i*suffix d i := Nat.le_mul_of_pos_right _ suff

theorem cap {m : ℕ} (k : Fin m) [Nonempty (Right (radix k) (index k) 1)] :
    SearchExecution.searchCap (Right (radix k) (index k) 1) ≤ 64*scale m := by
  let R := Right (radix k) (index k) 1
  have size : (Fintype.card R:ℝ) ≤ (2*(scale m:ℝ))^2 := by
    have n := (populations k).2.1
    calc _ ≤ (4:ℝ)*(scale m:ℝ)^2 := by exact_mod_cast n
         _ = _ := by ring
  have root := (Real.sqrt_le_iff).mpr ⟨by positivity,size⟩
  have it := SearchExecution.search_cap_bound (X:=R)
  have bound : (SearchExecution.searchCap R:ℝ) ≤ 64*(scale m:ℝ) := by linarith
  exact_mod_cast bound

end PESS.WindowCappedThirds
