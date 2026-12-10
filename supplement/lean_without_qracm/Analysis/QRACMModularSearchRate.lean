import Analysis.QRACMSectorBudget
import Analysis.QRACMRecovery
import Analysis.QRACMConcretePolynomialDraw

/-! At the actual shortest reduced prefix, the two witness searches use at
most a polynomial times q^(11/40) iterations, including an odd-sized prefix. -/
namespace PESS.QRACMModularSearchRate
open SearchExecution QRACMRecovery FiniteAbelianPolynomial
noncomputable section

def W (ell : ℕ) := ConcreteDense.width ell (2*ell)
def factor (ell : ℕ) := 128*((ell+1)*(4000*W ell*(8*W ell))+1)

theorem polynomial : Bounded factor := by
  let V := variable_bound
  have K : Bounded W := bound_of% 1000*(1+3*(V+1)*(2*V))
  exact bound_of% 128*((V+1)*(4000*K*(8*K))+1)

theorem prefix_rate {ell q : ℕ} (shortest : 2^ell≤2*q) :
    (2:ℝ)^((11:ℝ)*(ell+1)/40)≤4*(q:ℝ)^((11:ℝ)/40) := by
  have p : (2:ℝ)^(ell+1)≤4*(q:ℝ) := by exact_mod_cast (show (2:ℕ)^(ell+1)≤4*q by rw [pow_succ]; omega)
  calc
    _ = ((2:ℝ)^(ell+1))^((11:ℝ)/40) := by
      rw [←Real.rpow_natCast (2:ℝ) (ell+1),←Real.rpow_mul (by norm_num)]; push_cast; ring_nf
    _ ≤ (4*(q:ℝ))^((11:ℝ)/40) := Real.rpow_le_rpow (by positivity) p (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity)]
      gcongr
      calc (4:ℝ)^((11:ℝ)/40) ≤ (4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
           _ = _ := Real.rpow_one 4

theorem iterations (ws os : List ℕ) (q : ℕ) [NeZero q] (reduced : ∀ a∈ws++os,a<q)
    (small : q<2^(ws.length+os.length)) (shortest : 2^(ws.length+os.length)≤2*q)
    (left : ws.length≤os.length+1) (right : os.length≤ws.length+1) :
    let ell := ws.length+os.length
    let d := ws.length/10
    let w := SmallSchedule.w ws d
    (searchCap (Addresses ws os d q w (4000*w)):ℝ) ≤ (factor ell:ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  intro ell d w
  have H := neighbour_search_iterations ws os q w (4000*w) (NeZero.pos q) reduced right left
  have spread := QRACMSectorBudget.span reduced small
  have sumSize := (Nat.size_le_size (Nat.le_add_right ws.sum os.sum)).trans spread
  have wfit : w≤W ell := by
    apply (ConcretePrimes.cap_in_input_bits (h:=ws.length) (d:=d) ws.sum.size).trans
    unfold W ConcreteDense.width
    gcongr
    exact Nat.le_add_right ..
  let k := (ell+1)*(4000*w*(8*w))
  have squ : Real.sqrt (k:ℝ) ≤ (k:ℝ)+1 := by
    have h := Real.sq_sqrt (Nat.cast_nonneg k : 0≤(k:ℝ)); nlinarith [sq_nonneg ((k:ℝ)-1)]
  have widen : k≤(ell+1)*(4000*W ell*(8*W ell)) := by dsimp only [k]; gcongr
  have R := prefix_rate shortest
  change _ ≤ 32*Real.sqrt (k:ℝ)*(2:ℝ)^((11:ℝ)*(ell+1)/40) at H
  apply H.trans
  calc
    _ ≤ (32*((((ell+1)*(4000*W ell*(8*W ell)):ℕ):ℝ)+1))*(4*(q:ℝ)^((11:ℝ)/40)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (squ.trans (add_le_add (Nat.cast_le.mpr widen) (le_refl _))) (by norm_num))
        R (by positivity) (by positivity)
    _ = _ := by unfold factor; push_cast; ring

end
end PESS.QRACMModularSearchRate
