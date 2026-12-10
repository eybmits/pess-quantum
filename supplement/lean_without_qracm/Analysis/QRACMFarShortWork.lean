import Analysis.QRACMFarBudget
import Historical.IntegerShortWork

/-! Classical short-relation search at the QRACM radius. The counted
constructor returns the same first outcome used in the far draw. -/
namespace PESS.QRACMFarShortWork

open PESSProof.Dictionary IntegerHeadlineBudget IntegerShortWork

private theorem cut_budget_tenth (ws : List ℕ) (cutIndex : ℕ) :
    cutTreeBudget ws (ws.length/10) cutIndex ≤ 4 * 2^((ws.length+1)/2) := by
  let h := ws.length
  let d := h/10
  have large := signedVolume_bound ((h+1)/2) d (by dsimp [d]; omega)
  have small := signedVolume_bound (h/2) d (by
    dsimp [d]
    omega)
  have base := cutTreeBudget_le ws (ws.length/10) cutIndex
  change _ ≤ 4*2^((h+1)/2)
  change signedVolume (h/2) d ≤ 2^(h/2) at small
  have hpow : (2:ℕ)^(h/2)≤2^((h+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only [h,d] at *
  omega

def shortCoeff (h b : ℕ) :=
  (h+1)*(4*(7*h+b+18)+8*h+17)+h+3

/-- All counted generation and trie work of the actual short test. -/
theorem short_work (ws : List ℕ) :
    (test ws (ws.length/10)).2 ≤ shortCoeff ws.length ws.sum.size * 2^((ws.length+1)/2) := by
  let h := ws.length
  let S := 2^((h+1)/2)
  let F := 7*h+ws.sum.size+18
  have hS : 1≤S := Nat.one_le_pow _ _ (by decide)
  let action (t : ℕ) := let k := cutRun ws (ws.length/10) t
                        (k.1.map (fun lr => uncut t lr.1 lr.2), k.2+2*h+2)
  have hcut (t : ℕ) : (action t).2 ≤ 4*F*S+8*h+16 := by
    have core := cut_work ws (ws.length/10) t
    have budget := cut_budget_tenth ws t
    have mb := Nat.mul_le_mul_left F budget
    dsimp only [action,h,F,S] at *
    nlinarith only [core,mb]
  have hfirst := first_cost action (List.range (h+1)) _ (fun t _ => hcut t)
  rw [List.length_range] at hfirst
  change (first action (List.range (h+1))).2+h+2 ≤ _
  change _ ≤ ((h+1)*(4*F+8*h+17)+h+3)*S
  have hs₁ := Nat.mul_le_mul_left ((h+1)*(8*h+17)) hS
  have hs₂ := Nat.mul_le_mul_left (h+3) hS
  nlinarith only [hfirst,hs₁,hs₂]

theorem short_exponent (ws : List ℕ) (n : ℕ) (width : ws.length≤QRACMFarBudget.block n) :
    ((test ws (ws.length/10)).2:ℝ) ≤
      (2*(shortCoeff ws.length ws.sum.size:ℝ))*2^(11*(n:ℝ)/50) := by
  have b : QRACMFarBudget.block n*5≤2*n := Nat.div_mul_le_self (2*n) 5
  have hx : ((ws.length+1)/2:ℕ)*5 ≤ n+5 := by omega
  have hx' : (((ws.length+1)/2:ℕ):ℝ)*5 ≤ (n:ℝ)+5 := by exact_mod_cast hx
  have hbase : (2:ℝ)^((ws.length+1)/2:ℕ)≤2*2^(11*(n:ℝ)/50) := by
    calc
      _ = (2:ℝ)^(((ws.length+1)/2:ℕ):ℝ) := (Real.rpow_natCast ..).symm
      _ ≤ (2:ℝ)^(1+11*(n:ℝ)/50) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  have work : ((test ws (ws.length/10)).2:ℝ)≤
      (shortCoeff ws.length ws.sum.size:ℝ)*(2:ℝ)^((ws.length+1)/2:ℕ) := by
    exact_mod_cast short_work ws
  exact work.trans ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring))

end PESS.QRACMFarShortWork
