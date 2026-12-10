import Analysis.IntegerHeadlineThreshold
import Historical.IntegerHeadlineBatches

/-! Dense branch with parameters computed from visible lengths. All block
sizes use one common upper bound on their radius. -/
namespace PESS.IntegerHeadlineDense
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerHeadlineBatches ConcreteDense
open PaperBirthday PivotAccess PESSProof.Dictionary DenseBin ResidueFamily PrimeHash

def trialCap (n m bits : ℕ) :=
  (4 * 80 * 32000 * (width m bits)^2 * bucketCap m bits * (m+1) * (64*(2*n+1)^2)) *
    2^budgetBits n + 1

/-- All trial keys, including unsuccessful keys, use at most this many raw
draws per tape. Even the choice of threshold is independent of the excess. -/
theorem draw_cap (n m bits : ℕ) :
    samples m bits (radiusCap (block n m)) (block n m) (threshold n m) ≤ trialCap n m bits := by
  obtain ⟨pos,p₁,p₂⟩ := usable n m
  have t := dense_draw_budget m bits (radiusCap (block n m)) _ _ _ pos p₁ p₂
  have hr : 2^(radiusCap (block n m)) * 2^((n+1)/2-budgetBits n) ≤ 4*2^budgetBits n := by
    have hh : block n m ≤ 2 * budgetBits n := min_le_right .. 
    rw [← pow_add, show 4=2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := radius_cap_exponent n (block n m) hh; omega)
  apply t.trans
  dsimp only [trialCap,addressLoss,ratioCap]
  apply Nat.add_le_add_right
  calc
    _ = (80*32000*(width m bits)^2*bucketCap m bits*(m+1)*(64*(2*n+1)^2)) *
        (2^(radiusCap (block n m))*2^((n+1)/2-budgetBits n)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hr).trans_eq (by ring)

abbrev radii (n : ℕ) (weights : List ℕ) (i : Fin (block n weights.length + 1)) :=
  IntegerHeadlineBudget.radius i.val
abbrev excess (weights : List ℕ) :=
  (inputs weights).card - ((inputs weights).image (pivotKey weights)).card

/-- The concrete dense experiment from the original-size structural bounds:
two measured address tapes, ordinary sort and scan, bounded repetition, and
an explicit per-tape draw cap. A positive short test already gives a witness,
so this branch is entered only after all short tests return none. -/
theorem with_visible_parameters (n : ℕ) (ws : List ℕ)
    (tested : ∀ i, balancedTest (ws.take i.val) (radii n ws i) = none)
    (first : (2^ws.length)^2 ≤ 64^2*(2*n+1)^2*2^n*excess ws)
    (second : (2^ws.length)^2*(2^budgetBits n)^2 ≤ 64^2*(2*n+1)^4*2^n*(excess ws)^2) :
    let h := block n ws.length
    let d := radii n ws
    let k := samples ws.length ws.sum.size (radiusCap h) h (threshold n ws.length)
    ∃ valid : ∀ i, d i ≤ (ws.take i.val).length,
      let B := fun i => (arms ws h d valid tested i).flatPlan
      let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h+1))) (fun i => (B i).trialLaw k)
      let ok := fun hist : Σ i, (B i).History k => ∃ z,
        (finish (B hist.1) k (pivotKey ws) hist.2).1 = some z ∧
        z.1 ∈ inputs ws ∧ z.2 ∈ inputs ws ∧ z.1 ≠ z.2 ∧ pivotKey ws z.1 = pivotKey ws z.2
      let E := DenseAlgorithmRejection.cappedReject law ok (2*(100*(1+hashLoss ws.length ws.sum.size)*(h+1)))
      (2:ℝ)/3 ≤ DenseAlgorithmLaw.success E ∧ (∀ hist, E.weight (some hist) ≠ 0 → ok hist) ∧
        k ≤ trialCap n ws.length ws.sum.size ∧
        ∀ hist : Σ i,(B i).History k, (finish (B hist.1) k (pivotKey ws) hist.2).2 ≤
          (5*(Nat.log2 (2*k)+1)+1)*(2*k) := by
  let h := block n ws.length
  have bound : h ≤ ws.length := min_le_left ..
  have valid (i : Fin (h+1)) : radii n ws i ≤ (ws.take i.val).length := by
    have a := (radius_bounds i.val).1
    have b := i.isLt
    rw [List.length_take,min_eq_left (by omega)]
    dsimp only [radii]; omega
  have r (i : Fin (h+1)) : radii n ws i ≤ radiusCap h := radius_le_cap i.val h (by omega)
  obtain ⟨a,b,c⟩ := repeated_dense_sorted ws h (radiusCap h) (threshold n ws.length) bound _ valid r
    tested (usable ..).1 (within_excess _ _ _ first second)
  exact ⟨valid,a,b,draw_cap ..,c⟩

end PESS.IntegerHeadlineDense
