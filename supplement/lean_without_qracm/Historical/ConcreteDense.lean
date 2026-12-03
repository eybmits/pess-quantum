import Historical.ConcreteDenseBounds
import Historical.ResidueFamilyDense

/-! An actual dense birthday trial with its two sieve pools, padding to
4·2^h targets, and polynomial overhead for its bounded addresses. -/
namespace PESS.ConcreteDense
open ConcreteDictionary ResidueFamily PivotAccess PESSProof.Dictionary PaperBirthday DenseBin PrimeHash

def arms (weights : List ℕ) (h₀ : ℕ) (d : Fin (h₀+1) → ℕ)
    (valid : ∀ i,d i ≤ (weights.take i.val).length)
    (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (i : Fin (h₀+1)) := make (weights.take i.val) (weights.drop i.val) (d i) (valid i) (tested i)

/-- In the branch with no short relation, both an integer deficit and the
two birthday sample inequalities suffice. No numerical hash, coverage or
address bound is an input. The probability is inverse-polynomial in n and
the total weight's bit length, independently of the radius. -/
theorem concrete_dense_integer (weights : List ℕ) (h₀ maxRadius Δ k : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length) (radii : ∀ i,d i≤maxRadius)
    (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card)
    (samples₁ : 400*((addressLoss weights.length weights.sum.size maxRadius:ℝ)*2^weights.length)^2*
      (2*((weights.length:ℝ)+1))^2 ≤ (k:ℝ)^2*((2^h₀:ℕ):ℝ)*Δ)
    (samples₂ : 400*((addressLoss weights.length weights.sum.size maxRadius:ℝ)*2^weights.length)^2*
      (2*((weights.length:ℝ)+1))^2 ≤ (k:ℝ)^2*(Δ:ℝ)^2) :
    let B := fun i => (arms weights h₀ d valid tested i).flatPlan
    1/(100*(1+(hashLoss weights.length weights.sum.size:ℝ)))/((h₀:ℝ)+1) ≤
      (mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
        (fun i => (B i).trialLaw k)).mass
        (fun h => (B h.1).validIn (inputs weights) k (pivotKey weights) h.2) := by
  let C := arms weights h₀ d valid tested
  let H : ℝ := addressLoss weights.length weights.sum.size maxRadius
  let V : ℝ := hashLoss weights.length weights.sum.size
  have hl (i : Fin (h₀+1)) : i.val≤weights.length := by omega
  have tl (i : Fin (h₀+1)) : (weights.take i.val).length=i.val := by
    simp [List.length_take,Nat.min_eq_left (hl i)]
  have ta (i : Fin (h₀+1)) : ((C i).cap:ℝ) ≤ 4*((2^i.val:ℕ):ℝ) := by
    change ((4*2^(weights.take i.val).length:ℕ):ℝ) ≤ _
    rw [tl]; push_cast; rfl
  have ah (i : Fin (h₀+1)) : ((C i).addressSize:ℝ)*((2^i.val:ℕ):ℝ) ≤ H*2^weights.length := by
    have add := List.take_append_drop i.val weights
    have ln : (weights.take i.val).length+(weights.drop i.val).length=weights.length := by
      simpa only [List.length_append] using congrArg List.length add
    have sm : (weights.take i.val).sum ≤ weights.sum := by
      have hs := congrArg List.sum add
      rw [List.sum_append] at hs
      omega
    have hh := address_bound (weights.take i.val) (weights.drop i.val) (d i) weights.length
      weights.sum.size maxRadius (valid i) (tested i) (by rw [tl]; exact hl i) (Nat.size_le_size sm) (radii i)
    rw [ln,tl] at hh
    dsimp only [C,arms,H]
    exact_mod_cast hh
  have ha (i : Fin (h₀+1)) : ((weights.sum.size:ℝ)/(C i).P.card)*((weights.sum.size:ℝ)/(C i).R.card)
      ≤ V/((2^i.val:ℕ):ℝ) := by
    have hh := hash_bound (weights.take i.val) (weights.drop i.val) (d i) weights.length
      weights.sum.size (valid i) (tested i) (by rw [tl]; exact hl i)
    simpa only [tl,C,arms,V] using hh
  have result := dense_integer weights h₀ Δ k C hΔ deficit H 4 V (by norm_num) (by dsimp [V]; positivity)
    ah ta ha (by simpa only [show (100:ℝ)*4=400 by norm_num,H] using samples₁)
      (by simpa only [show (100:ℝ)*4=400 by norm_num,H] using samples₂)
  simpa only [show (25:ℝ)*4=100 by norm_num] using result

end PESS.ConcreteDense
