import Historical.ConcreteDense
import Mathlib.Data.Nat.Sqrt

/-! An explicit integer sample count for a promised lower bound on deficit.
The count uses integer division and an integer square root. -/
namespace PESS.ConcreteDense
open ConcreteDictionary ResidueFamily PivotAccess PESSProof.Dictionary PaperBirthday DenseBin PrimeHash

def samples (n D radius h₀ Δ : ℕ) :=
  let numerator := 20*(addressLoss n D radius*2^n)*(2*(n+1))
  let denominator := (min (2^h₀*Δ) (Δ^2)).sqrt
  numerator/denominator + 1

theorem sample_budget (n D radius h₀ Δ : ℕ) (hΔ : 0<Δ) :
    let k := samples n D radius h₀ Δ
    let A := 400*((addressLoss n D radius:ℝ)*2^n)^2*(2*((n:ℝ)+1))^2
    A ≤ (k:ℝ)^2*((2^h₀:ℕ):ℝ)*Δ ∧ A ≤ (k:ℝ)^2*(Δ:ℝ)^2 := by
  let X := 20*(addressLoss n D radius*2^n)*(2*(n+1))
  let m := min (2^h₀*Δ) (Δ^2)
  let s := m.sqrt
  let k := samples n D radius h₀ Δ
  have ps : 0<s := Nat.sqrt_pos.mpr (lt_min (by positivity) (by positivity))
  have lo : X ≤ s*k := (Nat.lt_mul_div_succ X ps).le
  have sqbound : X^2 ≤ k^2*m := by
    calc X^2 ≤ (s*k)^2 := Nat.pow_le_pow_left lo 2
         _ = k^2*s^2 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' m)
  have bound (z : ℕ) (hz : m≤z) : X^2 ≤ k^2*z := sqbound.trans (Nat.mul_le_mul_left _ hz)
  have convert_to_real (z : ℕ) (hz : m≤z) : (X:ℝ)^2 ≤ (k:ℝ)^2*z := by exact_mod_cast bound z hz
  have one := convert_to_real _ (min_le_left (2^h₀*Δ) (Δ^2))
  have two := convert_to_real _ (min_le_right (2^h₀*Δ) (Δ^2))
  have eq : (X:ℝ)^2 = 400*((addressLoss n D radius:ℝ)*2^n)^2*(2*((n:ℝ)+1))^2 := by
    dsimp [X]; push_cast; ring
  rw [eq,Nat.cast_mul,← mul_assoc] at one
  rw [eq,Nat.cast_pow] at two
  exact ⟨one,two⟩

/-- The only distributional-instance assumption is a certified positive
lower bound Δ on the actual deficit. The algorithm uses this bound in the
sample count and needs no exact tier, multiplicity or prime statistics. -/
theorem concrete_dense_samples (weights : List ℕ) (h₀ maxRadius Δ : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length) (radii : ∀ i,d i≤maxRadius)
    (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card) :
    let B := fun i => (arms weights h₀ d valid tested i).flatPlan
    let k := samples weights.length weights.sum.size maxRadius h₀ Δ
    1/(100*(1+(hashLoss weights.length weights.sum.size:ℝ)))/((h₀:ℝ)+1) ≤
      (mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
        (fun i => (B i).trialLaw k)).mass
        (fun h => (B h.1).validIn (inputs weights) k (pivotKey weights) h.2) := by
  have h := sample_budget weights.length weights.sum.size maxRadius h₀ Δ hΔ
  exact concrete_dense_integer weights h₀ maxRadius Δ _ hrange d valid radii tested hΔ deficit h.1 h.2

end PESS.ConcreteDense
