import Analysis.QRACMPhysicalSetup
import Analysis.QRACMPhysicalTape

/-! Classical preparation and storage across the two tapes of half tables
on the same prefix as the coherent recovery. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared FiniteAbelianPolynomial WindowCappedPivot WindowCappedTables WindowCappedCoverage
open DenseAlgorithmTape
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def tablesFactor (n : ℕ) := (n+1)*(setupFactor n*scaleFactor n+setupFactor n*scaleFactor n)
theorem tables_poly : Bounded tablesFactor := by
  let V := variable_bound
  let P := setup_poly
  let T := scale_poly
  exact bound_of% (V+1)*(P*T+P*T)

variable (l r : List ℕ)
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
variable (t : Tape (Seeds l r (l.length/10) (r.length/10)) (l.length+r.length+1))

/-- The charge includes setup, two copies of referenced table records,
and the sieve that supports each measured prime draw. -/
def tables :=
  ∑ i : Fin (n₀+1), (setupWork l (select t i).1 + setupWork r (select t i).2)

def cells :=
  ∑ i : Fin (n₀+1), (2*bankRecords l d₁ (select t i).1 + 2*bankRecords r d₂ (select t i).2)

theorem cells_le : cells l r t ≤ tables l r t := by
  exact Finset.sum_le_sum fun _ _ => Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem tables_bound (q : ℕ) (red : ∀ a∈l++r,a<q) (small : q<2^n₀) (shortest : 2^n₀≤2*q)
    (h₁ : l.length≤r.length) (h₂ : r.length≤l.length+1) :
    (tables l r t:ℝ) ≤ (tablesFactor n₀:ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  have sm := QRACMSectorBudget.span red small
  have L := setup_le l n₀ (Nat.le_add_right ..) ((Nat.size_le_size (Nat.le_add_right ..)).trans sm)
  have R := setup_le r n₀ (Nat.le_add_left ..) ((Nat.size_le_size (Nat.le_add_left ..)).trans sm)
  have A := scale_le l.length n₀ q (Nat.le_add_right ..) (by omega) shortest
  have B := scale_le r.length n₀ q (Nat.le_add_left ..) (by omega) shortest
  have sum : tables l r t ≤ (n₀+1)*(setupFactor n₀*scale l.length+setupFactor n₀*scale r.length) := by
    calc
      _ ≤ ∑ _ : Fin (n₀+1), (setupFactor n₀*scale l.length+setupFactor n₀*scale r.length) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add (L (select t i).1) (R (select t i).2)
      _ = _ := by simp
  apply (Nat.cast_le (α:=ℝ)).mpr sum |>.trans
  push_cast
  let u := (scaleFactor n₀:ℝ)*(q:ℝ)^((11:ℝ)/40)
  calc
    _ ≤ ((l.length:ℝ)+r.length+1)*((setupFactor n₀:ℝ)*u+setupFactor n₀*u) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left A (by positivity))
        (mul_le_mul_of_nonneg_left B (by positivity))) (by positivity)
    _ = _ := by unfold tablesFactor u; push_cast; ring

end
end PESS.QRACMPhysicalBudget
