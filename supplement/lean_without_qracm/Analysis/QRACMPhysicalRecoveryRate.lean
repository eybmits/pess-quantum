import Analysis.QRACMPhysicalStageRate

/-! The measured sampler's complete recovery-stage counters, including
the two ticket layers and the shared physical marker registers. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared FiniteAbelianPolynomial WindowCappedPivot WindowCappedTables
open WindowCappedCoverage SearchExecution NumericSamplerResources DenseAlgorithmTape
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def copies (n : ℕ) := 20*(n+3)
def gateBody (n : ℕ) := 4000*(markerSteps n+5)*(markerWidth n+1)^2*(markerSteps n+1)
def diffuse (n : ℕ) := 2*ticket n+252000*(ticket n+1)^2+5
def choose (n : ℕ) := 12*((copies n+copies n)*n+1+copies n*(3*n))+2*n
def markerBits (n : ℕ) := 2*(n+1)*(200*(markerSteps n+5)*(markerWidth n+1)^2*(markerSteps n+1)+54)
def recoveryFactor (n : ℕ) :=
  (2*(n+1)*(gateBody n+393)+diffuse n) + (n+1)*(gateBody n+2*(n+2)) + choose n +
    (8*(n+1)*markerSteps n + 4*(n+1)*markerSteps n) + ticket n

theorem recovery_polynomials : Bounded recoveryFactor ∧ Bounded markerBits := by
  let V := variable_bound
  obtain ⟨H,D⟩ := marker_polynomials
  let T := ticket_poly
  have C : Bounded copies := bound_of% 20*(V+3)
  have G : Bounded gateBody := bound_of% 4000*(H+5)*(D+1)^2*(H+1)
  have F : Bounded diffuse := bound_of% 2*T+252000*(T+1)^2+5
  have S : Bounded choose := bound_of% 12*((C+C)*V+1+C*(3*V))+2*V
  exact ⟨bound_of% (2*(V+1)*(G+393)+F)+(V+1)*(G+2*(V+2))+S+(8*(V+1)*H+4*(V+1)*H)+T,
    bound_of% 2*(V+1)*(200*(H+5)*(D+1)^2*(H+1)+54)⟩

private theorem combine (g u init c k marker read select phase lookup ticketCost : ℕ)
    (ck : 0 < c) (kk : 0 < k)
    (hg : g ≤ c*k*marker + c*read + select)
    (hu : u ≤ c*(k*phase+lookup)) (hi : init ≤ ticketCost) :
    g+u+c*init ≤ c*k*(marker+read+select+(phase+lookup)+ticketCost) := by
  have first : c ≤ c*k := Nat.le_mul_of_pos_right _ kk
  have once : 1 ≤ c*k := Nat.mul_pos ck kk
  have G := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right read first) (c*k*marker))
    (Nat.le_mul_of_pos_left select once)
  calc
    _ ≤ c*k*marker + c*k*read + c*k*select + c*(k*phase+k*lookup) + c*k*ticketCost :=
      Nat.add_le_add (Nat.add_le_add (hg.trans G)
        (hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ kk) _))))
        (Nat.mul_le_mul first hi)
    _ = _ := by ring

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable [NeZero (l.length+r.length)]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
variable (t : Tape (Seeds l r (l.length/10) (r.length/10)) (l.length+r.length+1))

def recoveryEvents :=
  let cost := recoveryStageCosts (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ t
  cost.1+cost.2+2*copies n₀*nativeTrialInitEvents Addr

include red small

theorem recovery_bound :
    recoveryEvents l r q t ≤ 2*copies n₀*searchCap Addr*recoveryFactor n₀ ∧
    (tapedHalfMarkerCosts (q:=q) l r d₁ d₂ (n₀+1) t).2.2 ≤ markerBits n₀ := by
  have sm := QRACMSectorBudget.span red small
  have sl := (Nat.size_le_size (Nat.le_add_right ..)).trans sm
  have sr := (Nat.size_le_size (Nat.le_add_left ..)).trans sm
  have hl (i) := step_bound l d₁ n₀ (Nat.le_add_right ..) sl (select t i).1
  have hr (i) := step_bound r d₂ n₀ (Nat.le_add_left ..) sr (select t i).2
  have wl (i) := width_bound l d₁ n₀ (Nat.le_add_right ..) sl (select t i).1 (Nat.div_le_self _ _) q small
  have wr (i) := width_bound r d₂ n₀ (Nat.le_add_left ..) sr (select t i).2 (Nat.div_le_self _ _) q small
  obtain ⟨hg,hu⟩ := recoveryStageCosts_bound (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ t
    (markerSteps n₀) (markerWidth n₀) hl hr wl wr
  have hm := tapedHalfMarkerCosts_bound (q:=q) l r d₁ d₂ (n₀+1) t
    (markerSteps n₀) (markerWidth n₀) hl hr wl wr
  obtain ⟨bits,tw,init⟩ := ticket_bounds l r q red small
  refine ⟨?_,hm.2.2⟩
  apply combine _ _ _ (2*copies n₀) (searchCap Addr) (2*(n₀+1)*(gateBody n₀+393)+diffuse n₀)
    ((n₀+1)*(gateBody n₀+2*(n₀+2))) (choose n₀) (8*(n₀+1)*markerSteps n₀)
    (4*(n₀+1)*markerSteps n₀) (ticket n₀) (by unfold copies; positivity) searchCap_pos _ hu init
  apply hg.trans
  have hd : 2*NativeSearchReflection.bits Addr + 252000*(nativeTicketWidth Addr+1)^2+5 ≤ diffuse n₀ := by
    unfold diffuse
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left hd _)) _) _

theorem recovery_total (shortest : 2^n₀ ≤ 2*q) (h₁ : l.length ≤ r.length) (h₂ : r.length ≤ l.length+1)
    (j : ℕ) (hj : j < preparedCap (2^r.length)) :
    ((sourceCalls j * recoveryEvents l r q t : ℕ) : ℝ) ≤
      ((stageFactor n₀ * recoveryFactor n₀ : ℕ):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  have R := (recovery_bound l r q red small t).1
  have S := stages l r q red small shortest h₁ h₂ j hj
  apply (Nat.cast_le (α:=ℝ)).mpr (Nat.mul_le_mul_left (sourceCalls j) R) |>.trans
  rw [← Nat.mul_assoc,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right S (Nat.cast_nonneg _)).trans_eq
  rw [Nat.cast_mul]
  ring

end
end PESS.QRACMPhysicalBudget
