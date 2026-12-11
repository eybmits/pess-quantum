import Analysis.QRACMPhysicalMarkerBudget
import Analysis.QRACMPreparedJointInitialized

/-! Address widths and a single polynomial factor for all scheduled
forward and reverse recovery stages on the shortest reduced prefix. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QRACMConcreteWidthWork QRACMModularSearchRate FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution NumericSamplerResources
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def arm (n : ℕ) := (n+1)*(4000*W n*(8*W n))
def header (n : ℕ) := (n+1)*(arm n+arm n)
def addressBits (n : ℕ) := header n+n+1
def ticket (n : ℕ) := 2*addressBits n+10
def stageFactor (n : ℕ) := 24576*(20*(n+1))*(header n+1)*4

theorem header_poly : Bounded header := by
  let V := variable_bound
  let K := W_poly
  have H : Bounded arm := bound_of% (V+1)*(4000*K*(8*K))
  exact bound_of% (V+1)*(H+H)

theorem ticket_poly : Bounded ticket := by
  let V := variable_bound
  let H := header_poly
  have A : Bounded addressBits := bound_of% H+V+1
  exact bound_of% 2*A+10

theorem stage_poly : Bounded stageFactor := by
  let V := variable_bound
  let H := header_poly
  exact bound_of% 24576*(20*(V+1))*(H+1)*4

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)

include red small
omit [NeZero q] in
theorem arm_overheads :
    addressOverhead l d₁ ≤ arm n₀ ∧ addressOverhead r d₂ ≤ arm n₀ := by
  have sm := QRACMSectorBudget.span red small
  have hl := schedule_le l d₁ n₀ (Nat.le_add_right ..)
    ((Nat.size_le_size (Nat.le_add_right ..)).trans sm)
  have hr := schedule_le r d₂ n₀ (Nat.le_add_left ..)
    ((Nat.size_le_size (Nat.le_add_left ..)).trans sm)
  unfold addressOverhead arm
  constructor <;> gcongr <;> omega

omit [NeZero q] in
theorem header_le : tableOverhead l r ≤ header n₀ := by
  obtain ⟨hl,hr⟩ := arm_overheads l r q red small
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hl hr)

theorem address_card : (Fintype.card Addr).size ≤ addressBits n₀ := by
  have hl : ∀a∈l,a<q := fun a h => red a (List.mem_append_left _ h)
  have hr : ∀a∈r,a<q := fun a h => red a (List.mem_append_right _ h)
  have half (ws : List ℕ) (d : ℕ) (h : ∀a∈ws,a<q) (hd : d≤n₀) :
      Fintype.card (Address ws d q) ≤ addressOverhead ws d * 2^n₀ := by
    refine (address_bound ws d q (NeZero.pos q) h).trans ?_
    apply le_trans _ (Nat.mul_le_mul_left (addressOverhead ws d) (Nat.pow_le_pow_right (by decide : 0<2) hd))
    unfold addressOverhead
    exact le_of_eq (by ring)
  have capped : Fintype.card Addr ≤ header n₀ * 2^n₀ := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    apply le_trans _ (Nat.mul_le_mul_right _ (header_le l r q red small))
    unfold tableOverhead
    rw [Nat.mul_assoc,add_mul (addressOverhead l d₁)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (half l d₁ hl (by omega)) (half r d₂ hr (by omega)))
  have g : (header n₀).size ≤ header n₀ := Nat.size_le.mpr Nat.lt_two_pow_self
  have u := (Nat.size_le_size capped).trans (size_mul_le _ _)
  rw [Nat.size_pow] at u
  unfold addressBits
  omega

theorem ticket_bounds :
    NativeSearchReflection.bits Addr ≤ ticket n₀ ∧ nativeTicketWidth Addr ≤ ticket n₀ ∧
      nativeTrialInitEvents Addr ≤ ticket n₀ := by
  let k := Fintype.card Addr
  have hs : k.size ≤ addressBits n₀ := address_card l r q red small
  have b : NativeSearchReflection.bits Addr ≤ addressBits n₀+2 :=
    Nat.add_le_add_right (indexBits_le _ _ Fintype.card_pos (Nat.size_le.mp hs).le) _
  have small₀ := Nat.size_le.mp hs
  have root := Nat.sqrt_le_self k
  have before : 16*(Nat.sqrt k+1) < 2^(addressBits n₀+5) := by
    rw [pow_add]
    change _ < 2^addressBits n₀ * 32
    omega
  have log := (log2_le_size _).trans (Nat.size_le.mpr before)
  have cap : (searchCap Addr).log2 ≤ addressBits n₀+5 :=
    (log2_le_size _).trans ((Nat.size_le_size (QuantumExcessExecution.naturalIterationCap_rounding k).1).trans
      (Nat.size_le.mpr before))
  rw [nativeTrialInitEvents_eq]
  change _ ∧ _ ∧ (16*(Nat.sqrt k+1)).log2 + NativeSearchReflection.bits Addr ≤ _
  unfold nativeTicketWidth ticket
  omega

/-- This includes the selected recovery precision, every inverse call
and all stopping times at every scale. -/
theorem stages (shortest : 2^n₀ ≤ 2*q) (h₁ : l.length ≤ r.length) (h₂ : r.length ≤ l.length+1)
    (j : ℕ) (hj : j < preparedCap (2^r.length)) :
    ((sourceCalls j * (2*(20*(n₀+3))*searchCap Addr) : ℕ) : ℝ) ≤
      (stageFactor n₀:ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  have hl : ∀a∈l,a<q := fun a h => red a (List.mem_append_left _ h)
  have hr : ∀a∈r,a<q := fun a h => red a (List.mem_append_right _ h)
  have H := coherent_balanced_stage_budget l r hl hr h₁ h₂ j hj
  have headerBound : (tableOverhead l r:ℝ) ≤ header n₀ := by exact_mod_cast header_le l r q red small
  have root : Real.sqrt (tableOverhead l r:ℝ) ≤ (header n₀:ℝ)+1 := by
    have e := Real.sq_sqrt (Nat.cast_nonneg (tableOverhead l r) : (0:ℝ) ≤ _)
    nlinarith [sq_nonneg ((header n₀:ℝ)-1)]
  rw [Nat.cast_mul]
  apply H.trans
  calc
    _ ≤ 24576*(20*(((n₀:ℕ):ℝ)+1))*((header n₀:ℝ)+1)*(4*(q:ℝ)^((11:ℝ)/40)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left root (by positivity)) (prefix_rate shortest)
        (by positivity) (by positivity)
    _ = _ := by unfold stageFactor; push_cast; ring

end
end PESS.QRACMPhysicalBudget
