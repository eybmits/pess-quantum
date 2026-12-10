import Analysis.QRACMConcreteSearchWork
import Analysis.QRACMFarTrialWork
import Analysis.QRACMFarPhysical

/-! Native search work during a reached far-regime tag trial. Bounds are
worst-path and include all possible short draws and both long searches. -/
namespace PESS.QRACMFarPhysicalWork

open scoped BigOperators
open QRACMFarTrialWork QRACMFarRun QRACMFarList QRACMConcreteSearchWork
open QRACMConcreteTable QRACMDraw QRACMConcreteSearchCaps
open PESSProof.Dictionary IntegerStructure IntegerKey IntegerPermutation

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ) (t : Tag a)
variable (ok : balancedTest (pivot a t) (d a t)=none)

abbrev C := table a t ok
abbrev longCap := directCap (M a t) (C a t ok).addressSize (BlockSize (pivot a t)) (threshold a t)
abbrev drawCap := shortDrawCap (2^(d a t))
abbrev tailCap := partnerCap (C a t ok).addressSize (drawCount a t) (M a t) (P a t) (threshold a t)

structure SearchTickets (D Q R T : ℕ) where
  direct : Fin D
  draws : Fin T → Fin Q
  partner : Fin R

abbrev Tickets := SearchTickets (longCap a t ok) (drawCap a t) (tailCap a t ok) (drawCount a t)

/-- The worst-branch counter charges the partner even when the ordinary
sample scan has already found a pair. The measured rank preparation and
all native source reflections are included once per search. -/
def searchEvents (integer residue : (C a t ok).Settings)
    (sample : Finset (Input (pivot a t) (outside a t))) (ticket : Tickets a t ok) : ℕ :=
  let table := C a t ok
  let direct := events (QRACMConcreteDirectPrefix.Domain table) (QRACMConcreteDirectPhase.code table integer).code
    (QRACMConcreteDirectPhase.selected table integer) (longCap a t ok) ticket.direct.val
  let batch := ∑ i : Fin (drawCount a t), events (Address table) (QRACMConcreteShortPhase.code table residue).code
    (QRACMConcreteShortPhase.selected table residue) (drawCap a t) (ticket.draws i).val
  let partner := events (Address table) (QRACMConcretePartnerPhase.code table residue sample).code
    (QRACMConcretePartnerPhase.selected table residue sample) (tailCap a t ok) ticket.partner.val
  direct+batch+partner

def maxCap := max (longCap a t ok) (max (drawCap a t) (tailCap a t ok))

def searchFactor := searchOverhead (widthBound (C a t ok)) (maxCap a t ok).size +
  perRound 2 (widthBound (C a t ok)) (stepsBound (C a t ok))

theorem uniform_le (cap : ℕ) (pos : 0<cap) (fits : cap≤maxCap a t ok) :
    uniformEvents (C a t ok) cap≤cap*searchFactor a t ok := by
  have size := Nat.size_le_size fits
  have head : searchOverhead (widthBound (C a t ok)) cap.size≤
      searchOverhead (widthBound (C a t ok)) (maxCap a t ok).size := by
    unfold searchOverhead QRACMNativeRanks.eventBound FiniteAbelianUniformExecution.gateBound
    gcongr
  unfold searchFactor uniformEvents
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  apply head.trans
  exact Nat.le_mul_of_pos_left _ pos

/-- Multiplying the certified number of Grover rounds by the actual
uniform polynomial cost per round accounts for all finite searches. -/
theorem search_events (integer residue : (C a t ok).Settings)
    (sample : Finset (Input (pivot a t) (outside a t))) (ticket : Tickets a t ok) :
    searchEvents a t ok integer residue sample ticket≤rounds a t ok*searchFactor a t ok := by
  let table := C a t ok
  let D := longCap a t ok
  let Q := drawCap a t
  let R := tailCap a t ok
  let F := searchFactor a t ok
  have directPos : 0<D := Nat.zero_lt_of_lt ticket.direct.isLt
  have partnerPos : 0<R := Nat.zero_lt_of_lt ticket.partner.isLt
  have drawPos : 0<Q := by unfold Q drawCap shortDrawCap; omega
  have hd := (direct_cost table integer D ticket.direct.val directPos ticket.direct.isLt.le).1.trans
    (uniform_le a t ok D directPos (le_max_left ..))
  have hs (i : Fin (drawCount a t)) := (short_cost table residue Q (ticket.draws i).val drawPos (ticket.draws i).isLt.le).1.trans
    (uniform_le a t ok Q drawPos ((le_max_left Q R).trans (le_max_right ..)))
  have hp := (partner_cost table residue sample R ticket.partner.val partnerPos ticket.partner.isLt.le).1.trans
    (uniform_le a t ok R partnerPos ((le_max_right Q R).trans (le_max_right ..)))
  calc
    searchEvents a t ok integer residue sample ticket≤D*F+(∑ _i : Fin (drawCount a t), Q*F)+R*F :=
      Nat.add_le_add (Nat.add_le_add hd (Finset.sum_le_sum (fun i _ => hs i))) hp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change D*F+(drawCount a t)*(Q*F)+R*F=(D+(drawCount a t)*Q+R)*F
      simp only [Nat.add_mul,Nat.mul_assoc]

/-- On far original inputs, the physical gates and measurement events of
all reached searches in the tag are bounded at the manuscript exponent. -/
theorem search_exponent (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) (integer residue : (C a t ok).Settings)
    (sample : Finset (Input (pivot a t) (outside a t))) (ticket : Tickets a t ok) :
    (searchEvents a t ok integer residue sample ticket:ℝ)≤
      (roundsFactor a t:ℝ)*(searchFactor a t ok:ℝ)*2^(11*(n:ℝ)/50) := by
  have h := search_events a t ok integer residue sample ticket
  have r := counted_rounds a t promise far cutoff ok
  calc
    _ ≤ (rounds a t ok:ℝ)*(searchFactor a t ok:ℝ) := by exact_mod_cast h
    _ ≤ ((roundsFactor a t:ℝ)*2^(11*(n:ℝ)/50))*(searchFactor a t ok:ℝ) :=
      mul_le_mul_of_nonneg_right r (by positivity)
    _ = _ := by ring

abbrev SeedPath := QRACMNativeRanks.Path (QRACMConcreteSeed.program (C a t ok))

def seedFactor := 3*((C a t ok).labels+3)*QRACMNativeRanks.eventBound (QRACMConcreteSeed.width (C a t ok))

/-- Counter for the three possible measured table seeds, followed by every
reached search in the tag. Seed preparation reuses its native workspace. -/
def nativeEvents (early direct residueSeed : SeedPath a t ok) (integer residue : (C a t ok).Settings)
    (sample : Finset (Input (pivot a t) (outside a t))) (ticket : Tickets a t ok) : ℕ :=
  let p := QRACMConcreteSeed.program (C a t ok)
  (QRACMNativeRanks.usage p early).1+(QRACMNativeRanks.usage p direct).1+
    (QRACMNativeRanks.usage p residueSeed).1+searchEvents a t ok integer residue sample ticket

theorem native_exponent (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5))
    (early direct residueSeed : SeedPath a t ok) (integer residue : (C a t ok).Settings)
    (sample : Finset (Input (pivot a t) (outside a t))) (ticket : Tickets a t ok) :
    (nativeEvents a t ok early direct residueSeed integer residue sample ticket:ℝ)≤
      ((seedFactor a t ok:ℝ)+(roundsFactor a t:ℝ)*(searchFactor a t ok:ℝ))*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let table := C a t ok
  let p := QRACMConcreteSeed.program table
  have seed₀ := (QRACMConcreteSeed.path_cost table early).1
  have seed₁ := (QRACMConcreteSeed.path_cost table direct).1
  have seed₂ := (QRACMConcreteSeed.path_cost table residueSeed).1
  have hi : (QRACMNativeRanks.usage p early).1+(QRACMNativeRanks.usage p direct).1+
      (QRACMNativeRanks.usage p residueSeed).1≤seedFactor a t ok := by
    let S := (table.labels+3)*QRACMNativeRanks.eventBound (QRACMConcreteSeed.width table)
    change _≤3*(table.labels+3)*QRACMNativeRanks.eventBound (QRACMConcreteSeed.width table)
    calc
      _ ≤ S+S+S := Nat.add_le_add (Nat.add_le_add seed₀ seed₁) seed₂
      _ = _ := by unfold S; ring
  have measured := search_exponent a t ok promise far cutoff integer residue sample ticket
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  have hseed : (seedFactor a t ok:ℝ)≤(seedFactor a t ok:ℝ)*E := le_mul_of_one_le_right (by positivity) one
  have hs : (((QRACMNativeRanks.usage p early).1+(QRACMNativeRanks.usage p direct).1+
      (QRACMNativeRanks.usage p residueSeed).1:ℕ):ℝ)≤(seedFactor a t ok:ℝ) := by exact_mod_cast hi
  unfold nativeEvents
  push_cast at hs ⊢
  exact (add_le_add (hs.trans hseed) measured).trans_eq (by change _=(_+_)*E; ring)

end
end PESS.QRACMFarPhysicalWork
