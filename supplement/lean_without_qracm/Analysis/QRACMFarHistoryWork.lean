import Analysis.QRACMConcreteTrialHistory
import Analysis.QRACMFarPhysicalWork
import Analysis.QRACMConcreteCaptureBudget

/-! Read the actual measured history to charge only reached coherent
searches and the immutable captures used on those searches. -/
namespace PESS.QRACMFarHistoryWork

open scoped BigOperators
open QRACMFarTrialWork QRACMFarRun QRACMFarList QRACMFarPhysicalWork
open QRACMConcreteTable QRACMConcreteSearchWork QRACMConcreteTrialHistory QRACMDraw
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape SearchBudget
open PESSProof.Dictionary IntegerStructure IntegerKey IntegerPermutation

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ) (t : Tag a)
variable (ok : balancedTest (pivot a t) (d a t)=none)

abbrev ledger := Ledger (table a t ok) (drawCount a t) (P a t) (threshold a t) (2^(d a t))
abbrev directStage := Direct (table a t ok) (threshold a t)
abbrev residueStage := Residue (table a t ok) (drawCount a t) (P a t) (threshold a t) (2^(d a t))

private def atDraw {A : Type} : {T : ℕ} → Tape A T → Fin T → A
  | 0,_,i => Fin.elim0 i
  | _+1,x,i => Fin.cases x.1 (atDraw x.2) i

private theorem cap_direct : D (table a t ok) (threshold a t)=longCap a t ok := by
  simp [D,longCap,Population]

private theorem cap_partner : QRACMConcreteDrawHistory.partnerTicket (table a t ok)
    (drawCount a t) (M a t) (P a t) (threshold a t)=tailCap a t ok := by
  simp [QRACMConcreteDrawHistory.partnerTicket,tailCap,QRACMConcreteSearchCaps.partnerCap]

def directEvents (direct : directStage a t ok) : ℕ :=
  let C := table a t ok
  let (z,j) := direct
  events (QRACMConcreteDirectPrefix.Domain C) (QRACMConcreteDirectPhase.code C z).code
    (QRACMConcreteDirectPhase.selected C z) (D C (threshold a t)) j.val

def retained (residue : residueStage a t ok) : Finset (Input (pivot a t) (outside a t)) :=
  sampleInputs (readResidue (table a t ok) rfl residue.1.1)
    (observed (QRACMConcreteDrawHistory.mapTape Prod.snd residue.1.2))

def residueEvents (residue : residueStage a t ok) : ℕ :=
  let C := table a t ok
  let z := residue.1.1.1
  let batch := ∑ i : Fin (drawCount a t),
    events (Address C) (QRACMConcreteShortPhase.code C z).code
      (QRACMConcreteShortPhase.selected C z) (drawCap a t) (atDraw residue.1.2 i).1.val
  let sample := retained a t ok residue
  let last := (residue.2.map fun j => events (Address C) (QRACMConcretePartnerPhase.code C z sample).code
    (QRACMConcretePartnerPhase.selected C z sample) (tailCap a t ok) j.val).getD 0
  batch+last

/-- The gate count only charges stages present in the measured ledger. -/
def searchEvents (h : ledger a t ok) : ℕ :=
  (h.2.map (fun d => directEvents a t ok d.1+(d.2.map (residueEvents a t ok)).getD 0)).getD 0

private theorem direct_le (d : directStage a t ok) :
    directEvents a t ok d≤longCap a t ok*searchFactor a t ok := by
  have p := Nat.zero_lt_of_lt d.2.isLt
  have h := (direct_cost (table a t ok) d.1 (D (table a t ok) (threshold a t)) d.2.val p d.2.isLt.le).1
  change directEvents a t ok d≤_ at h
  have exactCap := cap_direct a t ok
  rw [exactCap] at h p
  exact h.trans (uniform_le a t ok _ p (le_max_left ..))

private theorem residue_le (r : residueStage a t ok) :
    residueEvents a t ok r≤(drawCount a t*drawCap a t+tailCap a t ok)*searchFactor a t ok := by
  let C := table a t ok
  let q := drawCap a t
  let k := tailCap a t ok
  let f := searchFactor a t ok
  let z := r.1.1.1
  let sample := retained a t ok r
  have hq : 0<q := by unfold q drawCap shortDrawCap; omega
  have maxQ : q≤maxCap a t ok := (le_max_left q k).trans (le_max_right ..)
  have draw (i : Fin (drawCount a t)) := (short_cost C z q (atDraw r.1.2 i).1.val hq
    (atDraw r.1.2 i).1.isLt.le).1.trans (uniform_le a t ok q hq maxQ)
  have last : (r.2.map fun j => events (Address C) (QRACMConcretePartnerPhase.code C z sample).code
      (QRACMConcretePartnerPhase.selected C z sample) k j.val).getD 0≤k*f := by
    cases h : r.2 with
    | none => simp
    | some j =>
      have fit : j.val<k := by
        change j.val<tailCap a t ok
        rw [← cap_partner a t ok]
        simpa [QRACMConcreteTrialHistory.M] using j.isLt
      have hp := Nat.zero_lt_of_lt fit
      have maxK : k≤maxCap a t ok := (le_max_right q k).trans (le_max_right ..)
      simpa only [h,Option.map_some,Option.getD_some] using
        (partner_cost C z sample k j.val hp fit.le).1.trans (uniform_le a t ok k hp maxK)
  calc
    _ ≤ (∑ _i : Fin (drawCount a t), q*f)+k*f :=
      Nat.add_le_add (Finset.sum_le_sum (fun i _ => draw i)) last
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change _=(drawCount a t*q+k)*f
      simp only [Nat.add_mul,Nat.mul_assoc]
      rfl

theorem search_bound (h : ledger a t ok) : searchEvents a t ok h≤rounds a t ok*searchFactor a t ok := by
  cases done : h.2 with
  | none => simp [searchEvents,done]
  | some stages =>
    have first := direct_le a t ok stages.1
    have bound : (stages.2.map (residueEvents a t ok)).getD 0≤
        (drawCount a t*drawCap a t+tailCap a t ok)*searchFactor a t ok := by
      cases after : stages.2 with
      | none => simp
      | some r => simpa only [after,Option.map_some,Option.getD_some] using residue_le a t ok r
    simp only [searchEvents,done,Option.map_some,Option.getD_some]
    exact (Nat.add_le_add first bound).trans_eq (by unfold rounds; ring)

/-- The per-tag exponent bound is valid for each individual measured
history used by the far draw's success law. -/
theorem search_exponent (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) (h : ledger a t ok) :
    (searchEvents a t ok h:ℝ)≤
      (roundsFactor a t:ℝ)*(searchFactor a t ok:ℝ)*2^(11*(n:ℝ)/50) := by
  have count := search_bound a t ok h
  have bound := counted_rounds a t promise far cutoff ok
  calc
    _ ≤ (rounds a t ok:ℝ)*(searchFactor a t ok:ℝ) := by exact_mod_cast count
    _ ≤ ((roundsFactor a t:ℝ)*2^(11*(n:ℝ)/50))*(searchFactor a t ok:ℝ) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by ring

/-- Capture work depends on the same settings as the phases in the measured
ledger. Early success needs no captured array. -/
def captureOps (h : ledger a t ok) : ℕ :=
  let C := table a t ok
  (h.2.map fun d => QRACMConcretePayload.physicalSetupWork C d.1.1 .exact+
    (d.2.map fun r => QRACMConcretePayload.physicalSetupWork C r.1.1.1 .residue).getD 0).getD 0

theorem capture_exponent (h : ledger a t ok) :
    (captureOps a t ok h:ℝ)≤2*(QRACMConcreteCaptureBudget.physicalCoeff (table a t ok):ℝ)*2^(11*(n:ℝ)/50) := by
  let C := table a t ok
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let F := (QRACMConcreteCaptureBudget.physicalCoeff C:ℝ)
  have width : (pivot a t).length≤QRACMFarBudget.block n := by simp [pivot,firstBlock]
  have cap := QRACMConcreteCaptureBudget.physical_exponent C n width rfl
  have nn : 0≤F*E := by positivity
  cases d : h.2 with
  | none =>
    simp only [captureOps,d,Option.map_none,Option.getD_none,Nat.cast_zero]
    change (0:ℝ)≤2*F*E
    linarith
  | some stages =>
    have he := cap stages.1.1 .exact
    have hr : (((stages.2.map fun r => QRACMConcretePayload.physicalSetupWork C r.1.1.1 .residue).getD 0:ℕ):ℝ)≤F*E := by
      cases r : stages.2 with
      | none => simpa only [r,Option.map_none,Option.getD_none,Nat.cast_zero] using nn
      | some rs => simpa only [r,Option.map_some,Option.getD_some] using cap rs.1.1.1 .residue
    simp only [captureOps,d,Option.map_some,Option.getD_some,Nat.cast_add]
    change (_:ℝ)+_≤2*F*E
    change (_:ℝ)≤F*E at he
    linarith only [he,hr]

/-- Use the same retained ledger for the lifted original-index output
whose success was proved for the visible far schedule. -/
def trial (a : Fin n → ℕ) (t : Tag a) (ok : balancedTest (pivot a t) (d a t)=none) :
    Law (ledger a t ok × Option (Answer n)) := by
  haveI : DecidableEq (ledger a t ok × Option (Answer n)) := Classical.typeDecidableEq _
  exact mapLaw (QRACMConcreteTrialHistory.trial (table a t ok) rfl
    (drawCount a t) (P a t) (threshold a t) (2^(d a t)))
      (fun p => (p.1,p.2.map fun xy => (QRACMFarList.lift a t xy.1,QRACMFarList.lift a t xy.2)))

theorem trial_marginal : mapLaw (trial a t ok) Prod.snd=QRACMFarRun.trial a t := by
  let C := table a t ok
  let capEq : C.cap=4*BlockSize (pivot a t) := rfl
  let F := fun xy : Input (pivot a t) (outside a t) × Input (pivot a t) (outside a t) =>
    (QRACMFarList.lift a t xy.1,QRACMFarList.lift a t xy.2)
  have observed : mapLaw (trial a t ok) Prod.snd = mapLaw
      (mapLaw (QRACMConcreteTrialHistory.trial C capEq (drawCount a t) (P a t) (threshold a t) (2^(d a t))) Prod.snd)
      (Option.map F) := by
    apply law_eq_of_expect
    intro f
    simp only [trial,DenseAlgorithmLaw.map_expect]
    rfl
  have actual := QRACMConcreteTrialHistory.trial_marginal C capEq (drawCount a t) (P a t) (threshold a t) (2^(d a t))
  rw [observed,actual]
  unfold QRACMFarRun.trial
  have q := QRACMConcretePhysicalDraw.surplusDraw_eq (pivot a t) (outside a t) (d a t)
    (Nat.div_le_self _ _) (drawCount a t) (threshold a t)
  unfold QRACMConcretePhysicalDraw.surplusDraw at q
  simp only [ok,dite_true] at q
  rw [q]
  rfl

/-- The measured stage history also controls which ordinary preparations
and which short draw sample sort are executed. -/
def classicalOps (h : ledger a t ok) : ℕ :=
  let C := table a t ok
  let early := setupOps a t ok h.1
  let later := (h.2.map fun d => setupOps a t ok d.1.1 + (d.2.map fun r =>
    setupOps a t ok r.1.1.1 + (QRACMConcretePartnerPrep.prepare (pivot a t) (outside a t)
      (readResidue C rfl r.1.1) (QRACMConcreteDrawHistory.mapTape Prod.snd r.1.2)).2).getD 0).getD 0
  shortOps a t+early+later+captureOps a t ok h

theorem classical_exponent (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) (h : ledger a t ok) :
    (classicalOps a t ok h:ℝ)≤
      ((classicalFactor a t ok:ℝ)+2*(QRACMConcreteCaptureBudget.physicalCoeff (table a t ok):ℝ)+
        15*((drawCount a t).log2+1)*(roundsFactor a t:ℝ))*2^(11*(n:ℝ)/50) := by
  let C := table a t ok
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let sort := 15*((drawCount a t).log2+1)
  have hd : drawCount a t≤rounds a t ok := by
    change drawCount a t≤longCap a t ok+drawCount a t*drawCap a t+tailCap a t ok
    have pos : 0<drawCap a t := by unfold drawCap shortDrawCap; omega
    have base := Nat.le_mul_of_pos_right (drawCount a t) pos
    omega
  have hr := counted_rounds a t promise far cutoff ok
  have ds : (sort*drawCount a t:ℕ)≤sort*rounds a t ok := Nat.mul_le_mul_left _ hd
  have ds' : (sort*drawCount a t:ℕ) ≤ (sort:ℝ)*(rounds a t ok:ℝ) := by exact_mod_cast ds
  have sr : (sort*drawCount a t:ℕ) ≤ (sort:ℝ)*(roundsFactor a t:ℝ)*E := by
    exact ds'.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by unfold E; ring))
  have prep := capture_exponent a t ok h
  have someRows : ∃ x y : C.Settings,
      classicalOps a t ok h≤shortOps a t+setupOps a t ok h.1+setupOps a t ok x+
        setupOps a t ok y+sort*drawCount a t+captureOps a t ok h := by
    cases direct : h.2 with
    | none =>
      refine ⟨h.1,h.1,?_⟩
      simp only [classicalOps,direct,Option.map_none,Option.getD_none,Nat.add_zero]
      omega
    | some stage =>
      cases residue : stage.2 with
      | none =>
        refine ⟨stage.1.1,h.1,?_⟩
        simp only [classicalOps,direct,residue,Option.map_none,Option.map_some,Option.getD_none,
          Option.getD_some,Nat.add_zero]
        omega
      | some r =>
        refine ⟨stage.1.1,r.1.1.1,?_⟩
        have sc := QRACMConcretePartnerPrep.prepare_work_bound (pivot a t) (outside a t)
          (readResidue (table a t ok) rfl r.1.1) (QRACMConcreteDrawHistory.mapTape Prod.snd r.1.2)
        simp only [classicalOps,direct,residue,Option.map_some,Option.getD_some]
        change (QRACMConcretePartnerPrep.prepare (pivot a t) (outside a t)
          (readResidue (table a t ok) rfl r.1.1) (QRACMConcreteDrawHistory.mapTape Prod.snd r.1.2)).2≤sort*drawCount a t at sc
        omega
  obtain ⟨x,y,bound⟩ := someRows
  have hc := counted_classical a t ok h.1 x y
  let A := shortOps a t+setupOps a t ok h.1+setupOps a t ok x+setupOps a t ok y
  have b : (classicalOps a t ok h:ℝ)≤(A:ℝ)+(sort*drawCount a t:ℕ)+(captureOps a t ok h:ℕ) := by exact_mod_cast bound
  calc
    _ ≤ _ := b
    _ ≤ (classicalFactor a t ok:ℝ)*E+(sort:ℝ)*(roundsFactor a t:ℝ)*E+
        2*(QRACMConcreteCaptureBudget.physicalCoeff C:ℝ)*E := add_le_add (add_le_add hc sr) prep
    _ = _ := by unfold E sort C; push_cast; ring

end
end PESS.QRACMFarHistoryWork
