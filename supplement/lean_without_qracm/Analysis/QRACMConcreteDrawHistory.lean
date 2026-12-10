import Analysis.QRACMConcretePhysicalDraw

/-! Measured short draws, their exact retained sample, and the final
partner search share one history. The sampled iteration tickets stay
available to charge the exact execution path. -/
namespace PESS.QRACMConcreteDrawHistory

open QRACMConcreteTable QRACMDraw QRACMConcretePhysicalDraw ResidueFamily
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape SearchBudget

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def mapTape (f : A → B) : {n : ℕ} → Tape A n → Tape B n
  | 0,_ => ()
  | _+1,t => (f t.1,mapTape f t.2)

theorem tape_marginal (p : Law A) (f : A → B) (n : ℕ) :
    mapLaw (tapeLaw p n) (mapTape f)=tapeLaw (mapLaw p f) n := by
  induction n with
  | zero =>
    apply law_eq_of_expect
    intro F
    simp only [DenseAlgorithmLaw.map_expect,tapeLaw,pure_expect,mapTape]
  | succ n ih =>
    apply law_eq_of_expect
    intro F
    simp only [DenseAlgorithmLaw.map_expect,tapeLaw,bind_expect,mapTape]
    apply congrArg p.expect
    funext a
    have H := congrArg (fun p : Law (Tape B n) => p.expect (fun s => F (f a,s))) ih
    simpa only [DenseAlgorithmLaw.map_expect] using H

variable {Q : ℕ} [NeZero Q]

def observeSearch (p : Fin Q → Law A) : Law (Fin Q × A) :=
  bindLaw (QRACMNativeRanks.law Q) (fun j => mapLaw (p j) (fun x => (j,x)))

theorem search_marginal (p : Fin Q → Law A) :
    mapLaw (observeSearch p) Prod.snd=bindLaw (QRACMNativeRanks.law Q) p := by
  apply law_eq_of_expect
  intro F
  simp only [observeSearch,DenseAlgorithmLaw.map_expect,bind_expect]

variable {ws os : List ℕ} (C : Parameters ws os)
variable (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))

abbrev Draws (T : ℕ) := Tape (Fin Q × Option (Address C)) T

def shortHistory : Law (Fin Q × Option (Address C)) :=
  observeSearch (fun j => TableWordSearch.searchLaw (QRACMConcreteShortPhase.phase C z target.val)
    (QRACMConcreteShortPhase.rank C) (fun a => (readResidue C capEq (z,target) a).isSome)
    (QRACMConcreteShortPhase.phase_correct C z capEq target) j.val)

theorem short_marginal :
    mapLaw (shortHistory (Q:=Q) C capEq z target) Prod.snd=short C capEq z target Q := by
  unfold shortHistory short
  exact search_marginal _

def partnerHistory (sample : Finset (Input ws os)) (R : ℕ) [NeZero R] :
    Law (Fin R × Result (ws:=ws) (os:=os)) :=
  let decode := partnerRecover (key ws os) (readResidue C capEq (z,target)) sample
  observeSearch (fun j => mapLaw (TableWordSearch.searchLaw
    (QRACMConcretePartnerPhase.phase C z sample target.val) (QRACMConcreteShortPhase.rank C)
    (fun a => (decode a).isSome) (QRACMConcretePartnerPhase.phase_correct C z sample capEq target) j.val)
    (fun o => o.bind decode))

theorem partner_marginal (sample : Finset (Input ws os)) (R : ℕ) [NeZero R] :
    mapLaw (partnerHistory C capEq z target sample R) Prod.snd=partner C capEq z target sample R := by
  apply law_eq_of_expect
  intro F
  simp only [partnerHistory,partner,observeSearch,DenseAlgorithmLaw.map_expect,bind_expect]

def preparedPartnerHistory (sample : Finset (Input ws os)) (prepared : SortedDictionary.Prepared (Input ws os))
    (same : prepared=QRACMConcretePartnerWord.table ws os sample) (R : ℕ) [NeZero R] :
    Law (Fin R × Result (ws:=ws) (os:=os)) :=
  let decode := fun a => (readResidue C capEq (z,target) a).bind
    (DenseAlgorithmBin.recoverPrepared (key ws os) Finset.univ prepared)
  let phase := QRACMConcretePartnerPhase.phasePrepared C z prepared target.val
  have mark : ∀ v, phase v=QuantumAmplification.phaseFlip
      (SearchReindex.markWith (QRACMConcreteShortPhase.rank C) (fun a => (decode a).isSome)) v := by
    subst prepared
    exact QRACMConcretePartnerPhase.phase_correct C z sample capEq target
  observeSearch (fun j => mapLaw (TableWordSearch.searchLaw phase (QRACMConcreteShortPhase.rank C)
    (fun a => (decode a).isSome) mark j.val) (fun o => o.bind decode))

theorem preparedPartnerHistory_eq (sample : Finset (Input ws os))
    (prepared : SortedDictionary.Prepared (Input ws os))
    (same : prepared=QRACMConcretePartnerWord.table ws os sample) (R : ℕ) [NeZero R] :
    preparedPartnerHistory C capEq z target sample prepared same R=partnerHistory C capEq z target sample R := by
  subst prepared
  rfl

def partnerTicket (T M P Δ : ℕ) := rationalCap (Fintype.card (Address C)) (T*Δ) (4096*P^2*M)

abbrev Continuation (T M P Δ : ℕ) := Option (Fin (partnerTicket C T M P Δ)) × Result (ws:=ws) (os:=os)

def continueHistory {T : ℕ} (M P Δ : ℕ) (measurements : Tape (Option (Address C)) T) :
    Law (Continuation C T M P Δ) :=
  let read := readResidue C capEq (z,target)
  let prepared := (QRACMConcretePartnerPrep.prepare ws os read measurements).1
  match prepared.collision with
  | some xy => pureLaw (none,some xy)
  | none =>
    let R := partnerTicket C T M P Δ
    letI : NeZero R := ⟨(rationalCap_pos ..).ne'⟩
    mapLaw (preparedPartnerHistory C capEq z target (sampleInputs read (observed measurements)) prepared
      (QRACMConcretePartnerPrep.prepare_eq ws os read measurements) R) (fun p => (some p.1,p.2))

def history (T M P Δ : ℕ) : Law (Draws (Q:=Q) C T × Continuation C T M P Δ) :=
  bindLaw (tapeLaw (shortHistory (Q:=Q) C capEq z target) T) fun log =>
    mapLaw (continueHistory C capEq z target M P Δ (mapTape Prod.snd log)) (fun detail => (log,detail))

/-- The probability proof and all per-ticket counts now refer to the same
short outcomes, sorted sample, and continuation. -/
theorem history_marginal (T M P Δ : ℕ) :
    mapLaw (history (Q:=Q) C capEq z target T M P Δ) (fun h => h.2.2)=
      partnerTrial C capEq z target T Q M P Δ := by
  apply law_eq_of_expect
  intro F
  simp only [history,DenseAlgorithmLaw.map_expect,bind_expect,partnerTrial]
  have law := tape_marginal (shortHistory (Q:=Q) C capEq z target) (Prod.snd : Fin Q × Option (Address C) → _) T
  rw [short_marginal] at law
  have lift := congrArg (fun p : Law (Tape (Option (Address C)) T) =>
    p.expect (fun tape => (continueHistory C capEq z target M P Δ tape).expect (fun x => F x.2))) law
  simp only [DenseAlgorithmLaw.map_expect] at lift
  rw [lift]
  apply congrArg (tapeLaw _ _).expect
  funext tape
  simp only [continueHistory]
  cases (QRACMConcretePartnerPrep.prepare ws os (readResidue C capEq (z,target)) tape).1.collision with
  | some _ => simp only [pure_expect]
  | none =>
    simp only [DenseAlgorithmLaw.map_expect,preparedPartnerHistory_eq]
    let R := partnerTicket C T M P Δ
    let Rpos : NeZero R := ⟨(rationalCap_pos ..).ne'⟩
    have hp := @partner_marginal ws os C capEq z target
      (sampleInputs (readResidue C capEq (z,target)) (observed tape)) R Rpos
    have equal := congrArg (fun p : Law (Result (ws:=ws) (os:=os)) => p.expect F) hp
    have equal' := equal
    change (mapLaw (partnerHistory C capEq z target
      (sampleInputs (readResidue C capEq (z,target)) (observed tape)) R) Prod.snd).expect F =
      (partner C capEq z target (sampleInputs (readResidue C capEq (z,target)) (observed tape)) R).expect F at equal'
    rw [DenseAlgorithmLaw.map_expect] at equal'
    simpa only [R,partnerTicket] using equal'

end
end PESS.QRACMConcreteDrawHistory
