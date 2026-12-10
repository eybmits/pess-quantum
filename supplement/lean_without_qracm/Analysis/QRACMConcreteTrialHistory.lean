import Analysis.QRACMConcreteDrawHistory

/-! Preserve the measured seeds and search tickets that actually led to
one far draw's output, skipping later stages once a witness is found. -/
namespace PESS.QRACMConcreteTrialHistory

open QRACMConcreteTable QRACMDraw QRACMConcretePhysicalDraw QRACMConcreteDrawHistory ResidueFamily
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape SearchBudget QuantumUniformSolver

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

local instance (priority := 10) classicalEquality (α : Type) : DecidableEq α := Classical.typeDecidableEq α

variable {X H K : Type} [Fintype X] [DecidableEq X]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

private theorem then_bind (p q : Law (Option X)) :
    thenLaw p q=bindLaw p (fun o => match o with | none => q | some x => pureLaw (some x)) := by
  apply law_eq_of_weights
  funext o
  cases o with
  | none => simp [thenLaw,bindLaw,Fintype.sum_option,pureLaw]
  | some x =>
    simp [thenLaw,bindLaw,Fintype.sum_option,pureLaw,mul_ite,mul_zero]
    ring

/-- Carry the first stage's history and carry a second history exactly when
that stage ran. Both histories keep their original dependent outputs. -/
def thenObserved (p : Law (H × Option X)) (q : Law (K × Option X)) : Law ((H × Option K) × Option X) :=
  bindLaw p (fun a => match a.2 with
    | some x => pureLaw ((a.1,none),some x)
    | none => mapLaw q (fun b => ((a.1,some b.1),b.2)))

theorem then_marginal (p : Law (H × Option X)) (q : Law (K × Option X)) :
    mapLaw (thenObserved p q) Prod.snd=thenLaw (mapLaw p Prod.snd) (mapLaw q Prod.snd) := by
  apply law_eq_of_expect
  intro F
  simp only [then_bind,thenObserved,DenseAlgorithmLaw.map_expect,bind_expect]
  apply congrArg p.expect
  funext a
  cases a.2 <;> simp only [DenseAlgorithmLaw.map_expect,pure_expect]

variable {ws os : List ℕ} (C : Parameters ws os)

abbrev D (Δ : ℕ) := directCap (Fintype.card (Input ws os)) (Fintype.card (Address C)) (BlockSize ws) Δ
abbrev Q (R : ℕ) := shortDrawCap R
abbrev M := Fintype.card (Input ws os)

abbrev Early := C.Settings
abbrev Direct (Δ : ℕ) := C.Settings × Fin (D C Δ)
abbrev Residue (T P Δ R : ℕ) := ((C.Settings × Fin C.cap) × Draws (Q:=Q R) C T) ×
  Option (Fin (partnerTicket C T (M (ws:=ws) (os:=os)) P Δ))

private def settings : Law C.Settings := mapLaw (QRACMConcreteSeed.run C) Prod.fst

def earlyHistory : Law (Early C × Result (ws:=ws) (os:=os)) :=
  mapLaw (settings C) (fun z => (z,early C z))

private theorem early_marginal :
    mapLaw (earlyHistory C) Prod.snd=mapLaw (settings C) (early C) := by
  apply law_eq_of_expect
  intro F
  simp only [earlyHistory,DenseAlgorithmLaw.map_expect]

private def directObserved (z : C.Settings) (cap : ℕ) [NeZero cap] : Law (Fin cap × Result (ws:=ws) (os:=os)) :=
  let decoder := directRecover (key ws os) (readExact C z)
  let mark := directMark (key ws os) (readExact C z)
  observeSearch (fun j => mapLaw (TableWordSearch.searchLaw (QRACMConcreteDirectPhase.phase C z)
    (QRACMConcreteDirectPrefix.rank C) mark (QRACMConcreteDirectPhase.phase_correct C z) j.val)
    (fun o => o.bind decoder))

def directHistory (Δ : ℕ) : Law (Direct C Δ × Result (ws:=ws) (os:=os)) :=
  letI : NeZero (D C Δ) := ⟨(rationalCap_pos ..).ne'⟩
  bindLaw (settings C) (fun z => mapLaw (directObserved C z (D C Δ)) (fun p => ((z,p.1),p.2)))

private theorem direct_marginal (Δ : ℕ) :
    letI : NeZero (D C Δ) := ⟨(rationalCap_pos ..).ne'⟩
    mapLaw (directHistory C Δ) Prod.snd=bindLaw (settings C) (fun z => direct C z (D C Δ)) := by
  apply law_eq_of_expect
  intro F
  simp only [directHistory,directObserved,observeSearch,direct,DenseAlgorithmLaw.map_expect,bind_expect]

def residueHistory (capEq : C.cap=4*BlockSize ws) (T P Δ R : ℕ) :
    Law (Residue C T P Δ R × Result (ws:=ws) (os:=os)) :=
  letI : NeZero (Q R) := ⟨by unfold Q shortDrawCap; omega⟩
  bindLaw (QRACMConcreteSeed.run C) (fun seed => mapLaw
    (history (Q:=Q R) C capEq seed.1 (Fin.cast capEq seed.2) T (M (ws:=ws) (os:=os)) P Δ)
      (fun p => (((seed,p.1),p.2.1),p.2.2)))

private theorem residue_marginal (capEq : C.cap=4*BlockSize ws) (T P Δ R : ℕ) :
    letI : NeZero (Q R) := ⟨by unfold Q shortDrawCap; omega⟩
    mapLaw (residueHistory C capEq T P Δ R) Prod.snd = bindLaw (QRACMConcreteSeed.run C)
      (fun seed => partnerTrial C capEq seed.1 (Fin.cast capEq seed.2) T (Q R) (M (ws:=ws) (os:=os)) P Δ) := by
  apply law_eq_of_expect
  intro F
  simp only [residueHistory,DenseAlgorithmLaw.map_expect,bind_expect]
  apply congrArg (QRACMConcreteSeed.run C).expect
  funext seed
  let Rpos : NeZero (Q R) := ⟨by unfold Q shortDrawCap; omega⟩
  have law := @history_marginal (Q R) Rpos ws os C capEq seed.1 (Fin.cast capEq seed.2) T (M (ws:=ws) (os:=os)) P Δ
  have exp := congrArg (fun p : Law (Result (ws:=ws) (os:=os)) => p.expect F) law
  change (mapLaw (history (Q:=Q R) C capEq seed.1 (Fin.cast capEq seed.2) T (M (ws:=ws) (os:=os)) P Δ) (fun h => h.2.2)).expect F = _ at exp
  rw [DenseAlgorithmLaw.map_expect] at exp
  exact exp

abbrev Ledger (T P Δ R : ℕ) := Early C × Option (Direct C Δ × Option (Residue C T P Δ R))

/-- A single law keeps the complete retained far-trial measurement history,
including the early, direct, and residue stages in execution order. -/
def trial (capEq : C.cap=4*BlockSize ws) (T P Δ R : ℕ) :
    Law (Ledger C T P Δ R × Result (ws:=ws) (os:=os)) :=
  thenObserved (earlyHistory C) (thenObserved (directHistory C Δ) (residueHistory C capEq T P Δ R))

theorem trial_marginal (capEq : C.cap=4*BlockSize ws) (T P Δ R : ℕ) :
    mapLaw (trial C capEq T P Δ R) Prod.snd=QRACMConcretePhysicalDraw.run C capEq T P Δ R := by
  simp only [trial,then_marginal,early_marginal,direct_marginal,residue_marginal,
    QRACMConcretePhysicalDraw.run,partnerTrialPrepared_eq,settings]

end
end PESS.QRACMConcreteTrialHistory
