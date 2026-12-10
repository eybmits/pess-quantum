import Analysis.QRACMConcreteDirectPhase
import Analysis.QRACMConcretePartnerPhase
import Analysis.QRACMConcretePartnerPrep
import Analysis.QRACMConcreteSurplusDraw

/-! Measured finite draw with the concrete seed program, exact word phases,
and the counted classical preparation of the short sample. -/
namespace PESS.QRACMConcretePhysicalDraw

open QRACMConcreteTable ResidueFamily QRACMDraw
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape SearchBudget SortedDictionary ProbabilisticControl QuantumUniformSolver

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

private instance : NeZero (BlockSize ws) := ⟨by unfold BlockSize; positivity⟩

abbrev Result := Option (Input ws os × Input ws os)

def direct (z : C.Settings) (cap : ℕ) [NeZero cap] : Law (Result (ws:=ws) (os:=os)) :=
  let decode := directRecover (key ws os) (readExact C z)
  let mark := directMark (key ws os) (readExact C z)
  let p := bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
    (QRACMConcreteDirectPhase.phase C z) (QRACMConcreteDirectPrefix.rank C) mark
      (QRACMConcreteDirectPhase.phase_correct C z) j.val)
  mapLaw p fun o => o.bind decode

theorem direct_eq (z : C.Settings) (cap : ℕ) [NeZero cap] :
    direct C z cap=directOnTable (key ws os) (readExact C z) cap := by
  simp only [direct,directOnTable]
  rw [QRACMConcreteDirectPhase.searchLaw_eq]

def short (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (cap : ℕ) [NeZero cap] : Law (Option (Address C)) :=
  bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
    (QRACMConcreteShortPhase.phase C z target.val) (QRACMConcreteShortPhase.rank C)
    (fun a => (readResidue C capEq (z,target) a).isSome)
    (QRACMConcreteShortPhase.phase_correct C z capEq target) j.val)

def partner (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (sample : Finset (Input ws os)) (cap : ℕ) [NeZero cap] : Law (Result (ws:=ws) (os:=os)) :=
  let decode := partnerRecover (key ws os) (readResidue C capEq (z,target)) sample
  let p := bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
    (QRACMConcretePartnerPhase.phase C z sample target.val) (QRACMConcreteShortPhase.rank C)
    (fun a => (decode a).isSome) (QRACMConcretePartnerPhase.phase_correct C z sample capEq target) j.val)
  mapLaw p fun o => o.bind decode

private theorem partner_eq (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (sample : Finset (Input ws os)) (cap : ℕ) [NeZero cap] :
    partner C capEq z target sample cap =
      mapLaw (searchLaw (fun a => (partnerRecover (key ws os)
        (readResidue C capEq (z,target)) sample a).isSome) cap)
        (fun o => o.bind (partnerRecover (key ws os) (readResidue C capEq (z,target)) sample)) := by
  simp only [partner]
  rw [QRACMConcretePartnerPhase.searchLaw_eq]

def partnerTrial (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (T drawCap M P Δ : ℕ) [NeZero drawCap] : Law (Result (ws:=ws) (os:=os)) :=
  let read := readResidue C capEq (z,target)
  bindLaw (tapeLaw (short C capEq z target drawCap) T) fun t =>
    match (QRACMConcretePartnerPrep.prepare ws os read t).1.collision with
    | some x => pureLaw (some x)
    | none =>
      let c := rationalCap (Fintype.card (Address C)) (T*Δ) (4096*P^2*M)
      letI : NeZero c := ⟨(rationalCap_pos ..).ne'⟩
      partner C capEq z target (sampleInputs read (observed t)) c

theorem partnerTrial_eq (capEq : C.cap=4*BlockSize ws) (z : C.Settings)
    (target : Fin (4*BlockSize ws)) (T drawCap M P Δ : ℕ) [NeZero drawCap] :
    partnerTrial C capEq z target T drawCap M P Δ=
      partnerAttempt (key ws os) (readResidue C capEq (z,target)) T drawCap M P Δ := by
  simp only [partnerTrial,partnerAttempt,short,QRACMConcreteShortPhase.searchLaw_eq]
  apply congrArg (bindLaw _)
  funext t
  rw [QRACMConcretePartnerPrep.prepare_eq]
  unfold partnerAfterDraws
  cases (DenseAlgorithmBin.prepareSample (key ws os)
      (sampleInputs (readResidue C capEq (z,target)) (observed t))).collision with
  | some _ => rfl
  | none =>
    let c := rationalCap (Fintype.card (Address C)) (T*Δ) (4096*P^2*M)
    exact @partner_eq ws os C capEq z target (sampleInputs (readResidue C capEq (z,target)) (observed t)) c
      ⟨(rationalCap_pos ..).ne'⟩

/-- The scan and the coherent continuation reuse the counted prepared
sample array. The reference finset only occurs in the erased proof. -/
def partnerPrepared (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (sample : Finset (Input ws os)) (prepared : SortedDictionary.Prepared (Input ws os))
    (same : prepared=QRACMConcretePartnerWord.table ws os sample) (cap : ℕ) [NeZero cap] :
    Law (Result (ws:=ws) (os:=os)) :=
  let decode := fun a => (readResidue C capEq (z,target) a).bind
    (DenseAlgorithmBin.recoverPrepared (key ws os) Finset.univ prepared)
  let phase := QRACMConcretePartnerPhase.phasePrepared C z prepared target.val
  have mark : ∀ v, phase v=QuantumAmplification.phaseFlip
      (SearchReindex.markWith (QRACMConcreteShortPhase.rank C) (fun a => (decode a).isSome)) v := by
    subst prepared
    exact QRACMConcretePartnerPhase.phase_correct C z sample capEq target
  let p := bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
    phase (QRACMConcreteShortPhase.rank C) (fun a => (decode a).isSome) mark j.val)
  mapLaw p fun o => o.bind decode

theorem partnerPrepared_eq (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (sample : Finset (Input ws os)) (prepared : SortedDictionary.Prepared (Input ws os))
    (same : prepared=QRACMConcretePartnerWord.table ws os sample) (cap : ℕ) [NeZero cap] :
    partnerPrepared C capEq z target sample prepared same cap=partner C capEq z target sample cap := by
  subst prepared
  rfl

def partnerTrialPrepared (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (T drawCap M P Δ : ℕ) [NeZero drawCap] : Law (Result (ws:=ws) (os:=os)) :=
  let read := readResidue C capEq (z,target)
  bindLaw (tapeLaw (short C capEq z target drawCap) T) fun t =>
    let prepared := (QRACMConcretePartnerPrep.prepare ws os read t).1
    match prepared.collision with
    | some x => pureLaw (some x)
    | none =>
      let c := rationalCap (Fintype.card (Address C)) (T*Δ) (4096*P^2*M)
      letI : NeZero c := ⟨(rationalCap_pos ..).ne'⟩
      partnerPrepared C capEq z target (sampleInputs read (observed t)) prepared
        (QRACMConcretePartnerPrep.prepare_eq ws os read t) c

theorem partnerTrialPrepared_eq (capEq : C.cap=4*BlockSize ws) (z : C.Settings) (target : Fin (4*BlockSize ws))
    (T drawCap M P Δ : ℕ) [NeZero drawCap] :
    partnerTrialPrepared C capEq z target T drawCap M P Δ=partnerTrial C capEq z target T drawCap M P Δ := by
  simp only [partnerTrialPrepared,partnerTrial,partnerPrepared_eq]

/-- The measured seed and measured fixed-table phases realize both
branches of the far-regime birthday draw. -/
def run (capEq : C.cap=4*BlockSize ws) (T P Δ R : ℕ) : Law (Result (ws:=ws) (os:=os)) :=
  let seeds := QRACMConcreteSeed.run C
  let settings := mapLaw seeds Prod.fst
  let M := Fintype.card (Input ws os)
  let directRounds := directCap M (Fintype.card (Address C)) (BlockSize ws) Δ
  letI : NeZero directRounds := ⟨(rationalCap_pos ..).ne'⟩
  let shortRounds := shortDrawCap R
  letI : NeZero shortRounds := ⟨by unfold shortRounds shortDrawCap; omega⟩
  thenLaw (mapLaw settings (early C)) <|
    thenLaw (bindLaw settings fun z => direct C z directRounds) <|
      bindLaw seeds fun v => partnerTrialPrepared C capEq v.1 (Fin.cast capEq v.2) T shortRounds M P Δ

private theorem uniform_cast_bind {A B : Type} [Fintype A] [Fintype B]
    {m n : ℕ} (same : m=n) [NeZero m] [NeZero n] (p : Law A) (f : A × Fin n → Law B) :
    bindLaw (HashMoments.withUniformLabel (T:=Fin m) p) (fun v => f (v.1,Fin.cast same v.2)) =
      bindLaw (HashMoments.withUniformLabel (T:=Fin n) p) f := by
  subst n
  rfl

private theorem seed_bind (capEq : C.cap=4*BlockSize ws)
    (f : C.Settings × Fin (4*BlockSize ws) → Law (Result (ws:=ws) (os:=os))) :
    bindLaw (QRACMConcreteSeed.run C) (fun v => f (v.1,Fin.cast capEq v.2)) =
      bindLaw (HashMoments.withUniformLabel (T:=Fin (4*BlockSize ws)) (tables C)) f := by
  rw [QRACMConcreteSeed.run_eq]
  exact uniform_cast_bind capEq (tables C) f

theorem run_eq (capEq : C.cap=4*BlockSize ws) (T P Δ R : ℕ) :
    run C capEq T P Δ R = thenLaw (mapLaw (tables C) (early C))
      (QRACMPaddedDraw.run (tables C) (key ws os) (readResidue C capEq) (readExact C) T P Δ R) := by
  simp only [run,QRACMPaddedDraw.run,QRACMConcreteSeed.settings_eq,direct_eq,partnerTrialPrepared_eq,partnerTrial_eq]
  exact congrArg (thenLaw _) (congrArg (thenLaw _) (seed_bind C capEq (fun z =>
    partnerAttempt (key ws os) (readResidue C capEq z) T (shortDrawCap R) (Fintype.card (Input ws os)) P Δ)))

/-- The measured draw at the original executable short-test entry point. -/
def surplusDraw (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (T Δ : ℕ) :
    Law (Result (ws:=ws) (os:=os)) :=
  let test := PESSProof.Dictionary.balancedTest ws d
  if h : test=none then
    run (QRACMConcreteDraw.concrete ws os d hd h) rfl T
      (QRACMConcretePolynomialDraw.overhead ws os) Δ (2^d)
  else pureLaw (test.bind (QRACMConcreteSurplusDraw.shortOutput ws os))

theorem surplusDraw_eq (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (T Δ : ℕ) :
    surplusDraw ws os d hd T Δ=QRACMConcreteSurplusDraw.draw ws os d hd T Δ := by
  unfold surplusDraw QRACMConcreteSurplusDraw.draw
  by_cases test : PESSProof.Dictionary.balancedTest ws d=none
  · simp only [test,dite_true]
    exact run_eq ..
  · simp only [test,dite_false]

end
end PESS.QRACMConcretePhysicalDraw
