import Analysis.QRACMFarHistoryWork
import Analysis.QRACMFarCutoff

/-! Uniform polynomial bounds for the actual far-trial bit widths and
native search coefficients. -/
namespace PESS.QRACMFarMetadataWork

open QRACMFarPhysicalWork QRACMFarTrialWork QRACMFarRun QRACMFarList
open QRACMConcreteSearchWork QRACMConcreteWidthWork QRACMConcreteTable
open IntegerStructure IntegerKey IntegerPermutation
open PESSProof.Dictionary ConcreteDictionary SearchBudget QRACMDraw

set_option maxHeartbeats 1500000

private theorem size_le_self (x : ℕ) : x.size≤x := Nat.size_le.mpr (Nat.lt_two_pow_self ..)

abbrev W (n : ℕ) := ConcreteDense.width (n+1) (2*n)
abbrev T (n : ℕ) := ConcreteDense.bucketCap (n+1) (2*n)
abbrev Pmax (n : ℕ) := QRACMFarCutoff.overheadBySize (n+1) (2*n)

variable {n : ℕ} (a : Fin n → ℕ) (t : Tag a)
variable (ok : balancedTest (pivot a t) (d a t)=none)

theorem dimensions (promise : total a+1<2^n) :
    (pivot a t).length+(outside a t).length≤n+1 ∧
      ((pivot a t).sum+(outside a t).sum).size≤2*n := by
  have j := List.take_append_drop (QRACMFarBudget.block n) (list a t)
  have l := congrArg List.length j
  have s := congrArg List.sum j
  rw [List.length_append] at l
  rw [List.sum_append] at s
  exact ⟨l ▸ list_width a t,s ▸ list_bits a t promise⟩

theorem parameters (promise : total a+1<2^n) :
    (table a t ok).w≤W n ∧ (table a t ok).T≤T n ∧ (table a t ok).cap.size≤n+4 := by
  let h := (pivot a t).length
  let w := ConcretePrimes.multiplicity (h.choose (d a t)) (pivot a t).sum.size
  have ⟨len,span⟩ := dimensions a t promise
  have hn : h≤n+1 := by unfold h; omega
  have hs : (pivot a t).sum.size≤2*n := (Nat.size_le_size (Nat.le_add_right ..)).trans span
  have wb : w≤W n := by
    apply (ConcretePrimes.cap_in_input_bits _).trans
    unfold W ConcreteDense.width
    gcongr
  have ub : (otherScale h (d a t)).size≤n+2 := by
    have hor := Nat.size_le_size (Nat.div_le_self (2^h) (h.choose (d a t)))
    rw [Nat.size_pow] at hor
    exact hor.trans (by omega)
  have tb : ConcreteDictionary.secondCap h (d a t) w (pivot a t).sum.size≤T n := by
    unfold ConcreteDictionary.secondCap T ConcreteDense.bucketCap
    gcongr
  have cb : (4*2^h:ℕ).size≤n+4 := by
    rw [show (4:ℕ)=2^2 from rfl,←pow_add,Nat.size_pow]
    omega
  exact ⟨wb,tb,cb⟩

private theorem rational_size (B num den : ℕ) : (rationalCap B num den).size≤B.size+den.size+5 := by
  have initial := (rationalCap_rounding B num den).1
  have root := (Nat.sqrt_le_self (B*den/num)).trans (Nat.div_le_self _ _)
  have b : rationalCap B num den≤4*(B*den+1) := initial.trans (by gcongr)
  have h := Nat.size_le_size b
  have hm := size_mul_le B den
  have ha := size_add_le (B*den) 1
  have h4 := size_mul_le 4 (B*den+1)
  change (4*(B*den+1)).size≤3+(B*den+1).size at h4
  simp only [Nat.size_one] at ha
  omega

theorem cap_size (promise : total a+1<2^n) :
    (maxCap a t ok).size≤52+3*n+2*W n+T n+2*Pmax n := by
  let h := (pivot a t).length
  let o := (outside a t).length
  let C := table a t ok
  have ⟨len,_⟩ := dimensions a t promise
  have ⟨wv,tv,_⟩ := parameters a t ok promise
  have cw := (size_le_self C.w).trans wv
  have ct := (size_le_self C.T).trans tv
  have m : (M a t).size=h+o+1 := Nat.size_pow
  have k : (BlockSize (pivot a t)).size=h+1 := Nat.size_pow
  have adr : C.addressSize.size≤18+2*C.w.size+h+o+C.T.size := address_size C
  have p : (P a t).size≤Pmax n :=
    (size_le_self (P a t)).trans (QRACMFarCutoff.overhead_bound a promise t)
  have dcap : (longCap a t ok).size≤52+3*n+2*W n+T n+2*Pmax n := by
    have x := rational_size (M a t*C.addressSize) ((threshold a t)^2) (8*BlockSize (pivot a t))
    have y := size_mul_le (M a t) C.addressSize
    have z := size_mul_le 8 (BlockSize (pivot a t))
    change (8*BlockSize (pivot a t)).size≤4+(BlockSize (pivot a t)).size at z
    change (longCap a t ok).size≤_ at x
    change h+o≤n+1 at len
    change C.w.size≤W n at cw
    change C.T.size≤T n at ct
    omega
  have qcap : (drawCap a t).size≤52+3*n+2*W n+T n+2*Pmax n := by
    have s := Nat.size_le_size (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.sqrt_le_self (2^(d a t))) 1))
    have b := size_mul_le 2 (2^(d a t)+1)
    have e := size_add_le (2^(d a t)) 1
    have dis : d a t≤h := Nat.div_le_self ..
    change (drawCap a t).size≤_ at s
    change (2*(2^(d a t)+1)).size≤2+(2^(d a t)+1).size at b
    simp only [Nat.size_pow,Nat.size_one] at e
    change h+o≤n+1 at len
    omega
  have tcap : (tailCap a t ok).size≤52+3*n+2*W n+T n+2*Pmax n := by
    have x := rational_size C.addressSize (drawCount a t*threshold a t) (4096*(P a t)^2*M a t)
    have y := size_mul_le (4096*(P a t)^2) (M a t)
    have z := size_mul_le 4096 ((P a t)^2)
    have rr := size_mul_le (P a t) (P a t)
    rw [←pow_two] at rr
    change (4096*(P a t)^2).size≤13+((P a t)^2).size at z
    change (tailCap a t ok).size≤_ at x
    change h+o≤n+1 at len
    change C.w.size≤W n at cw
    change C.T.size≤T n at ct
    omega
  apply Nat.size_le.mpr
  apply max_lt_iff.mpr
  exact ⟨Nat.size_le.mp dcap,max_lt_iff.mpr ⟨Nat.size_le.mp qcap,Nat.size_le.mp tcap⟩⟩

abbrev widthEnvelope (n : ℕ) := 80+5*W n+6*(n+1)+2*T n+5*(n+4)+4*n
abbrev stepsEnvelope (n : ℕ) := 102*(n+1)+640+52*W n
abbrev ticketEnvelope (n : ℕ) := 52+3*n+2*W n+T n+2*Pmax n

theorem reader_envelopes (promise : total a+1<2^n) :
    widthBound (table a t ok)≤widthEnvelope n ∧ stepsBound (table a t ok)≤stepsEnvelope n := by
  let C := table a t ok
  have ⟨len,span⟩ := dimensions a t promise
  have ⟨wv,tv,cc⟩ := parameters a t ok promise
  have cw := (size_le_self C.w).trans wv
  have ct := (size_le_self C.T).trans tv
  have width : widthBound C≤widthEnvelope n := by
    change C.w.size≤_ at cw
    change C.T.size≤_ at ct
    change C.cap.size≤_ at cc
    unfold widthBound widthEnvelope
    omega
  have steps : stepsBound C≤stepsEnvelope n := by
    change C.w.size≤_ at cw
    unfold stepsBound stepsEnvelope
    omega
  exact ⟨width,steps⟩

/-- The gate multiplier in the far exponent is uniformly polynomial in
the original integer input length under the manuscript's bit promise. -/
theorem search_factor_bound (promise : total a+1<2^n) :
    searchFactor a t ok≤searchOverhead (widthEnvelope n) (ticketEnvelope n)+
      perRound 2 (widthEnvelope n) (stepsEnvelope n) := by
  let C := table a t ok
  have ⟨width,steps⟩ := reader_envelopes a t ok promise
  have bits := cap_size a t ok promise
  unfold searchFactor
  change searchOverhead (widthBound C) (maxCap a t ok).size+perRound 2 (widthBound C) (stepsBound C)≤_
  unfold searchOverhead perRound QRACMNativeRanks.eventBound FiniteAbelianUniformExecution.gateBound
  unfold QRACMConcretePhaseWork.eventBound
  gcongr

def roundsEnvelope (n : ℕ) := (32*Pmax n+4)*(16*(4096*(Pmax n)^2)*zeta n)+256*(Pmax n)^3+8

def searchEnvelope (n : ℕ) := searchOverhead (widthEnvelope n) (ticketEnvelope n)+
  perRound 2 (widthEnvelope n) (stepsEnvelope n)

/-- The factor on the number of literal capped search rounds is uniform
across tags of an original input. -/
theorem rounds_factor_bound (promise : total a+1<2^n) :
    roundsFactor a t≤roundsEnvelope n := by
  have overhead : P a t≤Pmax n := QRACMFarCutoff.overhead_bound a promise t
  unfold roundsFactor roundsEnvelope chi
  gcongr

/-- A uniformly polynomial explicit coefficient for the native searches
on each retained original-input trial history. -/
theorem history_search_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) (history : QRACMFarHistoryWork.ledger a t ok) :
    (QRACMFarHistoryWork.searchEvents a t ok history:ℝ)≤
      (roundsEnvelope n:ℝ)*(searchEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  apply (QRACMFarHistoryWork.search_exponent a t ok promise far cutoff history).trans
  have r : (roundsFactor a t:ℝ)≤roundsEnvelope n := by exact_mod_cast rounds_factor_bound a t promise
  have s : (searchFactor a t ok:ℝ)≤searchEnvelope n := by exact_mod_cast search_factor_bound a t ok promise
  gcongr

abbrev recordLogEnvelope (n : ℕ) := 6+W n+(n+1)
abbrev recordFactorEnvelope (n : ℕ) := 8*(n+1)+4*n+10*(recordLogEnvelope n)+2*(n+4)+2*T n+39
abbrev captureEnvelope (n : ℕ) := recordFactorEnvelope n*(4000*W n)*(16*W n)*2^9*((n+1)+1)+
  (4000*W n)*(n+1+2*n+7)+2
abbrev sortEnvelope (n : ℕ) := 15*(20+2*Pmax n+zeta n+n)
abbrev ordinaryEnvelope (n : ℕ) := 2*QRACMFarShortWork.shortCoeff (n+1) (2*n)+
  3*QRACMConcreteTableWork.tableCoeff (n+1) (n+1) (2*n) (W n)

theorem capture_factor_bound (promise : total a+1<2^n) :
    QRACMConcreteCaptureBudget.physicalCoeff (table a t ok)≤captureEnvelope n := by
  let C := table a t ok
  let h := (pivot a t).length
  let s := (pivot a t).sum.size
  let pivotCap := PivotAccess.pivotCap h C.d C.w
  have ⟨len,span⟩ := dimensions a t promise
  have ⟨wv,tv,cv⟩ := parameters a t ok promise
  have hn : h≤n+1 := by unfold h; omega
  have sn : s≤2*n := (Nat.size_le_size (Nat.le_add_right ..)).trans span
  have cw := (size_le_self C.w).trans wv
  have c := Nat.size_le_size (Nat.div_le_self (8*C.w*2^h) (h.choose C.d))
  have t := size_mul_le (8*C.w) (2^h)
  have w := size_mul_le 8 C.w
  have l := log2_le_size pivotCap
  change (8*C.w).size≤4+C.w.size at w
  change pivotCap.size≤_ at c
  rw [Nat.size_pow] at t
  have capLog : pivotCap.log2+1≤recordLogEnvelope n := by unfold recordLogEnvelope; omega
  have factor : QRACMConcretePayload.physicalRowFactor C≤recordFactorEnvelope n := by
    change 8*h+2*s+10*(pivotCap.log2+1)+2*C.cap.size+2*C.T+39≤_
    unfold recordFactorEnvelope
    change C.T≤_ at tv
    change C.cap.size≤_ at cv
    omega
  change QRACMConcreteCaptureBudget.physicalCoeff C≤_
  unfold QRACMConcreteCaptureBudget.physicalCoeff captureEnvelope
  change QRACMConcretePayload.physicalRowFactor C*(4000*C.w)*(16*C.w)*2^9*(h+1)+
    (4000*C.w)*(h+s+7)+2≤_
  change C.w≤_ at wv
  gcongr

theorem ordinary_factor_bound (promise : total a+1<2^n) :
    classicalFactor a t ok≤ordinaryEnvelope n := by
  have ⟨len,span⟩ := dimensions a t promise
  have ⟨wv,_,_⟩ := parameters a t ok promise
  have hn : (pivot a t).length≤n+1 := by omega
  have on : (outside a t).length≤n+1 := by omega
  have sn : (pivot a t).sum.size≤2*n := (Nat.size_le_size (Nat.le_add_right ..)).trans span
  have sz := Nat.size_le_size wv
  unfold classicalFactor ordinaryEnvelope QRACMFarShortWork.shortCoeff
  unfold QRACMConcreteTableWork.tableCoeff QRACMConcreteTableWork.primeFactor
    QRACMConcreteTableWork.radiusFactor QRACMConcreteTableWork.rowPrepFactor
  dsimp only
  gcongr

theorem sort_factor_bound (promise : total a+1<2^n) :
    15*((drawCount a t).log2+1)≤sortEnvelope n := by
  have p : (P a t).size≤Pmax n := (size_le_self (P a t)).trans (QRACMFarCutoff.overhead_bound a promise t)
  have z := size_le_self (zeta n)
  have h := size_mul_le (16*chi a t*zeta n) (2^(n/5))
  have i := size_mul_le (16*chi a t) (zeta n)
  have j := size_mul_le 16 (chi a t)
  have k := size_mul_le 4096 ((P a t)^2)
  have m := size_mul_le (P a t) (P a t)
  rw [←pow_two] at m
  change (drawCount a t).size≤_ at h
  rw [Nat.size_pow] at h
  change (16*chi a t).size≤5+(chi a t).size at j
  change (chi a t).size≤13+((P a t)^2).size at k
  have l := log2_le_size (drawCount a t)
  unfold sortEnvelope
  omega

/-- The measured classical work also has a uniform polynomial coefficient
at the far exponent, on the same ledger as the native work. -/
theorem history_classical_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) (history : QRACMFarHistoryWork.ledger a t ok) :
    (QRACMFarHistoryWork.classicalOps a t ok history:ℝ)≤
      ((ordinaryEnvelope n:ℝ)+2*(captureEnvelope n:ℝ)+(sortEnvelope n:ℝ)*(roundsEnvelope n:ℝ))*
        2^(11*(n:ℝ)/50) := by
  apply (QRACMFarHistoryWork.classical_exponent a t ok promise far cutoff history).trans
  have ordinary : (classicalFactor a t ok:ℝ)≤ordinaryEnvelope n := by exact_mod_cast ordinary_factor_bound a t ok promise
  have capture : (QRACMConcreteCaptureBudget.physicalCoeff (table a t ok):ℝ)≤captureEnvelope n := by
    exact_mod_cast capture_factor_bound a t ok promise
  have sort : (15:ℝ)*((drawCount a t).log2+1)≤sortEnvelope n := by exact_mod_cast sort_factor_bound a t promise
  have rounds : (roundsFactor a t:ℝ)≤roundsEnvelope n := by exact_mod_cast rounds_factor_bound a t promise
  gcongr

abbrev seedEnvelope (n : ℕ) := 3*(4000*W n+3)*QRACMNativeRanks.eventBound (n+6)

theorem seed_factor_bound (promise : total a+1<2^n) : seedFactor a t ok≤seedEnvelope n := by
  let C := table a t ok
  have ⟨wv,_,cv⟩ := parameters a t ok promise
  have w : QRACMConcreteSeed.width C≤n+6 := by
    have h := size_add_le C.cap 1
    simp only [Nat.size_one] at h
    change C.cap.size≤n+4 at cv
    change (C.cap+1).size≤_
    omega
  change 3*(4000*C.w+3)*QRACMNativeRanks.eventBound (QRACMConcreteSeed.width C)≤_
  unfold seedEnvelope QRACMNativeRanks.eventBound FiniteAbelianUniformExecution.gateBound
  change C.w≤_ at wv
  gcongr

/-- Gate and measurement work of the entire reached far trial, including
its native seed preparations, with an explicit input-uniform multiplier. -/
theorem native_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5))
    (early direct residueSeed : SeedPath a t ok) (integer residue : (table a t ok).Settings)
    (sample : Finset (Input (pivot a t) (outside a t))) (ticket : Tickets a t ok) :
    (nativeEvents a t ok early direct residueSeed integer residue sample ticket:ℝ)≤
      ((seedEnvelope n:ℝ)+(roundsEnvelope n:ℝ)*(searchEnvelope n:ℝ))*2^(11*(n:ℝ)/50) := by
  apply (native_exponent a t ok promise far cutoff early direct residueSeed integer residue sample ticket).trans
  have seed : (seedFactor a t ok:ℝ)≤seedEnvelope n := by exact_mod_cast seed_factor_bound a t ok promise
  have rounds : (roundsFactor a t:ℝ)≤roundsEnvelope n := by exact_mod_cast rounds_factor_bound a t promise
  have search : (searchFactor a t ok:ℝ)≤searchEnvelope n := by exact_mod_cast search_factor_bound a t ok promise
  gcongr

end PESS.QRACMFarMetadataWork
