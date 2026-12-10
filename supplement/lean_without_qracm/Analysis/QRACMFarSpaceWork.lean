import Analysis.QRACMFarMetadataWork
import Analysis.QRACMConcreteRecordWork

/-! Native quantum workspace and captured QRACM cells of each reached far
trial. All counts use the same measured seeds, draws and continuation. -/
namespace PESS.QRACMFarSpaceWork

open QRACMFarHistoryWork QRACMFarPhysicalWork QRACMFarTrialWork QRACMFarRun QRACMFarList
open QRACMFarMetadataWork QRACMConcreteSearchWork QRACMConcreteTable
open DenseBin DenseAlgorithmLaw SearchBudget
open PESSProof.Dictionary IntegerStructure IntegerKey IntegerPermutation

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ) (t : Tag a)
variable (ok : balancedTest (pivot a t) (d a t)=none)

abbrev C := table a t ok

def workspaceEnvelope (n : ℕ) := max (FiniteAbelianUniformExecution.bitBound (n+6))
  (searchBits 2 (widthEnvelope n) (stepsEnvelope n) (ticketEnvelope n))

private theorem cap_direct : QRACMConcreteTrialHistory.D (C a t ok) (threshold a t)=longCap a t ok := by
  simp [QRACMConcreteTrialHistory.D,longCap,Population]

private theorem workspace_steps (promise : total a+1<2^n) (cap : ℕ) (hcap : cap≤maxCap a t ok) :
    uniformBits (C a t ok) cap≤workspaceEnvelope n := by
  have ⟨w,s⟩ := reader_envelopes a t ok promise
  have l := (Nat.size_le_size hcap).trans (cap_size a t ok promise)
  unfold workspaceEnvelope
  apply le_max_of_le_right
  unfold uniformBits searchBits QRACMConcretePhaseWork.bitBound FiniteAbelianUniformExecution.bitBound
  gcongr

private def exactBits (stage : directStage a t ok) : ℕ :=
  let C := C a t ok
  bits (QRACMConcreteDirectPrefix.Domain C) (QRACMConcreteDirectPhase.code C stage.1).code
    (QRACMConcreteDirectPhase.selected C stage.1) (QRACMConcreteTrialHistory.D C (threshold a t))

private def residueBits (stage : residueStage a t ok) : ℕ :=
  let C := C a t ok
  let z := stage.1.1.1
  let short := bits (Address C) (QRACMConcreteShortPhase.code C z).code
    (QRACMConcreteShortPhase.selected C z) (drawCap a t)
  let sample := retained a t ok stage
  let partner := (stage.2.map fun _ => bits (Address C) (QRACMConcretePartnerPhase.code C z sample).code
    (QRACMConcretePartnerPhase.selected C z sample) (tailCap a t ok)).getD 0
  max short partner

/-- The measured stage reuses quantum work registers. A conservative sum
would also be polynomial, but the stage accounting uses their maximum. -/
def workspace (h : ledger a t ok) : ℕ :=
  max (FiniteAbelianUniformExecution.bitBound (QRACMConcreteSeed.width (C a t ok)))
    ((h.2.map fun d => max (exactBits a t ok d.1) ((d.2.map (residueBits a t ok)).getD 0)).getD 0)

theorem workspace_bound (promise : total a+1<2^n) (h : ledger a t ok) :
    workspace a t ok h≤workspaceEnvelope n := by
  let C := C a t ok
  have ⟨_,_,capBits⟩ := parameters a t ok promise
  have seed : QRACMConcreteSeed.width C≤n+6 := by
    have bound := QRACMConcreteWidthWork.size_add_le C.cap 1
    simp only [Nat.size_one] at bound
    change C.cap.size≤n+4 at capBits
    change (C.cap+1).size≤_
    omega
  have seedSpace : FiniteAbelianUniformExecution.bitBound (QRACMConcreteSeed.width C)≤workspaceEnvelope n := by
    unfold workspaceEnvelope
    apply le_max_of_le_left
    unfold FiniteAbelianUniformExecution.bitBound
    gcongr
  have exactSpace (d : directStage a t ok) : exactBits a t ok d≤workspaceEnvelope n := by
    let j := d.2
    let q := QRACMConcreteTrialHistory.D C (threshold a t)
    have hp : 0<q := Nat.zero_lt_of_lt j.isLt
    have fit : q≤maxCap a t ok := by
      change QRACMConcreteTrialHistory.D (table a t ok) (threshold a t)≤_
      rw [cap_direct]
      exact le_max_left ..
    exact (direct_cost C d.1 q j.val hp j.isLt.le).2.1.trans (workspace_steps a t ok promise q fit)
  have residueSpace (r : residueStage a t ok) : residueBits a t ok r≤workspaceEnvelope n := by
    let q := drawCap a t
    let k := tailCap a t ok
    let z := r.1.1.1
    let sample := retained a t ok r
    have hp : 0<q := by unfold q drawCap QRACMDraw.shortDrawCap; omega
    have fit : q≤maxCap a t ok := (le_max_left q k).trans (le_max_right ..)
    have first := (short_cost C z q 0 hp (Nat.zero_le _)).2.1.trans (workspace_steps a t ok promise q fit)
    have maxK : k≤maxCap a t ok := (le_max_right q k).trans (le_max_right ..)
    have kpos : 0<k := rationalCap_pos ..
    have final := (partner_cost C z sample k 0 kpos (Nat.zero_le _)).2.1.trans
      (workspace_steps a t ok promise k maxK)
    apply max_le first
    cases h : r.2 with
    | none => simp
    | some j => simpa only [h,Option.map_some,Option.getD_some] using final
  apply max_le seedSpace
  cases d : h.2 with
  | none => simp
  | some stages =>
    simp only [Option.map_some,Option.getD_some]
    apply max_le (exactSpace stages.1)
    cases stages.2 with
    | none => simp
    | some r => exact residueSpace r

abbrev tableEnvelope (n : ℕ) :=
  (6*(n+1)+2)*4*(n+2)*2^30+
    (4000*W n)*(16*W n)*(19+2*W n+(n+1))*2^9*(n+2)+(4000*W n+(6*(n+1)+2)+1)

private theorem table_cells (promise : total a+1<2^n) (z : (C a t ok).Settings) (kind : QRACMConcretePayload.Mode) :
    (QRACMConcretePhaseWork.records (C a t ok) z kind:ℝ)≤(tableEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let C := C a t ok
  have len : (pivot a t).length≤QRACMFarBudget.block n := by simp [pivot,firstBlock]
  have h := QRACMConcreteRecordWork.table_records_exponent C n len rfl z kind
  have ⟨dims,_⟩ := dimensions a t promise
  have ⟨wv,_,_⟩ := parameters a t ok promise
  have rounded : C.w.size≤C.w := Nat.size_le.mpr (Nat.lt_two_pow_self ..)
  have w : C.w.size≤W n := rounded.trans wv
  have rows : (pivot a t).length≤n+1 := by omega
  have rowsStrong : (pivot a t).length≤n := by unfold QRACMFarBudget.block at len; omega
  have p : QRACMConcreteRecordWork.paramCount (ws:=pivot a t) (os:=outside a t)≤6*(n+1)+2 := by
    unfold QRACMConcreteRecordWork.paramCount
    omega
  apply h.trans
  unfold QRACMConcreteRecordWork.correctionScale QRACMConcreteRecordWork.pivotScale
    QRACMConcreteRecordWork.fixedRecords tableEnvelope
  have wr : (C.w:ℝ)≤W n := by exact_mod_cast wv
  have ws : (C.w.size:ℝ)≤W n := by exact_mod_cast w
  have rh : ((pivot a t).length:ℝ)≤n+1 := by exact_mod_cast rows
  have pp : (QRACMConcreteRecordWork.paramCount (ws:=pivot a t) (os:=outside a t):ℝ)≤6*(n+1)+2 := by exact_mod_cast p
  push_cast
  change ((QRACMConcreteRecordWork.paramCount (ws:=pivot a t) (os:=outside a t):ℝ)*4*((pivot a t).length+1)*2^30+
    (4000*(C.w:ℝ))*(16*(C.w:ℝ))*(19+2*(C.w.size:ℝ)+(pivot a t).length)*2^9*((pivot a t).length+1)+
    (4000*(C.w:ℝ)+QRACMConcreteRecordWork.paramCount (ws:=pivot a t) (os:=outside a t)+1))*_≤_
  gcongr <;> norm_num

/-- Conservative QRACM cells for all stages in the ledger. A phase's two
executions can share its array, so double counting is safe. -/
def cells (h : ledger a t ok) : ℕ :=
  let C := C a t ok
  (h.2.map fun d => 2*(QRACMConcretePhaseWork.records C d.1.1 .exact)+
    (d.2.map fun r =>
      let b := retained a t ok r
      2*(QRACMConcretePhaseWork.records C r.1.1.1 .residue + (b.card*(b.card.log2+2)+1))).getD 0).getD 0

theorem cells_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) (history : ledger a t ok) :
    (cells a t ok history:ℝ)≤
      (4*(tableEnvelope n:ℝ)+2*((n:ℝ)+4)*(roundsEnvelope n:ℝ)+2)*2^(11*(n:ℝ)/50) := by
  let C := C a t ok
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let F := (tableEnvelope n:ℝ)*E
  have e : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  have nn : 0≤F := by positivity
  have dcap : drawCount a t≤rounds a t ok := by
    have p : 0<drawCap a t := by unfold drawCap QRACMDraw.shortDrawCap; omega
    have a₀ := Nat.le_mul_of_pos_right (drawCount a t) p
    change drawCount a t≤longCap a t ok+drawCount a t*drawCap a t+tailCap a t ok
    omega
  have bound := counted_rounds a t promise far cutoff ok
  have rcap : (roundsFactor a t:ℝ)≤roundsEnvelope n := by exact_mod_cast rounds_factor_bound a t promise
  have draw : (drawCount a t:ℝ)≤(roundsEnvelope n:ℝ)*E := by
    apply (show (drawCount a t:ℝ)≤rounds a t ok by exact_mod_cast dcap).trans
    exact bound.trans (mul_le_mul_of_nonneg_right rcap (by positivity))
  have records (z : C.Settings) (kind : QRACMConcretePayload.Mode) :
      (QRACMConcretePhaseWork.records C z kind:ℝ)≤F := table_cells a t ok promise z kind
  have sampleCost (r : residueStage a t ok) :
      let b := retained a t ok r
      (b.card*(b.card.log2+2)+1:ℕ)≤((n:ℝ)+4)*(roundsEnvelope n:ℝ)*E+E := by
    let b := retained a t ok r
    have sz : b.card≤drawCount a t := QRACMConcretePartnerPrep.sample_card (pivot a t) (outside a t)
      (readResidue C rfl r.1.1) (QRACMConcreteDrawHistory.mapTape Prod.snd r.1.2)
    have len := (dimensions a t promise).1
    have total := Finset.card_le_univ b
    simp only [Fintype.card_fin] at total
    have size := Nat.size_le_size total
    change _≤(2^((pivot a t).length+(outside a t).length):ℕ).size at size
    rw [Nat.size_pow] at size
    have log := QRACMConcreteWidthWork.log2_le_size b.card
    have hl : b.card.log2+2≤n+4 := by omega
    have rh : (b.card.log2:ℝ)+2≤(n:ℝ)+4 := by exact_mod_cast hl
    have rc : (b.card:ℝ)≤(drawCount a t:ℝ) := by exact_mod_cast sz
    push_cast
    exact add_le_add ((mul_le_mul rc rh (by positivity) (by positivity)).trans (by
      calc
        (drawCount a t:ℝ)*((n:ℝ)+4)≤((roundsEnvelope n:ℝ)*E)*((n:ℝ)+4) := mul_le_mul_of_nonneg_right draw (by positivity)
        _ = _ := by ring)) e
  have final : (cells a t ok history:ℝ)≤2*F+2*(F+((n:ℝ)+4)*(roundsEnvelope n:ℝ)*E+E) := by
    cases h : history.2 with
    | none =>
      simp only [cells,h,Option.map_none,Option.getD_none,Nat.cast_zero]
      positivity
    | some d =>
      cases r : d.2 with
      | none =>
        simp only [cells,h,r,Option.map_some,Option.map_none,Option.getD_none,Option.getD_some,Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat]
        linarith only [records d.1.1 .exact,nn,e,show (0:ℝ)≤((n:ℝ)+4)*(roundsEnvelope n:ℝ)*E from by positivity]
      | some rs =>
        let A := QRACMConcretePhaseWork.records C d.1.1 .exact
        let B := QRACMConcretePhaseWork.records C rs.1.1.1 .residue
        let sample := retained a t ok rs
        let S := sample.card*(sample.card.log2+2)+1
        have count : cells a t ok history=2*A+2*(B+S) := by
          simp only [cells,h,r,Option.map_some,Option.getD_some]
          rfl
        have qa : (A:ℝ)≤F := records d.1.1 .exact
        have qb : (B:ℝ)≤F := records rs.1.1.1 .residue
        have qs : (S:ℝ)≤((n:ℝ)+4)*(roundsEnvelope n:ℝ)*E+E := sampleCost rs
        calc
          _ = 2*(A:ℝ)+2*((B:ℝ)+(S:ℝ)) := by exact_mod_cast count
          _ ≤ 2*F+2*(F+(((n:ℝ)+4)*(roundsEnvelope n:ℝ)*E+E)) :=
            add_le_add (mul_le_mul_of_nonneg_left qa (by norm_num))
              (mul_le_mul_of_nonneg_left (add_le_add qb qs) (by norm_num))
          _ = _ := by ring
  exact final.trans_eq (by unfold F E; ring)

end
end PESS.QRACMFarSpaceWork
