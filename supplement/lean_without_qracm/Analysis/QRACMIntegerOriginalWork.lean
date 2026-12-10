import Analysis.QRACMIntegerExecution
import Analysis.QRACMNearOriginalWork
import Analysis.QRACMFarOriginal

/-! Original-input integer QRACM dispatch. All three branches retain the
law of their measured histories and meter the branch selected on the input. -/
namespace PESS.QRACMIntegerOriginalWork

open DenseBin DenseAlgorithmLaw DenseAlgorithmTape IntegerStructure IntegerKey IntegerPermutation
open QRACMExecutionBudget FiniteAbelianPolynomial
open scoped BigOperators
open Classical

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option quotPrecheck false

abbrev Answer := QRACMFarRun.Answer
abbrev Meter := QRACMFarMeter.Meter
abbrev Exponent (n : ℕ) := (2:ℝ)^(11*(n:ℝ)/50)

structure Charged (n : ℕ) where
  flow : DenseAlgorithmExecution.Execution (Option (Answer n))
  meter : flow.History → Meter

def Charged.prepend {n : ℕ} (charge : ℕ) (e : Charged n) : Charged n :=
  ⟨e.flow,fun h => (⟨charge,0,0⟩ : Meter).follow (e.meter h)⟩

abbrev Charged.output {n : ℕ} (e : Charged n) := e.flow.output

def Charged.Fits {n : ℕ} (e : Charged n) (work : ℝ) (bits : ℕ) :=
  ∀ h : e.flow.History, let M := e.meter h
    (M.work:ℝ)≤work ∧ M.bits≤bits ∧ (M.cells:ℝ)≤work

def wrap {n : ℕ} (e : HybridExecution.Execution (Option (Answer n))) : Charged n :=
  ⟨e.flow,fun h => let u := e.usage h; ⟨u.work,u.activeBits,u.retainedRecords⟩⟩

variable {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)

abbrev Near := distance (weights (sorted a) n)^5≤(2:ℤ)^(4*n)

abbrev modulus (hn : 15≤n) (near : Near a) := (QRACMNear.plan a hp hn near).key.q
abbrev Sampler := ∀ (hn : 15≤n) (near : Near a), ℕ→HybridExecution.Execution (Option (ZMod (modulus a hp hn near)))
variable (draw : Sampler a hp)

private def farRun : Charged n :=
  let e := DenseAlgorithmExecution.Execution.atom (QRACMFarOriginal.run a) []
  ⟨e.mapped Prod.snd,QRACMFarOriginal.meter a⟩

private theorem far_output (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (farRun a).output=QRACMFarPhysical.run a := by
  exact QRACMFarOriginal.run_marginal a far

private theorem far_of_not_near (h : ¬ Near a) :
    ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n) := by
  push_cast
  by_contra! hlt
  have pos : 0≤distance (weights (sorted a) n) := by
    unfold distance
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply h
  apply (pow_le_pow_left₀ pos hlt.le 5).trans
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

/-- Polynomial sampler charges are required only on the scales the actual
near-branch controller can query. -/
def SamplerLaw (t bits : ℕ→ℕ) : Prop :=
  ∀ (hn : 15≤n) (near : Near a),
    let p := QRACMNear.plan a hp hn near
    let q := p.key.q
    letI : NeZero q := ⟨p.key.positive.ne'⟩
    let m := PaperModular.prefixLength q
    ∀ G∈QRACMNearOriginalWork.guesses p.key,
      (draw hn near G).output=QRACMNearOriginalWork.sampler p.key G ∧
      Fits (draw hn near G) ((t m:ℝ)*(q:ℝ)^((11:ℝ)/40)) (bits m)

/-- A deterministic finite cutoff and an input-based distance test select
the branch without generating any of the unused histories. -/
def run : Charged n :=
  if large : 5120≤n then
    let check := QRACMIntegerDispatch.test a
    (if near : check.1=true then
      let hnear := (QRACMIntegerDispatch.spec a).1.mp near
      wrap (QRACMNearOriginalWork.run a hp (by omega) hnear (draw (by omega) hnear))
    else farRun a).prepend (1+check.2)
  else (wrap (QRACMFiniteScan.execute a)).prepend 1

theorem run_output {t bits : ℕ→ℕ} (sampler : SamplerLaw a hp draw t bits) :
    (run a hp draw).output=QRACMIntegerExecution.run a hp := by
  by_cases large : 5120≤n
  · by_cases near : (QRACMIntegerDispatch.test a).1=true
    · simp only [run,QRACMIntegerExecution.run,dite_eq_left large,dite_eq_left near]
      exact QRACMNearOriginalWork.run_output a hp (by omega) ((QRACMIntegerDispatch.spec a).1.mp near) _
        (fun G g => (sampler (by omega) ((QRACMIntegerDispatch.spec a).1.mp near) G g).1)
    · simp only [run,QRACMIntegerExecution.run,dite_eq_left large,dite_eq_right near]
      exact far_output a (far_of_not_near a (fun h => near ((QRACMIntegerDispatch.spec a).1.mpr h)))
  · simp only [run,QRACMIntegerExecution.run,dite_eq_right large]
    rfl

private def finiteEnvelope (L : ℕ) : ℕ :=
  (((4*L+7)*2^L+4)+1)*2^L+1+(4*L+1)*2^L+4*(L+1)^2+2

private def baseEnvelope : ℕ := finiteEnvelope 5120

private theorem base_work {L : ℕ} (small : n≤L) : (IntegerFiniteWork.run a).2≤finiteEnvelope L := by
  let ws := List.ofFn a
  let xs := (IntegerFiniteWork.domain n).1
  have len : xs.length=2^n := by simp [xs,IntegerFiniteWork.domain_value,PESSProof.Integer.masks_length]
  have p : 2^n≤2^L := Nat.pow_le_pow_right (by decide) small
  have each (x : List Bool) (hx : x∈xs) :
      (IntegerFiniteWork.batch ws xs x).2≤(4*L+7)*2^L+4 := by
    have xlen : x.length=n := (PESSProof.Integer.mem_masks_iff n _).mp (IntegerFiniteWork.domain_value n ▸ hx)
    have step (y : List Bool) : (IntegerFiniteWork.check ws x y).2≤4*L+6 := by
      have s := IntegerHeadlinePrimary.sumKey_work ws x
      have t := IntegerHeadlinePrimary.sumKey_work ws y
      change (IntegerHeadlinePrimary.sumKey ws x).2+(IntegerHeadlinePrimary.sumKey ws y).2+2*x.length+4≤_
      have wl : ws.length=n := List.length_ofFn
      rw [wl] at s t
      omega
    have b := IntegerShortWork.first_cost (IntegerFiniteWork.check ws x) xs _ (fun y _ => step y)
    rw [len,show 4*L+6+1=4*L+7 by omega] at b
    have h := Nat.mul_le_mul_left (4*L+7) p
    change (IntegerShortWork.first (IntegerFiniteWork.check ws x) xs).2+2≤_
    exact (Nat.add_le_add_right b 2).trans (by omega)
  have scan := IntegerShortWork.first_cost (IntegerFiniteWork.batch ws xs) xs _ each
  have masks := (IntegerFiniteWork.domain_work n).trans
    (Nat.mul_le_mul (by omega : 4*n+1≤4*L+1) p)
  rw [len] at scan
  have b := Nat.add_le_add_right (Nat.mul_le_mul_left (((4*L+7)*2^L+4)+1) p) 1
  have squares := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : n+1≤L+1) 2)
  change (IntegerShortWork.first (IntegerFiniteWork.batch ws xs) xs).2+
    (IntegerFiniteWork.domain n).2+4*(n+1)^2+2≤_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (scan.trans b) masks) squares) 2

private theorem dispatch_bounded : Bounded QRACMIntegerDispatch.overhead := by
  exact bound_of% 5*(variable_bound+1)*variable_bound+4*variable_bound+
    variable_bound*(3*variable_bound+11)+8*variable_bound+6

private theorem near_bounded : Bounded QRACMNearOriginalWork.overhead := by
  have fee : Bounded QRACMNearMaskLift.fee :=
    bound_of% 2*((variable_bound+3)*variable_bound+variable_bound+1)+20*variable_bound+14
  exact bound_of% 2*(19*variable_bound+27)+(3*variable_bound+1)+(variable_bound+1)+(4*variable_bound+3)+fee

abbrev runtime (r : ℕ→ℕ) (n : ℕ) :=
  1+QRACMIntegerDispatch.overhead n+
    (3*r n+QRACMNearOriginalWork.overhead n)+QRACMFarOriginal.inputEnvelope n+
    QRACMFarScheduleWork.cellsEnvelope n+baseEnvelope

abbrev space (b : ℕ→ℕ) (n : ℕ) := b n+QRACMFarSpaceWork.workspaceEnvelope n

private theorem runtime_bounded {r : ℕ→ℕ} (hr : Bounded r) : Bounded (runtime r) := by
  have f : Bounded QRACMFarOriginal.inputEnvelope := QRACMFarOriginal.input_bounded
  have c : Bounded QRACMFarScheduleWork.cellsEnvelope := QRACMFarPolynomial.cells_bounded
  have k := constant baseEnvelope
  exact bound_of% 1+dispatch_bounded+(3*hr+near_bounded)+f+c+k

private theorem space_bounded {b : ℕ→ℕ} (hb : Bounded b) : Bounded (space b) :=
  add hb QRACMFarPolynomial.workspace_bounded

private theorem majorize {f : ℕ→ℕ} (h : Bounded f) : ∃ g, Bounded g ∧ ∀ m n, m≤n → f m≤g n := by
  obtain ⟨C,d,prev⟩ := h
  refine ⟨fun n => C*(n+1)^d,⟨C,d,fun _ => le_rfl⟩,fun m n le => (prev m).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) _)

private theorem prefix_bound (hn : 15≤n) (near : Near a) :
    PaperModular.prefixLength (modulus a hp hn near)≤n := by
  let p := QRACMNear.plan a hp hn near
  exact (PaperModular.prefix_bounds p.key.positive p.key.fits).1.trans p.len

private theorem all_paths {t bits r b : ℕ→ℕ} (sampler : SamplerLaw a hp draw t bits)
    (hr : ∀ m n, m≤n → QRACMSignedPrefixWork.runtime t m≤r n)
    (hb : ∀ m n, m≤n → QRACMSignedPrefixWork.qubits bits m≤b n) :
    (run a hp draw).Fits ((runtime r n:ℝ)*Exponent n) (space b n) := by
  have one : (1:ℝ)≤Exponent n := Real.one_le_rpow (by norm_num) (by positivity)
  have epos : 0≤Exponent n := by positivity
  have grow (x : ℕ) : (x:ℝ)≤(x:ℝ)*Exponent n := le_mul_of_one_le_right (by positivity) one
  have dispatch := (QRACMIntegerDispatch.spec a).2
  have control : ((1+(QRACMIntegerDispatch.test a).2:ℕ):ℝ)≤((1+QRACMIntegerDispatch.overhead n:ℕ):ℝ)*Exponent n := by
    apply le_trans _ (grow _)
    exact_mod_cast Nat.add_le_add_left dispatch 1
  by_cases large : 5120≤n
  · by_cases hn : (QRACMIntegerDispatch.test a).1=true
    · rw [run,dite_eq_left large]
      dsimp only
      rw [dite_eq_left hn]
      intro h
      let near := (QRACMIntegerDispatch.spec a).1.mp hn
      let u := (QRACMNearOriginalWork.run a hp (by omega) near (draw (by omega) near)).usage h
      let m := PaperModular.prefixLength (modulus a hp (by omega) near)
      have fit := QRACMNearOriginalWork.all_paths a hp (by omega) near (draw (by omega) near)
        t bits (fun G g => (sampler (by omega) near G g).2)
      have pay := QRACMExecutionBudget.path (by positivity) fit h
      have len := prefix_bound a hp (by omega) near
      have times : ((3*QRACMSignedPrefixWork.runtime t m+QRACMNearOriginalWork.overhead n:ℕ):ℝ)*Exponent n≤
          ((3*r n+QRACMNearOriginalWork.overhead n:ℕ):ℝ)*Exponent n := by
        apply mul_le_mul_of_nonneg_right _ epos
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hr m n len)) _
      change ((1+(QRACMIntegerDispatch.test a).2+u.work:ℕ):ℝ)≤_ ∧
        max 0 u.activeBits≤_ ∧ ((max 0 u.retainedRecords:ℕ):ℝ)≤_
      rw [Nat.zero_max,Nat.zero_max]
      have step : (3*(QRACMSignedPrefixWork.runtime t m:ℝ)+QRACMNearOriginalWork.overhead n)*Exponent n≤
          ((3*r n+QRACMNearOriginalWork.overhead n:ℕ):ℝ)*Exponent n := by
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using times
      have pwork := pay.1.trans step
      have pcells := pay.2.2.trans step
      refine ⟨?_,pay.2.1.trans ((hb m n len).trans (Nat.le_add_right _ _)),?_⟩
      · rw [Nat.cast_add]
        apply (add_le_add control pwork).trans
        rw [←add_mul,←Nat.cast_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+QRACMIntegerDispatch.overhead n+
          (3*r n+QRACMNearOriginalWork.overhead n)≤runtime r n from by unfold runtime; omega)) epos
      · apply pcells.trans
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3*r n+QRACMNearOriginalWork.overhead n≤runtime r n from by unfold runtime; omega)) epos
    · rw [run,dite_eq_left large]
      dsimp only
      rw [dite_eq_right hn]
      intro h
      have far := far_of_not_near a (fun hh => hn ((QRACMIntegerDispatch.spec a).1.mpr hh))
      have pay := QRACMFarOriginal.meter_bound a hp large far h
      change (↑(1+(QRACMIntegerDispatch.test a).2+(QRACMFarOriginal.meter a h).work):ℝ)≤_ ∧
        (QRACMFarOriginal.meter a h).bits≤_ ∧ ((QRACMFarOriginal.meter a h).cells:ℝ)≤_
      refine ⟨?_,pay.2.1.trans (Nat.le_add_left _ _),?_⟩
      · rw [Nat.cast_add]
        apply (add_le_add control pay.1).trans
        rw [←add_mul,←Nat.cast_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+QRACMIntegerDispatch.overhead n+
          QRACMFarOriginal.inputEnvelope n≤runtime r n from by unfold runtime; omega)) epos
      · apply pay.2.2.trans
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show QRACMFarScheduleWork.cellsEnvelope n≤runtime r n from by unfold runtime; omega)) epos
  · rw [run,dite_eq_right large]
    intro h
    have hfin := QRACMFiniteScan.path a h
    change ((1+((QRACMFiniteScan.execute a).usage h).work:ℕ):ℝ)≤_ ∧
      ((QRACMFiniteScan.execute a).usage h).activeBits≤_ ∧ (((QRACMFiniteScan.execute a).usage h).retainedRecords:ℝ)≤_
    rw [hfin.1,hfin.2.1,hfin.2.2.2]
    refine ⟨(grow _).trans ?_,Nat.zero_le _,?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+(IntegerFiniteWork.run a).2≤runtime r n from by
        have finite : (IntegerFiniteWork.run a).2≤baseEnvelope := base_work a (L:=5120) (by omega)
        exact (Nat.add_le_add_left finite 1).trans (by unfold runtime; omega))) epos
    · simpa only [Nat.cast_zero] using mul_nonneg (Nat.cast_nonneg (runtime r n)) epos

/-- The measured integer QRACM run has the manuscript exponent, polynomial
active qubits, and original-index success and validity, given the certified
physical sampler at each near-case scale. -/
theorem original {t bits : ℕ→ℕ} (ht : Bounded t) (hb : Bounded bits)
    (sampler : SamplerLaw a hp draw t bits) :
    (run a hp draw).output=QRACMIntegerExecution.run a hp ∧
    (2:ℝ)/3≤success (run a hp draw).output ∧
    (∀ xy, ¬ QRACMFarRun.valid a xy → (run a hp draw).output.weight (some xy)=0) ∧
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ h : (run a hp draw).flow.History, let M := (run a hp draw).meter h
        (M.work:ℝ)≤(T n:ℝ)*Exponent n ∧ M.bits≤B n ∧ (M.cells:ℝ)≤(T n:ℝ)*Exponent n := by
  have law := run_output a hp draw sampler
  have good := QRACMIntegerExecution.correct a hp
  obtain ⟨runtimePoly,bitsPoly⟩ := QRACMSignedPrefixWork.polynomials ht hb
  obtain ⟨r,rr,hr⟩ := majorize runtimePoly
  obtain ⟨b,bb,hb⟩ := majorize bitsPoly
  refine ⟨law,?_,?_,runtime r,space b,runtime_bounded rr,space_bounded bb,all_paths a hp draw sampler hr hb⟩
  · rw [law]
    exact good.1
  · rw [law]
    exact good.2

/-- The two polynomial factors are chosen from the sampler's resource
functions alone and apply simultaneously to all promised original inputs. -/
theorem uniform {t bits : ℕ→ℕ} (ht : Bounded t) (hb : Bounded bits) :
    ∃ T B : ℕ→ℕ, Bounded T ∧ Bounded B ∧
      ∀ {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (draw : Sampler a hp),
        SamplerLaw a hp draw t bits →
        (run a hp draw).output=QRACMIntegerExecution.run a hp ∧
        (2:ℝ)/3≤success (run a hp draw).output ∧
        (∀ xy, ¬ QRACMFarRun.valid a xy → (run a hp draw).output.weight (some xy)=0) ∧
        (run a hp draw).Fits ((T n:ℝ)*Exponent n) (B n) := by
  obtain ⟨runtimePoly,bitsPoly⟩ := QRACMSignedPrefixWork.polynomials ht hb
  obtain ⟨r,rr,hr⟩ := majorize runtimePoly
  obtain ⟨b,bb,hb⟩ := majorize bitsPoly
  refine ⟨runtime r,space b,runtime_bounded rr,space_bounded bb,?_⟩
  intro n a hp draw sampler
  have law := run_output a hp draw sampler
  have good := QRACMIntegerExecution.correct a hp
  refine ⟨law,?_,?_,all_paths a hp draw sampler hr hb⟩
  · rw [law]
    exact good.1
  · rw [law]
    exact good.2

end
end PESS.QRACMIntegerOriginalWork
