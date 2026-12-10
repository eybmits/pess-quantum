import Analysis.QRACMConcreteTable
import Analysis.QRACMPaddedDraw

/-! Run both QRACM draw branches using the existing concrete table's
prime sieve, captured address decoders, and padded label law. -/
namespace PESS.QRACMConcreteDraw

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver
open QRACMConcreteTable QRACMDraw SearchExecution PivotAccess PESSProof.Dictionary

noncomputable section

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)

abbrev concrete := ConcreteDictionary.make ws os d hd ok
abbrev bitWidth := (ws.sum+os.sum).size
abbrev inputWidth := ws.length+os.length
abbrev hashOverhead := ConcreteDense.hashLoss (inputWidth ws os) (bitWidth ws os)

def coarseOverhead : ℕ :=
  1024*(hashOverhead ws os+2)+ConcreteDense.addressLoss (inputWidth ws os) (bitWidth ws os) d

private instance blockNeZero : NeZero (BlockSize ws) := ⟨by unfold BlockSize; positivity⟩
private instance popNonempty : Nonempty (Input ws os) := ⟨⟨0,by unfold Population; positivity⟩⟩

private abbrev capEq : (concrete ws os d hd ok).cap=4*BlockSize ws := rfl
private abbrev seed := (concrete ws os d hd ok).Settings

def earlyTrial : Law (Option (Input ws os × Input ws os)) :=
  mapLaw (tables (concrete ws os d hd ok)) (early (concrete ws os d hd ok))

def run (T P Δ : ℕ) : Law (Option (Input ws os × Input ws os)) :=
  let c := concrete ws os d hd ok
  thenLaw (earlyTrial ws os d hd ok)
    (QRACMPaddedDraw.run (tables c) (key ws os)
      (readResidue c (capEq ws os d hd ok)) (readExact c) T P Δ (2^d))

theorem run_sound (T P Δ : ℕ) (xy : Input ws os × Input ws os)
    (bad : ¬(xy.1≠xy.2 ∧ key ws os xy.1=key ws os xy.2)) :
    (run ws os d hd ok T P Δ).weight (some xy) = 0 := by
  apply thenLaw_support _ _ (fun z => z.1≠z.2 ∧ key ws os z.1=key ws os z.2)
  · intro z hz
    unfold earlyTrial
    exact map_weight_zero _ _ _ (fun w h => hz (early_sound _ w z h))
  · intro z hz
    exact QRACMPaddedDraw.run_sound _ _ _ _ T P Δ (2^d) z hz
  · exact bad

private theorem early_mass :
    success (earlyTrial ws os d hd ok) =
      (tables (concrete ws os d hd ok)).mass (fun w => (early (concrete ws os d hd ok) w).isSome) := by
  classical
  rw [success_expect,earlyTrial,DenseAlgorithmLaw.map_expect]
  unfold Law.mass Law.restricted
  congr 1
  funext w
  by_cases h : (early (concrete ws os d hd ok) w).isSome <;> simp [h]

private theorem mass_union {Ω : Type} [Fintype Ω] (p : Law Ω) (E F : Ω → Prop) :
    p.mass (fun w => E w ∨ F w) ≤ p.mass E+p.mass F := by
  classical
  simp only [DenseAlgorithmRejection.mass_eq_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases he : E w <;> by_cases hf : F w <;> simp [he,hf,p.weight_nonneg]

private theorem label_collision (v w : ℕ) (hv : v≤ws.sum+os.sum) (hw : w≤ws.sum+os.sum)
    (different : v≠w) :
    (tables (concrete ws os d hd ok)).mass (fun t =>
      label (concrete ws os d hd ok) (capEq ws os d hd ok) t v =
        label (concrete ws os d hd ok) (capEq ws os d hd ok) t w) ≤
      (hashOverhead ws os:ℝ)/(BlockSize ws) := by
  let c := concrete ws os d hd ok
  have intDifferent : (v:ℤ)≠(w:ℤ) := by exact_mod_cast different
  have len : ((w:ℤ)-(v:ℤ)).natAbs<2^bitWidth ws os :=
    Nat.lt_of_le_of_lt (by omega : ((w:ℤ)-(v:ℤ)).natAbs≤ws.sum+os.sum) (Nat.lt_size_self _)
  have hc := PaperBirthday.product_hash (s:=c.labels) c.primeP c.primeR c.upper intDifferent len
  have h := ConcreteDense.hash_bound ws os d (inputWidth ws os) (bitWidth ws os) hd ok
    (Nat.le_add_right ..)
  apply le_trans _ (show ((bitWidth ws os:ℝ)/c.P.card)*((bitWidth ws os:ℝ)/c.R.card) ≤ _ by
    simpa [BlockSize] using h)
  simpa only [tables, label, Fin.cast_inj] using hc

private theorem addresses (P : ℕ)
    (overhead : ConcreteDense.addressLoss (inputWidth ws os) (bitWidth ws os) d≤P) :
    ((concrete ws os d hd ok).addressSize:ℝ) ≤ (P:ℝ)*(Population ws os)/(BlockSize ws) := by
  have b := ConcreteDense.address_bound ws os d (inputWidth ws os) (bitWidth ws os) d
    hd ok (Nat.le_add_right ..) (Nat.size_le_size (Nat.le_add_right ..)) le_rfl
  have b' := b.trans (Nat.mul_le_mul_right _ overhead)
  apply (le_div_iff₀ (by unfold BlockSize; positivity)).2
  exact_mod_cast b'

/-- The measured draw succeeds on the concrete table subject to the live
mean and numerical budgets. The distinct fixed pairs appear only in the
proof. The one-table early-collision path is also executed. -/
theorem run_success {D : ℕ} (left right : Fin D → Input ws os)
    (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (valid : ∀ i, left i≠right i ∧ key ws os (left i)=key ws os (right i))
    (T P Δ : ℕ) (hΔ : 0<Δ) (hDK : BlockSize ws≤D) (ΔD : Δ≤2*D)
    (hashBudget : 1024*(hashOverhead ws os+2)≤P)
    (hT : T*BlockSize ws≤Population ws os) (hscale : 4096*P^2*Population ws os≤T*Δ)
    (hB : ((concrete ws os d hd ok).addressSize:ℝ)≤P*(2:ℝ)^d*Population ws os/BlockSize ws)
    (liveMean : (HashMoments.withUniformLabel (T:=Fin (4*BlockSize ws)) (tables (concrete ws os d hd ok))).expect
      (fun z => (markedCount (fun a => (readResidue (concrete ws os d hd ok) (capEq ws os d hd ok) z a).isSome):ℝ))
      ≤ P*Population ws os/BlockSize ws) :
    (5:ℝ)/(72*P) ≤ success (run ws os d hd ok T P Δ) := by
  classical
  let c := concrete ws os d hd ok
  let p := tables c
  let E (w : seed ws os d hd ok) : Prop := (early c w).isSome
  let u := earlyTrial ws os d hd ok
  let v := QRACMPaddedDraw.run p (key ws os) (readResidue c (capEq ws os d hd ok)) (readExact c) T P Δ (2^d)
  have hu : success u ≤ success (thenLaw u v) := by
    simp only [success,attempt_sum_some]
    linarith only [thenLaw_failure_le_first u v]
  have hv : success v ≤ success (thenLaw u v) := by
    simp only [success,attempt_sum_some]
    linarith only [thenLaw_failure_le_second u v]
  have hP : 0<P := (by positivity : 0<1024*(hashOverhead ws os+2)).trans_le hashBudget
  have const : (5:ℝ)/(72*P) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).2
    have h : (1:ℝ)≤P := by exact_mod_cast hP
    linarith
  change _ ≤ success (thenLaw u v)
  by_cases many : (1:ℝ)/8≤p.mass E
  · have hs : success u = p.mass E := early_mass ..
    rw [hs] at hu
    exact const.trans (many.trans hu)
  · have slight : p.mass E < 1/8 := lt_of_not_ge many
    have exactMiss (x : Input ws os) :
        p.mass (fun w => ¬QRACMDraw.covered (key ws os) (readExact c w) x) ≤ 1/4 := by
      rw [DenseAlgorithmRejection.mass_complement]
      have h := (exact_retains c x).trans
        (mass_union p E (fun w => QRACMDraw.covered (key ws os) (readExact c w) x))
      linarith
    let vals (i : Fin D) := keyNat ws os (left i)
    let L := label c (capEq ws os d hd ok)
    let readR := readResidue c (capEq ws os d hd ok)
    have retained (i : Fin D) :
        (1:ℝ)/2 ≤ p.mass (fun w => i ∈ QRACMPaddedDraw.kept readR L vals left right w) := by
      let hit (x : Input ws os) (w : seed ws os d hd ok) :=
        ∃ a, readR (w,L w (keyNat ws os x)) a=some x
      have per (x : Input ws os) : (99:ℝ)/100 ≤ p.mass E+p.mass (hit x) :=
        (residue_retains c (capEq ws os d hd ok) x).trans (mass_union p E (hit x))
      have coverage := intersection_bound p (hit (left i)) (hit (right i))
      have same : keyNat ws os (left i)=keyNat ws os (right i) := by
        have h := (valid i).2
        change ((keyNat ws os (left i):ℕ):ℤ)=((keyNat ws os (right i):ℕ):ℤ) at h
        exact_mod_cast h
      have evEq : (fun w => hit (left i) w ∧ hit (right i) w) =
          (fun w => i ∈ QRACMPaddedDraw.kept readR L vals left right w) := by
        funext w
        rw [QRACMPaddedDraw.mem_kept]
        dsimp only [hit,vals]
        rw [same]
      rw [evEq] at coverage
      linarith [per (left i),per (right i)]
    have hash (i j : Fin D) (hne : vals i≠vals j) :
        p.mass (fun w => L w (vals i)=L w (vals j)) ≤ (hashOverhead ws os:ℝ)/BlockSize ws :=
      label_collision ws os d hd ok _ _ (key_bound ws os (left i)) (key_bound ws os (left j)) hne
    exact (QRACMPaddedDraw.run_success p (key ws os) readR L (readExact c) vals
      left right leftInj rightInj valid (fun _ => rfl) (hashOverhead ws os:ℝ) (by positivity)
      T P Δ (2^d) hP hΔ (by exact_mod_cast hashBudget) hDK ΔD exactMiss retained hash
      (by simpa only [Fintype.card_fin] using hT) (by simpa only [Fintype.card_fin] using hscale)
      (by simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hB)
      (by simpa only [Fintype.card_fin] using liveMean)).trans hv

/-- A concrete probability certificate using deterministic total-address
count for the live mean. This choice includes the exponential address
factor in `P`; it does not yield the sharper manuscript work bound. -/
theorem coarse_success {D : ℕ} (left right : Fin D → Input ws os)
    (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (valid : ∀ i, left i≠right i ∧ key ws os (left i)=key ws os (right i))
    (T Δ : ℕ) (hΔ : 0<Δ) (hDK : BlockSize ws≤D) (ΔD : Δ≤2*D)
    (hT : T*BlockSize ws≤Population ws os)
    (hscale : 4096*(coarseOverhead ws os d)^2*Population ws os≤T*Δ) :
    (5:ℝ)/(72*coarseOverhead ws os d) ≤ success (run ws os d hd ok T (coarseOverhead ws os d) Δ) := by
  let c := concrete ws os d hd ok
  let P := coarseOverhead ws os d
  have hp : ConcreteDense.addressLoss (inputWidth ws os) (bitWidth ws os) d ≤ P := by
    dsimp [P,coarseOverhead]; omega
  have addr := addresses ws os d hd ok P hp
  refine run_success ws os d hd ok left right leftInj rightInj valid T P Δ hΔ hDK ΔD ?_ hT hscale ?_ ?_
  · dsimp [P,coarseOverhead]; omega
  · apply addr.trans
    have pow : (1:ℝ)≤(2:ℝ)^d := one_le_pow₀ (by norm_num)
    have aux := mul_le_mul_of_nonneg_left pow (show (0:ℝ)≤P by positivity)
    rw [mul_one] at aux
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right aux (by positivity)) (by positivity)
  · apply le_trans _ addr
    let joint := HashMoments.withUniformLabel (T:=Fin (4*BlockSize ws)) (tables c)
    rw [← joint.expect_const (c.addressSize:ℝ)]
    apply joint.expect_mono
    intro z
    have h := markedCount_le (fun a => (readResidue c (capEq ws os d hd ok) z a).isSome)
    rw [Fintype.card_fin] at h
    exact_mod_cast h

end
end PESS.QRACMConcreteDraw
