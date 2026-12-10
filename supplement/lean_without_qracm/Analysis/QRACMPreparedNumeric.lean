import Analysis.QRACMPreparedExecution
import Historical.WindowFactorsNative

/-!
# Rounded smaller-factor comparison and load

The numeric selector need not choose the same half as exact comparison.
Only the resulting flagged source needs to be close. The exact loader
acts on the rounded complex coefficient, with the same selector reused
for uncomputing the half label.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution QuantumStateMetric QuantumHadamard
open PaperWindowHalves PaperWindowRecovery PaperWindowSearchCircuit

noncomputable section

variable {q : ℕ} [NeZero q]
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

omit [NeZero q] in
theorem selected_clip (l r : ZMod q → PaperWindowCompare.Pair)
    (B : ℝ) (f : ZMod q → ℂ) (z : Half q) :
    Complex.normSq (PaperWindowCompare.selectedAmplitude l r B f z) ≤ 1 / 4 := by
  unfold PaperWindowCompare.selectedAmplitude
  split
  · exact clip_normSq _
  · norm_num

def numericOutput (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B : ℝ)
    (v : State (Half q × W)) : State (WithFlag q W) :=
  let f := PaperWindowCompare.approxLoad a b l r bits
  complete (PaperWindowCompare.selectedAmplitude l r B f)
    (fun z => (selected_clip l r B f z).trans (by norm_num))
    (PaperWindowCompare.choose l r) v

private theorem ideal_finish (a : U → ZMod q) (b : V → ZMod q) (c : Half q → ℂ)
    (hc : ∀z, Complex.normSq (c z) ≤ 1) (s : ZMod q → Bool) (w : State W) :
    complete c hc s (idealInput a b w) =
      separate (measureQFT (permutation (reset s) (controlledLoader c hc (before a b)))) w := by
  funext z
  rw [complete, liftLeft_apply]
  have hslice : (fun t => appendFlag (idealInput a b w) (t,z.2)) = w z.2 • before a b := by
    funext t
    cases ht : t.2 <;> simp [appendFlag, idealInput, separate, before, ht, mul_comm]
  rw [hslice]
  change ((coefficientUnitary c hc s).toLinearEquiv (w z.2 • before a b)) z.1 = _
  rw [map_smul]
  exact mul_comm _ _

variable [Nonempty V]

/-- The state after applying the selector and load to an exactly prepared
half retains the previously verified squared probability-amplitude error,
even with an arbitrary normalized spectator workspace. -/
theorem numerical_ideal_flag_error (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B ε : ℝ)
    (w : State W) (hw : mass w = 1) (ha : Function.Injective a) (hb : Function.Injective b)
    (hQ : q ≤ Fintype.card U * Fintype.card V) (hUV : Fintype.card U ≤ Fintype.card V)
    (hB : 0 < B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B)
    (he : 0 ≤ ε) (hacc : PaperWindowCompare.Accurate a b l r bits ε)
    (hslack : 3 * ε ≤ Real.sqrt (2*B)) :
    markedMass flag (numericOutput a b l r bits B (idealInput a b w) -
      exactOutput a b B (idealInput a b w)) ≤ ε ^ 2 / (32 * B) := by
  let f := PaperWindowCompare.approxLoad a b l r bits
  let u := PaperWindowCompare.post a b l r B f
  let v := afterReset a b B
  have hn : numericOutput a b l r bits B (idealInput a b w) = separate (measureQFT u) w := by
    simp only [numericOutput, ideal_finish]
    rfl
  have hv : exactOutput a b B (idealInput a b w) = separate (measureQFT v) w := by
    simp only [exactOutput, ideal_finish]
    rfl
  have hflag : flag (q := q) (W := W) = residueEvent (fun _ : ZMod q => true) := by
    funext z
    simp [residueEvent]
  rw [hn, hv, hflag, residueEvent_sum]
  have hsum (j : Bool) (k : ZMod q) :
      (∑ z : W, Complex.normSq ((separate (measureQFT u) w - separate (measureQFT v) w)
        (((j,k),true),z))) =
      Complex.normSq (measureQFT u ((j,k),true) - measureQFT v ((j,k),true)) := by
    change (∑ z : W, Complex.normSq (measureQFT u ((j,k),true) * w z -
      measureQFT v ((j,k),true) * w z)) = _
    simp only [← sub_mul, Complex.normSq_mul, ← Finset.mul_sum,
      show (∑ z : W, Complex.normSq (w z)) = 1 from hw, mul_one]
  simp only [ite_true, hsum]
  have hslice (j : Bool) :
      (∑ k : ZMod q, Complex.normSq (measureQFT u ((j,k),true) -
        measureQFT v ((j,k),true))) =
      mass (fun k : ZMod q => u ((j,k),true) - v ((j,k),true)) := by
    simp_rw [measureQFT_apply]
    let F : Unitary (ZMod q) := QuantumQFT.inverseFourierUnitary
    let x := fun k : ZMod q => u ((j,k),true)
    let y := fun k : ZMod q => v ((j,k),true)
    have h : F (x-y) = F x - F y := F.toLinearEquiv.map_sub _ _
    change mass (F x - F y) = mass (x-y)
    rw [← h, Unitary.mass_preserved]
  simp_rw [hslice]
  rw [Fintype.sum_bool]
  have ht (k : ZMod q) : u ((true,k),true) - v ((true,k),true) = 0 := by
    have hc := (PaperWindowCompare.no_clipping a b l r hQ hUV bits he hacc hB hF hslack k).2
    have hu := (PaperWindowCompare.reset_amplitude a b l r B f k hc).2
    rw [show u ((true,k),true) = 0 from hu, show v ((true,k),true) = 0 from (reset_flag a b B k).2,
      sub_zero]
  have hz : mass (fun k : ZMod q => u ((true,k),true) - v ((true,k),true)) = 0 := by
    simp [mass, ht]
  rw [hz, zero_add]
  exact PaperWindowCompare.numerical_spectrum a b l r ha hb hQ hUV bits he hacc hB hF hslack


/-- The rounded factor and comparator can be used after coherent recovery.
The theorem charges the two errors separately and then reflects about the
actual combined state. Neither approximating the magnitude nor choosing a
different half changes the guarantee at the stated precision. -/
theorem numerical_prepared_probability (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B ε : ℝ)
    (w : State W) (hw : mass w = 1) (v : State (Half q × W)) (hv : mass v = 1)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ell : ℕ) (hell : 4 ≤ ell) (hsize : Fintype.card V ≤ 2 ^ ell)
    (herr : mass (v - idealInput a b w) ≤ (1/64 : ℝ) ^ (ell+1))
    (hQ : q ≤ Fintype.card U * Fintype.card V) (hUV : Fintype.card U ≤ Fintype.card V)
    (hB : 0 < B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ))
    (he : 0 ≤ ε) (hacc : PaperWindowCompare.Accurate a b l r bits ε)
    (hslack : 3 * ε ≤ Real.sqrt (2*B)) (hprecision : ε ^ 2 / (32 * B) ≤ (1/64 : ℝ) ^ (ell+1)) :
    (1 : ℝ) / 10 ≤
      averagedEvent (numericOutput a b l r bits B v) flag (residueEvent (collision a b))
        (preparedCap (Fintype.card V)) := by
  let ideal := exactOutput a b B (idealInput a b w)
  let rounded := numericOutput a b l r bits B (idealInput a b w)
  let actual := numericOutput a b l r bits B v
  let hybrid : State (WithFlag q W) := fun z => if flag z then ideal z else actual z
  have hnorm : mass actual = 1 := by
    unfold actual numericOutput
    rwa [complete_mass]
  have hupper : markedMass flag actual ≤ 1 / 4 := by
    unfold actual numericOutput
    exact (complete_flag_upper _ _ (selected_clip l r B _) _ v).trans_eq
      (congrArg (fun m : ℝ => m / 4) hv)
  have hideal : 1 / (128 * (Fintype.card V : ℝ)) ≤ markedMass flag ideal :=
    ideal_flag_lower a b B w hw hQ hUV hB hF hGuess
  have hFpos : 0 < ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) := by
    exact_mod_cast (show (0 : ℝ) <
      (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) by linarith)
  have hg (event : WithFlag q W → Bool) (hs : ∀ z, event z = true → flag z = true) :
      markedMass event hybrid = markedMass event ideal := by
    unfold markedMass
    apply Finset.sum_congr rfl
    intro z _
    cases h : event z with
    | false => simp
    | true => simp [hybrid, hs z h]
  have hsplit : vector (actual - hybrid) = project flag (vector (actual - ideal)) := by
    change vector (actual - hybrid) =
      vector (fun z => if flag z then actual z - ideal z else 0)
    congr 1
    funext z
    cases h : flag z <;> simp [hybrid,h]
  have square (n : ℕ) : ((1/8 : ℝ) ^ n) ^ 2 = (1/64 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hr₁ : ‖project flag (vector (actual - rounded))‖ ≤ (1/8 : ℝ) ^ (ell+1) := by
    apply (project_norm_le _ _).trans
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [vector_norm_sq, square]
    unfold actual rounded numericOutput
    rwa [complete_error]
  have hr₂ : ‖project flag (vector (rounded - ideal))‖ ≤ (1/8 : ℝ) ^ (ell+1) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [square]
    have h := project_norm_sq flag (vector (rounded - ideal))
    change ‖project flag (vector (rounded - ideal))‖ ^ 2 = markedMass flag (rounded - ideal) at h
    rw [h]
    exact (numerical_ideal_flag_error a b l r bits B ε w hw ha hb hQ hUV hB hF he hacc hslack).trans hprecision
  have hclose : ‖vector (actual - hybrid)‖ ≤ (1/8 : ℝ) ^ ell := calc
    _ = ‖project flag (vector actual) - project flag (vector ideal)‖ := by
      rw [hsplit,vector_sub,project_sub]
    _ ≤ ‖project flag (vector actual) - project flag (vector rounded)‖ +
      ‖project flag (vector rounded) - project flag (vector ideal)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖project flag (vector (actual - rounded))‖ +
      ‖project flag (vector (rounded - ideal))‖ := by simp only [vector_sub, project_sub]
    _ ≤ _ := by
      rw [pow_succ] at hr₁ hr₂
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/8) ell]
  have hmass : mass (actual - hybrid) ≤ (1/64 : ℝ) ^ ell := by
    rw [← vector_norm_sq, ← square]
    exact pow_le_pow_left₀ (norm_nonneg _) hclose 2
  have hlo : 1 / (128 * (Fintype.card V : ℝ)) ≤ markedMass flag hybrid := by
    rwa [hg flag (fun _ hz => hz)]
  have hhalf : markedMass flag hybrid / 2 ≤ markedMass (residueEvent (collision a b)) hybrid := by
    rw [hg flag (fun _ hz => hz), hg _ (residueEvent_flag _)]
    exact ideal_collision_half a b B w hw hQ hUV hB hF hFpos
  exact prepared_event_success actual hybrid flag (residueEvent (collision a b)) hnorm hupper
    (residueEvent_flag _) (Fintype.card V) Fintype.card_pos hlo hhalf
    (absolute_to_relative actual hybrid flag ell (Fintype.card V) hell Fintype.card_pos hsize hlo hmass)

/-- Connect the rounded factors to the binary half evaluators whose emitted
numerator words are verified by `PaperWindowFactorsNative.native_value`.
The conditional load in this theorem is an exact rotation for that
rounded coefficient. -/
theorem binary_numeric_probability {m n : ℕ}
    (left : Fin m → ZMod q) (right : Fin n → ZMod q)
    (ha : Function.Injective (ExcessFourier.boxSum (fun _ : Fin m => 2) left))
    (hb : Function.Injective (ExcessFourier.boxSum (fun _ : Fin n => 2) right))
    (hUV : m ≤ n) (hQ : q ≤ 2 ^ (m+n)) (hell : 4 ≤ m+n)
    (B : ℝ) (hB : 1 ≤ B) (w : State W) (hw : mass w = 1)
    (v : State (Half q × W)) (hv : mass v = 1) :
    let a := ExcessFourier.boxSum (fun _ : Fin m => 2) left
    let b := ExcessFourier.boxSum (fun _ : Fin n => 2) right
    let ell := m+n
    let p := 3*(ell+1)
    let l := PaperWindowFactors.digits p (fun _ : Fin m => 2) left
    let r := PaperWindowFactors.digits p (fun _ : Fin n => 2) right
    B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) →
    (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B →
    mass (v - idealInput a b w) ≤ (1/64 : ℝ) ^ (ell+1) →
    (1 : ℝ) / 10 ≤
      averagedEvent (numericOutput a b l r (PaperWindowFactors.bits p) B v) flag
        (residueEvent (collision a b)) (preparedCap (2 ^ n)) := by
  intro a b ell p l r hi lo herr
  let ε := (1/2 : ℝ) ^ p
  have hε : ε = (1/8 : ℝ) ^ (ell+1) := by
    dsimp only [ε, p]
    rw [pow_mul]
    norm_num
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1/8 := by
    rw [hε]
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : (1/8 : ℝ) ≤ 1) (show 1 ≤ ell+1 by omega)
  have hp : ε ^ 2 / (32 * B) ≤ (1/64 : ℝ) ^ (ell+1) := by
    have hεsq : ε ^ 2 = (1/64 : ℝ) ^ (ell+1) := by
      rw [hε, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [← hεsq]
    exact div_le_self (sq_nonneg _) (by linarith)
  have hs : 3 * ε ≤ Real.sqrt (2*B) := by
    have h := Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ 2*B)
    linarith
  let _ : Nonempty (Fin n → Fin 2) := ⟨fun _ => 0⟩
  have hm : Fintype.card (Fin m → Fin 2) = 2 ^ m := by simp
  have hn : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp
  rw [← hn]
  exact numerical_prepared_probability a b l r (PaperWindowFactors.bits p) B ε w hw v hv ha hb
    ell hell (hn ▸ (Nat.pow_le_pow_right (by decide) (by dsimp only [ell]; omega)))
    herr (by rw [hm, hn, ← pow_add]; exact hQ)
    (by rw [hm,hn]; exact Nat.pow_le_pow_right (by decide) hUV) (by linarith) lo hi
    hε₀ (PaperWindowFactors.two_halves p (fun _ : Fin m => 2) (fun _ : Fin n => 2) left right) hs hp

end
end PESS.QRACMPrepared
