import Analysis.FiniteAbelianRankedSource
import Analysis.FiniteAbelianNativeMeasurement

/-! The binary-rank sampler. The computed state, modular-shift circuits and
measurement weights share the same source and randomized iteration choice. -/
namespace PESS.FiniteAbelianImplementation
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution QuantumSourceCircuit QuantumPaddedExecution
open FiniteAbelianCoefficients FiniteAbelianUniform FiniteAbelianRankedSource
noncomputable section
open Classical
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def bits := indexBits (256*(k+1)*(order q)^2)
omit [∀ i,NeZero (q i)] in
theorem bits_dimension : 2^bits q = FiniteAbelianMeasuredSampler.dimension q := indexBits_dimension _

def state (B j : ℕ) :=
  execute (FiniteAbelianRankedSource.prepare q d a (FiniteAbelianNumericSource.precision B) B)
    (init (order q),false) Prod.snd (amplificationCode j) (ket (init (order q),false))

/-- The order map is the mixed-radix encoding of the measured digit registers. -/
def slice (B j : ℕ) (s : Group q) : ℂ :=
  let u := (digits q).symm s
  state q d a B j ((⟨u.val,u.isLt.trans_le (sourceDimension_bounds (order q)).1⟩,true),true)

theorem slice_correct (B j : ℕ) : slice q d a B j =
    fun s => FiniteAbelianMeasuredSampler.workState q d a B j (character q s) := by
  funext s
  unfold slice state
  rw [amplified]
  simp [FiniteAbelianRankedSource.extend,FiniteAbelianRankedSource.read,label]
  rfl

def measure {N : ℕ} (dim : 2^bits q=N) (y : Fin k → ZMod N) (z : State (Group q)) : State (Group q) := by
  subst N
  exact FiniteAbelianNativeMeasurement.registers q (bits q) y (List.finRange k) z

private theorem measure_mass {N : ℕ} [NeZero N] (dim : 2^bits q=N) (y : Fin k → ZMod N) (z : State (Domain q)) :
    mass (measure q dim y (fun s => z (character q s))) =
    mass (FiniteAbelianMeasurement.runRegisters q y (List.finRange k) z) := by
  subst N
  exact FiniteAbelianNativeMeasurement.register_mass q _ _ _

def measured (B j : ℕ) (x : Group q) : ℝ :=
  (∑ y : Fin k → ZMod (FiniteAbelianMeasuredSampler.dimension q),
    if FiniteAbelianMeasurement.decoded q y=x then mass (measure q (bits_dimension q) y (slice q d a B j))
    else 0) + if x=0 then 1-mass (slice q d a B j) else 0

theorem measured_eq (B j : ℕ) (x : Group q) :
    measured q d a B j x=FiniteAbelianMeasuredSampler.outputWeight q d a B j x := by
  unfold measured FiniteAbelianMeasuredSampler.outputWeight
  rw [slice_correct]
  simp_rw [measure_mass]
  rw [show mass (fun s => FiniteAbelianMeasuredSampler.workState q d a B j (character q s)) =
      mass (FiniteAbelianMeasuredSampler.workState q d a B j) by
        exact (labels q).sum_comp (fun χ => Complex.normSq (FiniteAbelianMeasuredSampler.workState q d a B j χ))]

def weight (B : ℕ) (x : Group q) :=
  (∑ j ∈ Finset.range (naturalIterationCap B), measured q d a B j x) / naturalIterationCap B

theorem weight_eq (B : ℕ) (x : Group q) :
    weight q d a B x = (FiniteAbelianMeasuredSampler.sampler q d a B).weight x := by
  simp only [weight,measured_eq,FiniteAbelianMeasuredSampler.sampler]

def sampler (B : ℕ) : DenseBin.Law (Group q) where
  weight := weight q d a B
  weight_nonneg x := weight_eq q d a B x ▸ (FiniteAbelianMeasuredSampler.sampler q d a B).weight_nonneg x
  weight_sum := by simp_rw [weight_eq]; exact (FiniteAbelianMeasuredSampler.sampler q d a B).weight_sum

theorem correct_guess (B : ℕ) (hB : 0 < B) (hM : Fintype.card (Group q) ≤ ∏ i, d i)
    (lo : FiniteAbelianSampler.surplus d a ≤ B) (hi : B ≤ 2*FiniteAbelianSampler.surplus d a) :
    (1:ℝ)/10 ≤ ∑ v, if 2 ≤ FiniteAbelianSampler.counts d a v then (sampler q d a B).weight v else 0 := by
  have hd : ∀ i, 0<d i := by
    intro i
    by_contra! h
    have hz : d i=0 := by omega
    have zero := Finset.prod_eq_zero (s:=Finset.univ) (f:=d) (Finset.mem_univ i) hz
    have := Fintype.card_pos (α:=Group q)
    omega
  simp only [sampler,weight_eq]
  exact FiniteAbelianMeasuredSampler.correct_guess q d a B hB hd hM lo hi

/-- All guesses have the advertised iteration cap. The cubic gate bound
counts the native phase-estimation circuit on every cyclic factor. -/
theorem round_and_measurement_bounds (B : ℕ) (hB : 0<B) :
    (naturalIterationCap B : ℝ) ≤ 32*Real.sqrt B ∧
    ∃ fits : ∀ i,q i≤2^bits q, FiniteAbelianNativeMeasurement.events q (bits q) fits ≤ k*(6009*(bits q+1)^3) := by
  have fits (i : Fin k) : q i ≤ 2^bits q := by
    have h : q i ≤ order q := Nat.le_of_dvd (NeZero.pos _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [bits_dimension]
    let N := 256*(k+1)*(order q)^2
    have ho := NeZero.pos (order q)
    have : NeZero N := ⟨by dsimp [N]; positivity⟩
    apply h.trans (le_trans _ (sourceDimension_bounds N).1)
    dsimp [N]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact ⟨naturalIterationCap_bound B hB, fits,FiniteAbelianNativeMeasurement.events_bound q _ fits⟩

end
end PESS.FiniteAbelianImplementation
