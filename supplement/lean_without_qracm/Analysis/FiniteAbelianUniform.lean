import Analysis.FiniteAbelianCoefficients
import PESS.NativeIndexUniform
import PESS.MixedRadix

/-! Uniform preparation for a non-dyadic product order using one padded
binary register, a threshold comparison, one public rotation, and one
amplification step. The mixed-radix encoding enumerates all character labels. -/
namespace PESS.FiniteAbelianUniform
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit
open FiniteAbelianCoefficients
noncomputable section

variable {k : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)]

/-- Use ordinary mixed-radix digits for the computational basis. -/
def digits : Fin (∏ i, q i) ≃ Group q :=
  finPiFinEquiv.symm.trans (Equiv.piCongrRight fun i => (ZMod.finEquiv (q i)).toEquiv)

def label : Fin (∏ i,q i) ≃ FiniteAbelianSampler.Dual (Group q) := (digits q).trans (labels q)

variable (Q : ℕ) [NeZero Q]

abbrev Register := Fin (sourceDimension Q) × Bool

def angleAmplitude : ℝ := Real.sqrt (sourceDimension Q) / (2 * Real.sqrt Q)

omit [NeZero Q] in
private theorem amplitude_sq : (angleAmplitude Q)^2 = (sourceDimension Q:ℝ)/(4*Q) := by
  rw [angleAmplitude,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

private theorem amp_safe : Complex.normSq (angleAmplitude Q : ℂ) ≤ 1 := by
  rw [Complex.normSq_ofReal,← sq,amplitude_sq]
  have h : (sourceDimension Q:ℝ) < 2*(Q:ℝ) := by exact_mod_cast (sourceDimension_bounds Q).2
  have pos : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  apply (div_le_iff₀ (by positivity)).2
  linarith

def coefficient (x : Fin (sourceDimension Q)) : ℂ := if x.val < Q then (angleAmplitude Q : ℂ) else 0

private theorem safe (x : Fin (sourceDimension Q)) : Complex.normSq (coefficient Q x) ≤ 1 := by
  unfold coefficient
  split
  · exact amp_safe Q
  · norm_num

def prepare := QuantumSourceCircuit.prepare (indexUniform Q) (coefficient Q) (safe Q)
def init : Register Q := (0,false)
def flag (x : Register Q) := x.2

def seed := prepare Q (ket (init Q))

private theorem seed_good (x : Fin (sourceDimension Q)) : seed Q (x,true) =
    if x.val < Q then ((2*Real.sqrt Q : ℝ)⁻¹ : ℂ) else 0 := by
  unfold seed prepare init
  rw [prepare_from_uniform _ _ _ (indexUniform_zero Q)]
  have hn : Real.sqrt (sourceDimension Q) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast sourceDimension_pos Q)).ne'
  simp only [coefficient,ite_true]
  split
  · push_cast
    have hc : (Real.sqrt (sourceDimension Q) : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [angleAmplitude, div_eq_mul_inv, mul_assoc, mul_comm, hc]
  · simp

private theorem marked_seed : markedMass (flag Q) (seed Q) = 1/4 := by
  unfold markedMass flag
  simp only [Fintype.sum_prod_type,Fintype.sum_bool, Bool.false_eq_true,ite_false,ite_true,add_zero]
  simp_rw [seed_good]
  have term (j : Fin (sourceDimension Q)) : Complex.normSq
      (if j.val<Q then ((2*Real.sqrt Q : ℝ)⁻¹ : ℂ) else 0) =
      if j.val<Q then (1/(4*(Q:ℝ))) else 0 := by
    split <;> norm_num [Complex.normSq_ofReal,← sq,Real.sq_sqrt (Nat.cast_nonneg Q),one_div]
  simp_rw [term]
  rw [sum_pad (sourceDimension_bounds Q).1 (fun _ : ZMod Q => 1/(4*(Q:ℝ)))]
  simp [ZMod.card,NeZero.ne Q]

private theorem overlap_flip {X : Type*} [Fintype X] (g : X → Bool) (v : State X) :
    overlap v (phaseFlip g v) = ((mass v - 2*markedMass g v : ℝ):ℂ) := by
  unfold overlap phaseFlip mass markedMass
  push_cast
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hv : star (v x) * v x = (Complex.normSq (v x):ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj]
  cases g x <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_neg,hv,Complex.ofReal_zero] <;> ring

/-- This literal preparation and inverse-preparation gate sequence outputs
a uniform rank below Q. The extra qubit is deterministically set. -/
def state := execute (prepare Q) (init Q) (flag Q) (amplificationCode 1) (ket (init Q))

theorem state_at (x : Register Q) :
    state Q x = if x.2 && decide (x.1.val < Q) then ((Real.sqrt Q)⁻¹ : ℂ) else 0 := by
  have norm : mass (seed Q) = 1 := (Unitary.mass_preserved _ _).trans (ket_mass _)
  have ov := overlap_flip (flag Q) (seed Q)
  rw [marked_seed,norm] at ov
  unfold state
  rw [amplificationCode_executes]
  change 2 * overlap (seed Q) (phaseFlip (flag Q) (seed Q)) * seed Q x - phaseFlip (flag Q) (seed Q) x = _
  rw [ov]
  obtain ⟨x,b⟩ := x
  cases b <;> by_cases h : x.val<Q <;> norm_num [flag,phaseFlip,seed_good,h]
  ring

private def signUnitary {X : Type*} [Fintype X] (g : X → Bool) : Unitary X :=
  QuantumQFT.ofMassPreservingEquiv
    { toFun := phaseFlip g
      invFun := phaseFlip g
      left_inv := phaseFlip_twice g
      right_inv := phaseFlip_twice g
      map_add' := by intro v w; funext x; cases h : g x <;> simp [phaseFlip,h,add_comm]
      map_smul' := by intro c v; funext x; cases h : g x <;> simp [phaseFlip,h] }
    (phaseFlip_mass g)

def initialization : Unitary (Register Q) :=
  (((((prepare Q).comp (signUnitary (flag Q))).comp (prepare Q).inverse).comp
      (signUnitary fun x => decide (x ≠ init Q))).comp (prepare Q))

theorem initialization_zero : initialization Q (ket (init Q)) = state Q := by
  let v := (prepare Q).inverse (phaseFlip (flag Q) (seed Q))
  change prepare Q (phaseFlip (fun x => decide (x ≠ init Q)) v) = prepare Q (zeroPhase (init Q) v)
  congr 1
  funext x
  by_cases h : x=init Q <;> simp [phaseFlip,zeroPhase,h]

end
end PESS.FiniteAbelianUniform
