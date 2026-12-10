import Analysis.QRACMPreparedAmplification
import Historical.WindowRecovery

/-!
# Complete prepared-factor source on an arbitrary recovery workspace

The loader, label reset and inverse Fourier transform act on their own
registers. Workspace amplitudes from the coherent lookup are left intact,
so their errors are measured on the full joint state.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution QuantumHadamard
open PaperWindowHalves PaperWindowRecovery PaperWindowSearchCircuit

noncomputable section

variable {q : ℕ} [NeZero q]
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

abbrev Half (q : ℕ) := Bool × ZMod q
abbrev WithFlag (q : ℕ) (W : Type) := (Half q × Bool) × W

def appendFlag (v : State (Half q × W)) : State (WithFlag q W) :=
  fun z => if z.1.2 then 0 else v (z.1.1, z.2)

omit [NeZero q] [Fintype W] in
private theorem appendFlag_sub (u v : State (Half q × W)) :
    appendFlag (u - v) = appendFlag u - appendFlag v := by
  funext z
  cases h : z.1.2 <;> simp [appendFlag,h]

theorem appendFlag_mass (v : State (Half q × W)) : mass (appendFlag v) = mass v := by
  unfold mass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun z : Half q × Bool => ∑ w, _)]
  rw [Fintype.sum_prod_type (f := fun z : Half q × W => Complex.normSq (v z))]
  simp only [Fintype.sum_bool, appendFlag, ite_true, Complex.normSq_zero, Finset.sum_const_zero,
    Bool.false_eq_true, ite_false, zero_add]

def flag (z : WithFlag q W) : Bool := z.1.2

def residueEvent (mark : ZMod q → Bool) (z : WithFlag q W) : Bool :=
  flag z && mark z.1.1.2

omit [NeZero q] [Fintype W] in
theorem residueEvent_flag (mark : ZMod q → Bool) (z : WithFlag q W)
    (hz : residueEvent mark z = true) : flag z = true :=
  (Bool.and_eq_true_iff.mp hz).1

def measureQFT : Unitary (Half q × Bool) :=
  liftLeft (liftRight QuantumQFT.inverseFourierUnitary)

theorem measureQFT_apply (v : State (Half q × Bool)) (j : Bool) (k : ZMod q) (f : Bool) :
    measureQFT v ((j,k),f) = inverseQFT (fun t => v ((j,t),f)) k := by
  rw [measureQFT, liftLeft_apply, liftRight_apply]
  rfl

theorem residueEvent_sum (mark : ZMod q → Bool) (v : State (WithFlag q W)) :
    markedMass (residueEvent mark) v =
      ∑ j : Bool, ∑ k : ZMod q, ∑ w : W,
        if mark k then Complex.normSq (v (((j,k),true),w)) else 0 := by
  unfold markedMass
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (f := fun z : Half q × Bool => ∑ w : W, _)]
  simp only [Fintype.sum_bool (f := fun f : Bool => ∑ w, _), residueEvent, flag, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ite_false, Finset.sum_const_zero]
  rw [Fintype.sum_prod_type]
  simp only [add_zero, Fintype.sum_bool]

private theorem flag_sum (v : State (WithFlag q W)) :
    markedMass flag v = ∑ j : Bool, ∑ k : ZMod q, ∑ w : W,
      Complex.normSq (v (((j,k),true),w)) := by
  have h : flag (q := q) (W := W) = residueEvent (fun _ : ZMod q => true) := by
    funext z
    simp [residueEvent]
  rw [h, residueEvent_sum]
  simp

private theorem qft_flag (v : State (WithFlag q W)) :
    markedMass flag (liftLeft measureQFT v) = markedMass flag v := by
  rw [flag_sum, flag_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))]
  apply Finset.sum_congr rfl
  intro w _
  simp only [liftLeft_apply, measureQFT_apply]
  exact inverseQFT_mass _

private theorem reset_flag_mass (s : ZMod q → Bool) (v : State (WithFlag q W)) :
    markedMass flag (liftLeft (permutation (reset s)) v) = markedMass flag v := by
  let e := reset s
  have h := e.symm.sum_comp (fun z => ∑ w : W, if z.2 then Complex.normSq (v (z,w)) else 0)
  unfold markedMass
  rw [Fintype.sum_prod_type (f := fun z : WithFlag q W =>
    if flag z then Complex.normSq (liftLeft (permutation (reset s)) v z) else 0)]
  rw [Fintype.sum_prod_type (f := fun z : WithFlag q W =>
    if flag z then Complex.normSq (v z) else 0)]
  exact h

def coefficientUnitary (c : Half q → ℂ) (hc : ∀z, Complex.normSq (c z) ≤ 1) (s : ZMod q → Bool) :
    Unitary (Half q × Bool) :=
  ((controlledLoader c hc).comp (permutation (reset s))).comp measureQFT

/-- Add a zero flag and finish the source without disturbing its workspace. -/
def complete (c : Half q → ℂ) (hc : ∀z, Complex.normSq (c z) ≤ 1) (s : ZMod q → Bool)
    (v : State (Half q × W)) : State (WithFlag q W) :=
  liftLeft (coefficientUnitary c hc s) (appendFlag v)

theorem complete_mass (c : Half q → ℂ) (hc : ∀z, Complex.normSq (c z) ≤ 1) (s : ZMod q → Bool)
    (v : State (Half q × W)) : mass (complete c hc s v) = mass v := by
  rw [complete, Unitary.mass_preserved, appendFlag_mass]

theorem complete_error (c : Half q → ℂ) (hc : ∀z, Complex.normSq (c z) ≤ 1) (s : ZMod q → Bool)
    (u v : State (Half q × W)) : mass (complete c hc s u - complete c hc s v) = mass (u - v) := by
  let U₀ : Unitary (WithFlag q W) := liftLeft (coefficientUnitary c hc s)
  have h : U₀ (appendFlag u - appendFlag v) = U₀ (appendFlag u) - U₀ (appendFlag v) :=
    U₀.toLinearEquiv.map_sub _ _
  change mass (U₀ (appendFlag u) - U₀ (appendFlag v)) = _
  rw [← h, ← appendFlag_sub, Unitary.mass_preserved, appendFlag_mass]

theorem complete_flag_upper (c : Half q → ℂ) (hc : ∀z, Complex.normSq (c z) ≤ 1)
    (hclip : ∀z, Complex.normSq (c z) ≤ 1 / 4) (s : ZMod q → Bool)
    (v : State (Half q × W)) : markedMass flag (complete c hc s v) ≤ mass v / 4 := by
  have hexec : complete c hc s v = liftLeft measureQFT
      (liftLeft (permutation (reset s)) (liftLeft (controlledLoader c hc) (appendFlag v))) := by
    funext z
    simp only [complete, coefficientUnitary]
    rfl
  rw [hexec, qft_flag, reset_flag_mass, flag_sum]
  have rhs : mass v / 4 = ∑ j : Bool, ∑ k : ZMod q, ∑ w : W,
      Complex.normSq (v ((j,k),w)) / 4 := by
    unfold mass
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type (f := fun z : Half q => ∑ w, _)]
    simp_rw [Finset.sum_div]
  rw [rhs]
  refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun w _ => ?_)))
  rw [liftLeft_apply, controlledLoader_apply]
  simp only [controlledLoad, appendFlag, ite_true, Bool.false_eq_true, ite_false, mul_zero,
    add_zero, Complex.normSq_mul]
  have h := mul_le_mul_of_nonneg_right (hclip (j,k)) (Complex.normSq_nonneg (v ((j,k),w)))
  linarith

end
end PESS.QRACMPrepared
