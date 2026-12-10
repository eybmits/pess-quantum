import Analysis.QRACMPreparedForwardSlice
import Analysis.QRACMPreparedNativeTotal

/-!
# Normalize the coherent source and append its Fourier scratch

Each time-zero eigenstate is paired with an injective original label.
The literal erasure word is unitary, including on the failed label cases.
This yields a total source with extra scratch for the prepared sampler.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumQFT QuantumHadamard QuantumCleanCircuit
open QuantumShiftCircuit QuantumStateMetric PaperWindowErasure PaperWindowRecovery PaperWindowSearchCircuit

noncomputable section

local instance normalizedForwardBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]

private theorem labeledEigenstates_mass (m bits : ℕ) (hq : q ≤ 2 ^ bits) (u : State (ZMod q)) :
    mass (labeledEigenstates m bits u) = mass u := by
  let e (z : ZMod q × ZMod q) : FourierWorkspace q m bits := ((z.2,0),residueName bits z.1)
  have he : Function.Injective e := by
    intro a b h
    exact Prod.ext (residueName_injective bits hq (congrArg Prod.snd h))
      (congrArg (fun z : FourierWorkspace q m bits => z.1.1) h)
  let u' : State (ZMod q × ZMod q) := fun z => u z.1 * eigen z.1 z.2
  have huv : labeledEigenstates m bits u = embedState e u' := by
    classical
    funext z
    rcases z with ⟨⟨x,y⟩,b⟩
    simp only [labeledEigenstates, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedState,
      Fintype.sum_prod_type, e, u', withWord, initialTime, Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hw : b = residueName bits r <;> by_cases ht : y = 0
    all_goals simp [hw,ht,eq_comm (a:=residueName bits r),eq_comm (a:=(0 : ZMod (2^m)))]
  rw [huv, embedState_mass e he]
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ x : ZMod q, Complex.normSq (u r * eigen r x)) = _
  simp only [Complex.normSq_mul, ← Finset.mul_sum,
    show (∑ x : ZMod q, Complex.normSq (eigen r x)) = 1 from eigen_mass r, mul_one]

variable {W : Type} [Fintype W]

private theorem mass_over_spectators {Y : Type} [Fintype Y] (u : State ((Bool × Y) × W)) :
    mass u = ∑ j : Bool, ∑ w : W, mass (fun y => u ((j,y),w)) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (f := fun z : Bool × Y => ∑ w : W, Complex.normSq (u (z,w)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem forwardOnResidue_mass (n p : ℕ) (hq : q ≤ 2 ^ n) (u : State (Half q × W)) :
    mass (forwardOnResidue n p u) = mass u := by
  rw [mass_over_spectators, mass_over_spectators u]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  change mass (eraseFourierLabel (coherentTimeBits n p) n
    (publicLabeledState q (coherentTimeBits n p) n (fun x => u ((j,x),w)))) = _
  rw [Unitary.mass_preserved, publicLabeledState_eq q _ _ hq, labeledEigenstates_mass _ _ hq]

abbrev ForwardScratch (n p : ℕ) := ZMod (2 ^ coherentTimeBits n p) × BitVec n

def forwardLayout (n p : ℕ) :
    Half q × (ForwardScratch n p × W) ≃ (Bool × FourierWorkspace q (coherentTimeBits n p) n) × W where
  toFun z := ((z.1.1,((z.1.2,z.2.1.1),z.2.1.2)),z.2.2)
  invFun z := ((z.1.1,z.1.2.1.1),((z.1.2.1.2,z.1.2.2),z.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def forwardPrepared (n p : ℕ) (u : State (Half q × W)) :
    State (Half q × (ForwardScratch n p × W)) :=
  forwardOnResidue n p u ∘ forwardLayout n p

def withFourierScratch (n p : ℕ) (u : State (Half q × W)) :
    State (Half q × (ForwardScratch n p × W)) :=
  fun z => if z.2.1 = 0 then u (z.1,z.2.2) else 0

private theorem clean_layout (n p : ℕ) (u : State (Half q × W)) :
    cleanForwardOnResidue n p u ∘ forwardLayout n p =
      withFourierScratch n p (liftLeft halfFourier u) := by
  funext z
  rcases z with ⟨⟨j,x⟩,⟨⟨y,b⟩,w⟩⟩
  change cleanForwardOnResidue n p u ((j,((x,y),b)),w) = _
  rw [cleanForwardOnResidue_eq]
  simp [withFourierScratch, and_comm]

theorem forwardPrepared_mass (n p : ℕ) (hq : q ≤ 2 ^ n) (u : State (Half q × W)) :
    mass (forwardPrepared n p u) = mass u := by
  rw [← forwardOnResidue_mass n p hq u]
  exact (forwardLayout (W:=W) (q:=q) n p).sum_comp (fun z => Complex.normSq (forwardOnResidue n p u z))

theorem forwardPrepared_error (n p : ℕ) (hq : q ≤ 2 ^ n) (u : State (Half q × W)) :
    mass (forwardPrepared n p u - withFourierScratch n p (liftLeft halfFourier u)) ≤
      (1/2 : ℝ)^(2*p) * mass u := by
  rw [← clean_layout]
  have hf := (forwardLayout (W:=W) (q:=q) n p).sum_comp
    (fun z => Complex.normSq ((forwardOnResidue n p u - cleanForwardOnResidue n p u) z))
  exact hf.le.trans (forwardOnResidue_error n p hq u)

def cleanFourierScratch (n p : ℕ) (w : State W) : State (ForwardScratch n p × W) :=
  fun z => if z.1 = 0 then w z.2 else 0

theorem cleanFourierScratch_mass (n p : ℕ) (w : State W) :
    mass (cleanFourierScratch n p w) = mass w := by
  classical
  simp [mass, cleanFourierScratch, Fintype.sum_prod_type, apply_ite]

theorem withFourierScratch_mass (n p : ℕ) (u : State (Half q × W)) :
    mass (withFourierScratch n p u) = mass u := by
  classical
  simp [mass, withFourierScratch, Fintype.sum_prod_type, apply_ite]

omit [NeZero q] [Fintype W] in
theorem withFourierScratch_sub (n p : ℕ) (u v : State (Half q × W)) :
    withFourierScratch n p (u - v) = withFourierScratch n p u - withFourierScratch n p v := by
  funext z
  by_cases h : z.2.1 = 0 <;> simp [withFourierScratch,h]

private theorem mass_triangle_bound {X : Type} [Fintype X] (g k j : State X) :
    mass (g - j) ≤ 2 * (mass (g - k) + mass (k - j)) := by
  have hn := dist_triangle (vector g) (vector k) (vector j)
  simp only [dist_eq_norm, ← vector_sub] at hn
  have hs := pow_le_pow_left₀ (norm_nonneg (vector (g - j))) hn 2
  rw [vector_norm_sq] at hs
  nlinarith only [hs, sq_nonneg (‖vector (g-k)‖ - ‖vector (k-j)‖),
    vector_norm_sq (g-k), vector_norm_sq (k-j)]

variable {U V : Type} [Fintype U] [Fintype V]

theorem forwardPrepared_to_ideal (n ell : ℕ) (hq : q ≤ 2 ^ n) (u : State (Half q × W))
    (hu : mass u = 1) (a : U → ZMod q) (b : V → ZMod q) (w : State W)
    (herr : mass (liftLeft halfFourier u - idealInput a b w) ≤ (1/64 : ℝ)^(ell+2)) :
    mass (forwardPrepared n (3*(ell+2)) u - idealInput a b (cleanFourierScratch n (3*(ell+2)) w)) ≤
      (1/64 : ℝ)^(ell+1) := by
  let p := 3*(ell+2)
  have he : idealInput a b (cleanFourierScratch n p w) =
      withFourierScratch n p (idealInput a b w) := by
    funext z
    by_cases hz : z.2.1 = 0 <;> simp [idealInput, cleanFourierScratch, withFourierScratch, separate, hz]
  rw [he]
  refine (mass_triangle_bound _ (withFourierScratch n p (liftLeft halfFourier u)) _).trans ?_
  rw [← withFourierScratch_sub, withFourierScratch_mass]
  have h := forwardPrepared_error n p hq u
  rw [hu, mul_one, show 2*p = 6*(ell+2) by dsimp [p]; omega, pow_mul,
    show (1/2 : ℝ)^6 = 1/64 by norm_num] at h
  have hstep : (1/64 : ℝ)^(ell+2) = (1/64 : ℝ)^(ell+1) * (1/64) := by
    rw [show ell+2 = (ell+1)+1 by omega, pow_succ]
  have hnonneg : 0 ≤ (1/64 : ℝ)^(ell+1) := by positivity
  linarith only [h, herr, hstep, hnonneg]

end
end PESS.QRACMPrepared
