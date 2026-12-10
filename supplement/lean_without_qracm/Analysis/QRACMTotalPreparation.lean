import Analysis.QRACMPreparedDecoders

/-! Prepare the actual word register before attempting coherent erasure.
The state is normalized even if distinct words have the same half sum. -/
namespace PESS.QRACMTotalPreparation
set_option maxRecDepth 3500
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumCleanCircuit PaperWindowRecovery
open PaperWindowValidated PaperWindowSearchCircuit PaperWindowTickets PaperWindowErasure
open QRACMPrepared
noncomputable section
open Classical

variable {U V A : Type} [Fintype U] [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]
variable {b q : ℕ} [NeZero q]
variable (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b) (nr : V → BitVec b)

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

def encode : U ⊕ V → (Bool × ZMod q) × BitVec b
  | .inl x => ((false,a x),nl x)
  | .inr x => ((true,c x),nr x)

omit [Fintype U] [Fintype V] [Nonempty V] [NeZero q] in
theorem encode_injective (hl : Function.Injective nl) (hr : Function.Injective nr) :
    Function.Injective (encode a c nl nr) := by
  rintro (x|x) (y|y) h <;> simp only [encode,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
    false_and,true_and,Sum.inl.injEq,Sum.inr.injEq] at h ⊢
  · exact hl h.2
  · exact hr h.2

private def amplitude (U V : Type) [Fintype U] [Fintype V] : ℂ :=
  (Real.sqrt ((Fintype.card U:ℝ)+Fintype.card V):ℂ)⁻¹

def rawSector := embedState (encode a c nl nr) (fun _ => amplitude U V)

private theorem sector_mass (hl : Function.Injective nl) (hr : Function.Injective nr) :
    mass (rawSector a c nl nr) = 1 := by
  rw [rawSector,embedState_mass _ (encode_injective a c nl nr hl hr)]
  have pos : 0 < (Fintype.card U:ℝ) + Fintype.card V := by
    have := Fintype.card_pos (α:=V); positivity
  simp [mass, amplitude, Fintype.card_sum, Complex.normSq_ofReal,Real.mul_self_sqrt pos.le,pos.ne']

def initialWord (ell : ℕ) : State ((Bool × ZMod q) × RecoveryWorkspace A ell b) :=
  fun z => rawSector a c nl nr (z.1,z.2.2) * plane (initial (A:=A)) (20*(ell+1)) z.2.1

theorem initialWord_mass (hl : Function.Injective nl) (hr : Function.Injective nr) (ell : ℕ) :
    mass (initialWord (A:=A) a c nl nr ell) = 1 := by
  let t := 20*(ell+1)
  have init : mass (initial (A:=A)) = 1 := by
    simp [initial,separate,mass,Fintype.sum_prod_type,ket,apply_ite]
  have pl : mass (plane (initial (A:=A)) t) = 1 := by
    simp only [mass,plane,map_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin t) x => Complex.normSq (initial (A:=A) x))]
    change (∏ _ : Fin t, mass (initial (A:=A))) = 1
    simp [init]
  have h := sector_mass a c nl nr hl hr
  rw [← h]
  unfold mass initialWord
  simp only [Fintype.sum_prod_type, Complex.normSq_mul]
  apply Finset.sum_congr rfl
  intro bit _
  apply Finset.sum_congr rfl
  intro xy _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro word _
  rw [← Finset.mul_sum]
  change _ * mass (plane (initial (A:=A)) t) = _
  rw [pl,mul_one]

omit [NeZero q] in
private theorem sector_one {X : Type} [Fintype X] (g : X → ZMod q) (name : X → BitVec b)
    (hg : Function.Injective g) (v : ZMod q) (w : BitVec b) (amp : ℂ) :
    (∑ x, if g x = v ∧ name x = w then amp else 0) =
      amp * ExcessFourier.profile g v * (if w = owner g name v then 1 else 0) := by
  rw [ExcessFourier.profile_eq_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g x = v
  · subst v
    rw [owner_at g name hg x]
    by_cases hw : name x = w
    · simp [hw]
    · simp [hw,Ne.symm hw]
  · simp [hx]

omit [Nonempty V] in
theorem initialWord_eq (hl : Function.Injective a) (hr : Function.Injective c) (ell : ℕ) :
    initialWord (A:=A) a c nl nr ell =
      input (halfAmp a c) (original a c nl nr) (20*(ell+1)) := by
  funext z
  rcases z with ⟨⟨j,v⟩,s,w⟩
  cases j <;> simp only [initialWord,rawSector,embedState,Fintype.sum_sum_type,encode,Prod.mk.injEq,
    Bool.false_eq_true,Bool.true_eq_false,eq_self,false_and,
    true_and,ite_false,Finset.sum_const_zero,add_zero,zero_add,input,halfAmp,original,ite_true,Pi.smul_apply,smul_eq_mul]
  · rw [sector_one a nl hl]
    by_cases h : w = owner a nl v <;> simp [amplitude,withWord,h]
  · rw [sector_one c nr hr]
    by_cases h : w = owner c nr v <;> simp [amplitude,withWord,h]

def frequency (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V) (ell : ℕ) :=
  QuantumHadamard.liftLeft halfFourier (recovery (validated a c nl nr rl rr) (20*(ell+1))
    (initialWord (A:=A) a c nl nr ell))

theorem frequency_mass (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)
    (hl : Function.Injective nl) (hr : Function.Injective nr) (ell : ℕ) :
    mass (frequency a c nl nr rl rr ell) = 1 := by
  rw [frequency,Unitary.mass_preserved,Unitary.mass_preserved,initialWord_mass _ _ _ _ hl hr]

omit [Nonempty V] in
theorem frequency_eq (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)
    (hl : Function.Injective a) (hr : Function.Injective c) (ell : ℕ) :
    frequency a c nl nr rl rr ell = recoveredFrequency a c nl nr rl rr ell := by
  rw [frequency, initialWord_eq a c nl nr hl hr]
  rfl

end
end PESS.QRACMTotalPreparation
