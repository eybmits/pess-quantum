import Analysis.RandomModularLaw
import Mathlib.Tactic.Linarith

/-! Remove conditioning on the largest convenient complete modulus in the
original independent positive integer model. Fin U represents 1,...,U. -/
namespace PESSAnalysis.RandomOriginal

variable {I : Type*} [Fintype I] {K U : ℕ}

def within (x : I → Fin U) := ∀ i,(x i).val<K

def includeSample (h : K≤U) (x : I → Fin K) (i : I) : Fin U := Fin.castLE h (x i)

def restricted (h : K≤U) (E : (I → Fin U) → Prop) :
    {x : I → Fin U // within (K:=K) x ∧ E x} ≃ {y : I → Fin K // E (includeSample h y)} where
  toFun x := ⟨fun i => ⟨(x.val i).val,x.property.1 i⟩,x.property.2⟩
  invFun y := ⟨includeSample h y.val,fun i => (y.val i).isLt,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def probability (N : ℕ) (E : (I → Fin N) → Prop) : ℚ :=
  (Nat.card {x : I → Fin N // E x} : ℚ)/(N:ℚ)^Fintype.card I

/-- Exact joint event on the original sample space, for an arbitrary retained
event. Taking E=true recovers the conditioning probability. -/
theorem intersection (h : K≤U) (hK : 0<K) (E : (I → Fin U) → Prop) :
    probability U (fun x => within (K:=K) x ∧ E x) =
      ((K:ℚ)/U)^Fintype.card I * probability K (fun y => E (includeSample h y)) := by
  unfold probability
  rw [Nat.card_congr (restricted h E), div_pow]
  have hk : (K:ℚ)≠0 := by exact_mod_cast hK.ne'
  have hu : (U:ℚ)≠0 := by exact_mod_cast (hK.trans_le h).ne'
  field_simp

theorem certain (K : ℕ) (hk : 0<K) : probability (I:=I) K (fun _ => True)=1 := by
  unfold probability
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (by simp)),Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card,Nat.cast_pow]
  exact div_self (pow_ne_zero _ (by exact_mod_cast hk.ne'))

theorem within_probability (h : K≤U) (hK : 0<K) :
    probability (I:=I) U (within (K:=K)) = ((K:ℚ)/U)^Fintype.card I := by
  simpa only [and_true,certain K hK,mul_one] using intersection h hK (fun _ : I → Fin U => True)

private theorem bernoulli (a : ℚ) (lo : 0≤a) (n : ℕ) :
    1-(n:ℚ)*(1-a) ≤ a^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have m := mul_le_mul_of_nonneg_right ih lo
    have j := mul_nonneg (show (0:ℚ) ≤ k by positivity) (sq_nonneg (1-a))
    rw [pow_succ,Nat.cast_succ]
    linarith only [m,j]

/-- Transfer any success lower bound for uniform entries in 1,...,K to
uniform entries in 1,...,U. The loss is explicit for all finite sizes. -/
theorem transfer (h : K≤U) (hK : 0<K) (E : (I → Fin U) → Prop)
    (s : ℚ) (hs : 0≤s) (low : s ≤ probability K (fun y => E (includeSample h y))) :
    (1-(Fintype.card I:ℚ)*(U-K:ℕ)/U)*s ≤ probability U E := by
  classical
  have hu : (0:ℚ)<U := by exact_mod_cast (hK.trans_le h)
  have hk : (0:ℚ)<K := by exact_mod_cast hK
  have H := bernoulli ((K:ℚ)/U) (div_nonneg hk.le hu.le) (Fintype.card I)
  have e : (1-(Fintype.card I:ℚ)*(U-K:ℕ)/U) = 1-(Fintype.card I:ℚ)*(1-(K:ℚ)/U) := by
    rw [Nat.cast_sub h]; field_simp
  rw [e]
  apply (mul_le_mul H low hs (pow_nonneg (div_nonneg hk.le hu.le) _)).trans
  rw [← intersection h hK E]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.card_le_card_of_injective
    (fun z : {x : I → Fin U // within (K:=K) x ∧ E x} => (⟨z.val,z.property.2⟩ : {x : I → Fin U // E x}))
    (fun _ _ e => Subtype.ext (congrArg (fun t : {x : I → Fin U // E x} => t.val) e)))

end PESSAnalysis.RandomOriginal
