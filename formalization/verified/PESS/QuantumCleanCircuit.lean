module

public import PESS.BooleanCompiler
public import PESS.QuantumAngleWorkspace

@[expose] public section

/-!
# From native basis execution to arbitrary clean quantum states

This is the linear-extension step needed when a classical reversible
compiler is inserted into a quantum algorithm.  The circuit is the actual
list of X/CNOT/Toffoli gates, and the physical state may be an arbitrary
superposition.  No assumption of a classical input state is made.
-/

open scoped BigOperators

namespace PESS.QuantumCleanCircuit

open QuantumAmplification

def classicalEquiv {w : ℕ} (code : List (BooleanCompiler.Gate w)) :
    BooleanCompiler.State w ≃ BooleanCompiler.State w where
  toFun := BooleanCompiler.stepList code
  invFun := BooleanCompiler.stepList code.reverse
  left_inv := BooleanCompiler.stepList_reverse code
  right_inv := by
    intro x
    simpa only [List.reverse_reverse] using BooleanCompiler.stepList_reverse code.reverse x

def permutationState {A : Type*} (e : A ≃ A) (v : State A) : State A :=
  fun y => v (e.symm y)

theorem permutationState_mass {A : Type*} [Fintype A] (e : A ≃ A) (v : State A) :
    mass (permutationState e v) = mass v := by
  exact e.symm.sum_comp (fun x => Complex.normSq (v x))

theorem permutationState_inverse {A : Type*} (e : A ≃ A) (v : State A) :
    permutationState e.symm (permutationState e v) = v := by
  funext x
  simp only [permutationState, Equiv.symm_symm, Equiv.symm_apply_apply]

def nativeState {w : ℕ} (code : List (BooleanCompiler.Gate w)) :=
  permutationState (classicalEquiv code)

theorem nativeState_mass {w : ℕ} (code : List (BooleanCompiler.Gate w))
    (v : State (BooleanCompiler.State w)) : mass (nativeState code v) = mass v :=
  permutationState_mass _ _

theorem nativeState_append {w : ℕ} (first second : List (BooleanCompiler.Gate w))
    (v : State (BooleanCompiler.State w)) :
    nativeState (first ++ second) v = nativeState second (nativeState first v) := by
  funext x
  simp only [nativeState, permutationState, classicalEquiv, Equiv.coe_fn_symm_mk,
    List.reverse_append, BooleanCompiler.stepList_append]

/-- Embed a logical state into a chosen physical subspace, with zero amplitude
outside that subspace. The definition is linear even before injectivity. -/
noncomputable def embedState {A B : Type*} [Fintype A] (e : A → B) (v : State A) : State B := by
  classical
  exact fun y => ∑ x, if e x = y then v x else 0

theorem embedState_apply {A B : Type*} [Fintype A] (e : A → B)
    (he : Function.Injective e) (v : State A) (x : A) : embedState e v (e x) = v x := by
  classical
  unfold embedState
  have hp (z : A) : e z = e x ↔ z = x := he.eq_iff
  simp_rw [hp]
  simp

theorem embedState_outside {A B : Type*} [Fintype A] (e : A → B)
    (v : State A) (y : B) (hy : ∀x, e x ≠ y) : embedState e v y = 0 := by
  classical
  simp only [embedState, hy, ↓reduceIte, Finset.sum_const_zero]

/-- A clean injective basis layout preserves total Born mass exactly. -/
theorem embedState_mass {A B : Type*} [Fintype A] [Fintype B] (e : A → B)
    (he : Function.Injective e) (v : State A) : mass (embedState e v) = mass v := by
  classical
  let s := Finset.univ.image e
  have hs : (∑ y ∈ s, Complex.normSq (embedState e v y)) =
      ∑ y, Complex.normSq (embedState e v y) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hout : ∀x, e x ≠ y := by
      intro x hx
      exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    rw [embedState_outside e v y hout, Complex.normSq_zero]
  unfold mass
  rw [← hs]
  unfold s
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  simp only [embedState_apply e he]

/-- A proved clean basis action implies exact execution on every superposition.
This supplies the bridge from reversible-circuit theorems to quantum semantics. -/
theorem refinement {A B : Type*} [Fintype A] (physical : B ≃ B)
    (logical : A ≃ A) (e : A → B) (action : ∀x, physical (e x) = e (logical x))
    (v : State A) :
    permutationState physical (embedState e v) =
      embedState e (permutationState logical v) := by
  classical
  funext y
  have hp (x : A) : e x = physical.symm y ↔ e (logical x) = y := by
    constructor
    · intro h
      rw [← action x, h, physical.apply_symm_apply]
    · intro h
      apply physical.injective
      rw [action x, physical.apply_symm_apply]
      exact h
  simp only [permutationState, embedState]
  simp_rw [hp]
  simpa only [logical.symm_apply_apply] using
    logical.sum_comp (fun x => if e x = y then v (logical.symm x) else 0)

theorem native_refinement {A : Type*} [Fintype A] {w : ℕ}
    (code : List (BooleanCompiler.Gate w)) (logical : A ≃ A)
    (e : A → BooleanCompiler.State w)
    (action : ∀x, BooleanCompiler.stepList code (e x) = e (logical x))
    (v : State A) : nativeState code (embedState e v) =
      embedState e (permutationState logical v) :=
  refinement (classicalEquiv code) logical e action v

/-- Construct a literal little-endian basis label from its bits. -/
def fromBits : (w : ℕ) → (Fin w → Bool) → BooleanCompiler.State w
  | 0, _ => 0
  | w + 1, f =>
    ⟨(if f 0 then 1 else 0) + 2 * (fromBits w (fun i => f i.succ)).val, by
      have ht := (fromBits w (fun i => f i.succ)).isLt
      rw [pow_succ]
      split <;> omega⟩

theorem fromBits_read (w : ℕ) (f : Fin w → Bool) (i : Fin w) :
    BooleanCompiler.read i (fromBits w f) = f i := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · cases hf : f 0 <;> simp [BooleanCompiler.read, fromBits, Nat.testBit_zero, hf]
    · have hdiv : ((if f 0 then 1 else 0) + 2 * (fromBits w (fun j => f j.succ)).val) / 2 =
          (fromBits w (fun j => f j.succ)).val := by
        split <;> omega
      change (((if f 0 then 1 else 0) + 2 * (fromBits w (fun j => f j.succ)).val).testBit
        (k.val + 1)) = f k.succ
      rw [Nat.testBit_succ, hdiv]
      exact ih (fun j => f j.succ) k

theorem fromBits_injective (w : ℕ) : Function.Injective (fromBits w) := by
  intro f g h
  funext i
  simpa only [fromBits_read] using congrArg (BooleanCompiler.read i) h

end PESS.QuantumCleanCircuit
