import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/-!
# A concrete random-access memory gate

This file gives a denotation for the addressed swap gate used by QRAQM.
The amplitude action is the linear extension of an explicitly proved basis
permutation. Its norm and the number of nonzero data bits are preserved.
This is a primitive-gate theorem, not the sparse-memory compression theorem
or a resource bound for the PESS algorithm.
-/

namespace PESS.MemoryGate

abbrev Configuration (M : ℕ) := Fin M × Bool × (Fin M → Bool)

def addressedSwap {M : ℕ} (c : Configuration M) : Configuration M :=
  (c.1, c.2.2 c.1, Function.update c.2.2 c.1 c.2.1)

theorem addressedSwap_involutive {M : ℕ} :
    Function.Involutive (@addressedSwap M) := by
  rintro ⟨a, t, mem⟩
  simp [addressedSwap, Function.update_eq_self]

def swapEquiv (M : ℕ) : Configuration M ≃ Configuration M where
  toFun := addressedSwap
  invFun := addressedSwap
  left_inv := addressedSwap_involutive
  right_inv := addressedSwap_involutive

def bitWeight (b : Bool) : ℕ := if b then 1 else 0

def dataWeight {M : ℕ} (c : Configuration M) : ℕ :=
  bitWeight c.2.1 + ∑ a, bitWeight (c.2.2 a)

theorem addressedSwap_preserves_weight {M : ℕ} (c : Configuration M) :
    dataWeight (addressedSwap c) = dataWeight c := by
  classical
  rcases c with ⟨a, t, mem⟩
  have hs (f : Fin M → ℕ) :
      (∑ j, f j) = f a + ∑ j ∈ Finset.univ.erase a, f j := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  simp only [dataWeight, addressedSwap]
  rw [hs (fun j => bitWeight (Function.update mem a t j)), hs (fun j => bitWeight (mem j))]
  simp only [Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase a, bitWeight (Function.update mem a t j)) =
      ∑ j ∈ Finset.univ.erase a, bitWeight (mem j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  omega

abbrev Amplitudes (X : Type*) := X → ℂ

noncomputable def squaredNorm {X : Type*} [Fintype X] (ψ : Amplitudes X) : ℝ :=
  ∑ x, Complex.normSq (ψ x)

def transport {X : Type*} (e : X ≃ X) (ψ : Amplitudes X) : Amplitudes X :=
  fun x => ψ (e.symm x)

theorem transport_add {X : Type*} (e : X ≃ X) (ψ φ : Amplitudes X) :
    transport e (ψ + φ) = transport e ψ + transport e φ := rfl

theorem transport_smul {X : Type*} (e : X ≃ X) (z : ℂ) (ψ : Amplitudes X) :
    transport e (z • ψ) = z • transport e ψ := rfl

theorem transport_inverse {X : Type*} (e : X ≃ X) (ψ : Amplitudes X) :
    transport e.symm (transport e ψ) = ψ := by
  funext x
  simp [transport]

theorem transport_preserves_norm {X : Type*} [Fintype X]
    (e : X ≃ X) (ψ : Amplitudes X) :
    squaredNorm (transport e ψ) = squaredNorm ψ := by
  exact Equiv.sum_comp e.symm (fun x => Complex.normSq (ψ x))

def SupportedAtMost {M : ℕ} (s : ℕ) (ψ : Amplitudes (Configuration M)) : Prop :=
  ∀ c, ψ c ≠ 0 → dataWeight c ≤ s

theorem swap_preserves_support {M s : ℕ} (ψ : Amplitudes (Configuration M))
    (hψ : SupportedAtMost s ψ) :
    SupportedAtMost s (transport (swapEquiv M) ψ) := by
  intro c hc
  have h := hψ (addressedSwap c) hc
  simpa only [addressedSwap_preserves_weight] using h

end PESS.MemoryGate
