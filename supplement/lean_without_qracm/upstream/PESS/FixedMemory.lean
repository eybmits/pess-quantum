module

public import PESS.QuantumAmplification
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The stated fixed coherent-read memory primitive

A table read XORs a fixed classical word into a target register and keeps
the address. Its basis action is an involutive permutation; the induced
finite quantum operation preserves mass and is self-inverse. This makes
the memory semantics explicit. Fast physical access is the declared model
assumption, not a claim that an exponential table has a small circuit.
-/

namespace PESS.FixedMemory

open scoped BigOperators
open PESS.QuantumAmplification

abbrev Word (w : ℕ) := Fin w → Bool
abbrev Register (a w : ℕ) := Fin a × Word w

def readBasis {a w : ℕ} (table : Fin a → Word w) (r : Register a w) : Register a w :=
  (r.1, fun b => Bool.xor (r.2 b) (table r.1 b))

theorem readBasis_involutive {a w : ℕ} (table : Fin a → Word w) :
    Function.Involutive (readBasis table) := by
  intro r
  apply Prod.ext
  · rfl
  · funext b
    simp [readBasis]

def readEquiv {a w : ℕ} (table : Fin a → Word w) : Register a w ≃ Register a w where
  toFun := readBasis table
  invFun := readBasis table
  left_inv := readBasis_involutive table
  right_inv := readBasis_involutive table

theorem read_keeps_address {a w : ℕ} (table : Fin a → Word w) (r : Register a w) :
    (readBasis table r).1 = r.1 := rfl

theorem read_into_zero {a w : ℕ} (table : Fin a → Word w) (j : Fin a) :
    readBasis table (j, fun _ => false) = (j, table j) := by
  apply Prod.ext
  · rfl
  · funext b
    simp [readBasis]

def readState {a w : ℕ} (table : Fin a → Word w) (v : State (Register a w)) :
    State (Register a w) := fun r => v (readBasis table r)

theorem readState_inverse {a w : ℕ} (table : Fin a → Word w)
    (v : State (Register a w)) : readState table (readState table v) = v := by
  funext r
  simp only [readState, readBasis_involutive table r]

theorem readState_add {a w : ℕ} (table : Fin a → Word w)
    (v u : State (Register a w)) : readState table (v + u) = readState table v + readState table u := rfl

theorem readState_smul {a w : ℕ} (table : Fin a → Word w)
    (c : ℂ) (v : State (Register a w)) : readState table (c • v) = c • readState table v := rfl

theorem readState_mass {a w : ℕ} (table : Fin a → Word w)
    (v : State (Register a w)) : mass (readState table v) = mass v := by
  unfold mass readState
  exact (readEquiv table).sum_comp (fun r => Complex.normSq (v r))

end PESS.FixedMemory
