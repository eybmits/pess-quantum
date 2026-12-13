import FibreCount
import FibreTypes
import RankBudget

/-!
## Cardinality of a lifted fibre of typical matrices

At a cut, charge one ordinary type bound per free block. Descending one
level at a time then charges only the conditional type bound for a child of
a known parent. When the total is known there is an additional option of
charging every free row conditional on the total. The result uses exactly
the minimum in the finite exceptional-rank calculation.
-/

namespace PESS.ClassicalBridge.Matrices.Fibre
open Finset Submodule Module SparseProjection Typical Encoding ClassicalMass Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100001

variable {m : ℕ}

def poly (m : ℕ) := ((m+1)^((Fintype.card Column)^2))^100000
def envelope (m u : ℕ) := poly m ^ 16 * 2^(u*m)

theorem poly_pos (m : ℕ) : 0 < poly m :=
  pow_pos (pow_pos (Nat.succ_pos _) _) _

theorem price_pos (m u : ℕ) : 0 < price m u :=
  Nat.mul_pos (poly_pos m) (pow_pos (by decide) _)

def descent (v : Columns m) (B : Map m) : ℕ → ℕ
  | 0 => 0
  | k+1 => descent v B k + free v B k * Gnum k

def cut (v : Columns m) (B : Map m) (k : ℕ) :=
  (nodes k - rank v B k) * Bnum k + descent v B k

/-- Count the remaining choices when the sequences at level k are known. -/
theorem descent_card (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (ht : ∀ v ∈ s, typical v) (hg : ∀ v ∈ s, graph v₀ B = graph v B)
    (k : ℕ) (hk : k ≤ 4) (hp : fixed s (level k)) :
    s.card ^ 100000 ≤ poly m ^ (16 - nodes k) * 2^(descent v₀ B k * m) := by
  induction k generalizing s with
  | zero =>
    rw [descent, zero_mul, pow_zero, mul_one, show nodes 0 = 16 by rfl,
      Nat.sub_self, pow_zero]
    exact fixed_zero s hp
  | succ k ih =>
    have hseq : choices s k (price m (Gnum k)) := by
      intro j hj
      have hh : j/2 < nodes (k+1) := by rw [twice k hk] at hj; omega
      exact child_choices s ht k j hk hj (agree_seq (k+1) hk _ hh hp)
    let R := poly m ^ (16 - nodes k) * 2^(descent v₀ B k * m)
    have hrest (t : Finset (Columns m)) (hs : t ⊆ s) (h : fixed t (level k)) :
        t.card^100000 ≤ R :=
      ih t (fun v hv => ht v (hs hv)) (fun v hv => hg v (hs hv)) (by omega) h
    apply (down_step s v₀ B hg k hk hp _ R (price_pos _ _) hseq hrest).trans
    have hc : free v₀ B k + (16 - nodes k) ≤ 16 - nodes (k+1) := by
      have h := free_le v₀ B k hk
      have hn : nodes k ≤ 16 := Nat.div_le_self _ _
      rw [twice k hk] at hn ⊢
      omega
    rw [descent, Nat.add_comm (descent v₀ B k)]
    exact combine (poly m) m (Gnum k) (descent v₀ B k) _ _ _ (poly_pos m) hc

/-- The cut may be chosen at any of the five levels. -/
theorem cut_card (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (ht : ∀ v ∈ s, typical v) (hg : ∀ v ∈ s, graph v₀ B = graph v B)
    (k : ℕ) (hk : k ≤ 4) :
    s.card ^ 100000 ≤ envelope m (cut v₀ B k) := by
  have hseq : choices s k (price m (Bnum k)) :=
    fun j hj => block_choices s ht k j hk hj
  let R := poly m ^ (16 - nodes k) * 2^(descent v₀ B k * m)
  have hrest (t : Finset (Columns m)) (hs : t ⊆ s) (h : fixed t (level k)) :
      t.card^100000 ≤ R :=
    descent_card t v₀ B (fun v hv => ht v (hs hv)) (fun v hv => hg v (hs hv)) k hk h
  apply (cut_step s v₀ B hg k hk _ R (price_pos _ _) hseq hrest).trans
  have hn : nodes k ≤ 16 := Nat.div_le_self _ _
  exact combine (poly m) m (Bnum k) (descent v₀ B k) (nodes k - rank v₀ B k)
    16 (16 - nodes k) (poly_pos m) (by omega)

theorem given_card (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (ht : ∀ v ∈ s, typical v) (hg : ∀ v ∈ s, graph v₀ B = graph v B)
    (hr : rank v₀ B 4 = 1) :
    s.card ^ 100000 ≤ envelope m ((16 - rank v₀ B 0) * 36027) := by
  have hseq : choices s 0 (price m 36027) := by
    intro j hj
    exact given_choices s ht j hj (agree_seq 4 (by decide) 0 (by decide)
      (fixed_root s v₀ B hg hr))
  apply (cut_step s v₀ B hg 0 (by decide) _ 1 (price_pos _ _) hseq
    (fun t _ => fixed_zero t)).trans
  rw [mul_one]
  change (poly m * 2^(36027*m))^(16 - rank v₀ B 0) ≤ _
  rw [mul_pow, ← pow_mul, show 36027*m*(16 - rank v₀ B 0) =
    (16 - rank v₀ B 0)*36027*m by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poly_pos m) (Nat.sub_le _ _))

/-- The exponent is in units of one hundred-thousandth of a bit. -/
def cost (v : Columns m) (B : Map m) :=
  SixteenBudget.fibre (rank v B 4) (rank v B 0) (rank v B 1) (rank v B 2) (rank v B 3)

private theorem min_card {x a b : ℕ} (h : x ≤ envelope m a) (g : x ≤ envelope m b) :
    x ≤ envelope m (min a b) := by
  rcases le_total a b with hl | hl
  · rw [min_eq_left hl]; exact h
  · rw [min_eq_right hl]; exact g

/-- Finite exceptional-fibre bound. The reference v₀ fixes a lifted graph
relative to B. There is no assumption on which ranks occur. -/
theorem fibre_card (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (ht : ∀ v ∈ s, typical v) (hg : ∀ v ∈ s, graph v₀ B = graph v B) :
    s.card ^ 100000 ≤ envelope m (cost v₀ B) := by
  have h := cut_card s v₀ B ht hg
  have h₀ : s.card^100000 ≤ envelope m
      ((16 - rank v₀ B 0)*(if rank v₀ B 4 == 1 then 36027 else 38604)) := by
    split
    · rename_i h1
      exact given_card s v₀ B ht hg (by simpa using h1)
    · simpa only [cut, Bnum, descent, Nat.add_zero, show nodes 0 = 16 from rfl] using
        h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  simp only [cut, Bnum, descent, Gnum, free, Nat.zero_add,
    show nodes 1 = 8 from rfl, show nodes 2 = 4 from rfl, show nodes 3 = 2 from rfl,
    show nodes 4 = 1 from rfl] at h₁ h₂ h₃ h₄
  exact min_card (min_card h₀ h₁) (min_card h₂ (min_card h₃ h₄))

end
end PESS.ClassicalBridge.Matrices.Fibre

#print axioms PESS.ClassicalBridge.Matrices.Fibre.descent_card
#print axioms PESS.ClassicalBridge.Matrices.Fibre.cut_card
#print axioms PESS.ClassicalBridge.Matrices.Fibre.given_card
#print axioms PESS.ClassicalBridge.Matrices.Fibre.fibre_card
