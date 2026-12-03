import PESS.CarryCore
import Mathlib.Data.Fintype.Prod

/-! Padding a modular instance with an auxiliary binary word:
the modular excess is retained and every integer collision projects back. -/
namespace PESS.PaperPadding

open CarryCore
variable {X : Type*} [Fintype X] [DecidableEq X]

def key (g : X → ℕ) (q s : ℕ) (xp : X × Fin (2^s)) := g xp.1 + q*xp.2.val

omit [Fintype X] [DecidableEq X] in
theorem project {g : X → ℕ} {q s : ℕ} (hq : 0 < q) {a b : X × Fin (2^s)}
    (hab : a ≠ b) (he : key g q s a = key g q s b) :
    a.1 ≠ b.1 ∧ g a.1 % q = g b.1 % q := by
  change g a.1 + q*a.2.val = g b.1 + q*b.2.val at he
  constructor
  · intro hx
    rw [hx] at he
    have he' : q*a.2.val = q*b.2.val := Nat.add_left_cancel he
    exact hab (Prod.ext hx (Fin.ext (Nat.eq_of_mul_eq_mul_left hq he')))
  · simpa only [Nat.add_mul_mod_self_left] using congrArg (· % q) he

/-- A fixed high quotient aligns every original modular fiber at one exact sum.
The resulting lift is injective on original words and requirements on s include rounding. -/
theorem deficit_preserved (g : X → ℕ) (q s L : ℕ) (hL : L < 2^s)
    (bound : ∀ x, g x / q ≤ L) :
    excess (fun x => g x % q) Finset.univ ≤ excess (key g q s) Finset.univ := by
  let lift (x : X) : X × Fin (2^s) := (x, ⟨L - g x/q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hL⟩)
  have hinj : Function.Injective lift := fun _ _ eq => congrArg Prod.fst eq
  let offset (r : ℕ) := r+q*L
  have ho : Function.Injective offset := fun _ _ eq => Nat.add_right_cancel eq
  have hc (x : X) : key g q s (lift x) = offset (g x % q) := by
    change g x + q*(L-g x/q) = g x % q + q*L
    rw [Nat.mul_sub]
    have hdiv := Nat.mod_add_div (g x) q
    have hb := Nat.mul_le_mul_left q (bound x)
    omega
  rw [← excess_image_of_commuting (g:=key g q s) (φ:=lift) (τ:=offset) Finset.univ hinj ho hc]
  exact excess_mono _ (Finset.subset_univ _)

end PESS.PaperPadding
