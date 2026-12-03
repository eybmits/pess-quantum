module

public import Mathlib.Tactic

/-!
# Complete central fibers in the cyclic padding reduction

The original key `g x` lies below `ell*q`. At every central level `u`,
each input in residue `v` has a unique auxiliary height in `Fin H`.
This file proves that exact fiber equivalence and faithful collision projection.
The bound on bitwise-reduced keys and the cost of a collision algorithm are
separate implementation obligations.
-/

@[expose] public section

namespace PESS.CyclicPadding

variable {α : Type*}

def augmentedKey (g : α → ℕ) (q H : ℕ) (xh : α × Fin H) : ℕ :=
  g xh.1 + xh.2.val * q

theorem auxiliary_height_unique {g q ell H u v : ℕ}
    (hq : 0 < q) (hg : g < ell * q)
    (hu : ell - 1 ≤ u) (huH : u < H) (hres : g % q = v) :
    ∃! h : Fin H, g + h.val * q = v + u * q := by
  have hk : g / q < ell := (Nat.div_lt_iff_lt_mul hq).2 hg
  have hku : g / q ≤ u := by omega
  have hsub : u - g / q < H := lt_of_le_of_lt (Nat.sub_le u (g / q)) huH
  refine ⟨⟨u - g / q, hsub⟩, ?_, ?_⟩
  · have hdecomp : g = v + q * (g / q) := by
      simpa [hres] using (Nat.mod_add_div g q).symm
    have hsum := Nat.add_sub_of_le hku
    change g + (u - g / q) * q = v + u * q
    calc
      g + (u - g / q) * q = v + q * (g / q) + (u - g / q) * q :=
        congrArg (fun z => z + (u - g / q) * q) hdecomp
      _ =
          v + q * (g / q + (u - g / q)) := by ring
      _ = v + u * q := by rw [hsum]; ring
  · intro h hh
    apply Fin.ext
    change h.val = u - g / q
    have hdecomp : g = v + q * (g / q) := by
      simpa [hres] using (Nat.mod_add_div g q).symm
    have hm : (g / q + h.val) * q = u * q := by nlinarith [hh, hdecomp]
    have hsum := Nat.mul_right_cancel hq hm
    omega

/-- Equality of augmented keys preserves the original modular equality. -/
theorem augmented_collision_modulo (g : α → ℕ) (q H : ℕ)
    {x y : α × Fin H} (h : augmentedKey g q H x = augmentedKey g q H y) :
    g x.1 % q = g y.1 % q := by
  have hm := congrArg (fun t => t % q) h
  simpa [augmentedKey, Nat.add_mod] using hm

/-- An augmented collision cannot arise from the same original input. -/
theorem augmented_collision_distinct (g : α → ℕ) {q H : ℕ} (hq : 0 < q)
    {x y : α × Fin H} (hne : x ≠ y)
    (h : augmentedKey g q H x = augmentedKey g q H y) : x.1 ≠ y.1 := by
  intro hxy
  apply hne
  apply Prod.ext hxy
  apply Fin.ext
  have hm : x.2.val * q = y.2.val * q := by
    simpa [augmentedKey, hxy] using h
  exact Nat.mul_right_cancel hq hm

/-- A central integer fiber projects bijectively onto the complete residue fiber. -/
theorem central_fiber_projection_bijective (g : α → ℕ) {q ell H u v : ℕ}
    (hq : 0 < q) (hg : ∀ x, g x < ell * q)
    (hu : ell - 1 ≤ u) (huH : u < H) (hv : v < q) :
    Function.Bijective
      (fun xh : {xh : α × Fin H // augmentedKey g q H xh = v + u * q} =>
        (⟨xh.val.1, by
          have hm := congrArg (fun t => t % q) xh.property
          simpa [augmentedKey, Nat.add_mod, Nat.mod_eq_of_lt hv] using hm⟩ :
            {x : α // g x % q = v})) := by
  constructor
  · intro xh yh heq
    apply Subtype.ext
    have hx : xh.val.1 = yh.val.1 := congrArg Subtype.val heq
    apply Prod.ext hx
    apply Fin.ext
    have he : augmentedKey g q H xh.val = augmentedKey g q H yh.val :=
      xh.property.trans yh.property.symm
    have hm : xh.val.2.val * q = yh.val.2.val * q := by
      simpa [augmentedKey, hx] using he
    exact Nat.mul_right_cancel hq hm
  · intro x
    obtain ⟨h, hh, _⟩ := auxiliary_height_unique hq (hg x.val) hu huH x.property
    refine ⟨⟨(x.val, h), hh⟩, ?_⟩
    apply Subtype.ext
    rfl

end PESS.CyclicPadding
