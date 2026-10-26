module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

/-!
# Compact splitting through one large digit

The right quotient domain is `Fin (d/h+1)`, which intentionally permits
one empty final quotient when `h` divides `d`. A boundary check removes
invalid pairs, and the Cartesian search-domain overhead is at most two.
This choice avoids a ceiling special case without changing any exponent.
-/

namespace PESS.PartialDigitSplit

abbrev SplitDomain (d h : ℕ) :=
  {u : Fin h × Fin (d / h + 1) // u.1.val + h * u.2.val < d}

def encode (d h : ℕ) (hh : 0 < h) (x : Fin d) : SplitDomain d h :=
  ⟨(⟨x.val % h, Nat.mod_lt _ hh⟩,
      ⟨x.val / h, by have := Nat.div_le_div_right (c := h) (le_of_lt x.isLt); omega⟩), by
    simpa only [Nat.mod_add_div] using x.isLt⟩

def decode (d h : ℕ) (u : SplitDomain d h) : Fin d :=
  ⟨u.val.1.val + h * u.val.2.val, u.property⟩

theorem decode_encode (d h : ℕ) (hh : 0 < h) (x : Fin d) :
    decode d h (encode d h hh x) = x := by
  apply Fin.ext
  exact Nat.mod_add_div _ _

theorem encode_decode (d h : ℕ) (hh : 0 < h) (u : SplitDomain d h) :
    encode d h hh (decode d h u) = u := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    simp [encode, decode, Nat.add_mod, Nat.mod_eq_of_lt u.val.1.isLt]
  · apply Fin.ext
    simp [encode, decode, Nat.add_mul_div_left _ _ hh,
      Nat.div_eq_of_lt u.val.1.isLt]

def splitEquiv (d h : ℕ) (hh : 0 < h) : Fin d ≃ SplitDomain d h where
  toFun := encode d h hh
  invFun := decode d h
  left_inv := decode_encode d h hh
  right_inv := encode_decode d h hh

theorem split_card (d h : ℕ) (hh : 0 < h) : Fintype.card (SplitDomain d h) = d := by
  rw [← Fintype.card_congr (splitEquiv d h hh), Fintype.card_fin]

/-- The padded Cartesian domain has at most twice the true population. -/
theorem padded_product_bound {d h : ℕ} (hhd : h ≤ d) :
    h * (d / h + 1) ≤ 2 * d := by
  have hd := Nat.div_mul_le_self d h
  nlinarith

/-- Adding the other coordinate blocks preserves the same factor-two bound. -/
theorem full_split_product_bound (P T d h : ℕ) (hhd : h ≤ d) :
    (P * h) * ((d / h + 1) * T) ≤ 2 * (P * d * T) := by
  have h := Nat.mul_le_mul_left P (Nat.mul_le_mul_right T (padded_product_bound hhd))
  nlinarith

def fullEncode (P T d h : ℕ) (hh : 0 < h) (x : Fin P × Fin d × Fin T) :
    (Fin P × Fin h) × (Fin (d / h + 1) × Fin T) :=
  let y := encode d h hh x.2.1
  ((x.1, y.val.1), (y.val.2, x.2.2))

theorem fullEncode_injective (P T d h : ℕ) (hh : 0 < h) :
    Function.Injective (fullEncode P T d h hh) := by
  intro x y hxy
  have hp := congrArg (fun z => z.1.1) hxy
  have ht := congrArg (fun z => z.2.2) hxy
  have hlow := congrArg (fun z => z.1.2) hxy
  have hhigh := congrArg (fun z => z.2.1) hxy
  change x.1 = y.1 at hp
  change x.2.2 = y.2.2 at ht
  apply Prod.ext
  · exact hp
  apply Prod.ext
  swap
  · exact ht
  apply (splitEquiv d h hh).injective
  apply Subtype.ext
  exact Prod.ext hlow hhigh

/-- Exact reconstruction; every original input has one and only one decomposition. -/
theorem fullEncode_reconstruct (P T d h : ℕ) (hh : 0 < h)
    (x : Fin P × Fin d × Fin T) :
    let u := fullEncode P T d h hh x
    u.1.2.val + h * u.2.1.val = x.2.1.val := by
  exact Nat.mod_add_div _ _

theorem left_zero_valid {d h : ℕ} (hhd : h ≤ d) (y : Fin h) :
    y.val + h * 0 < d := by
  simpa using lt_of_lt_of_le y.isLt hhd

end PESS.PartialDigitSplit
