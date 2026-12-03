import Historical.WindowSelectorNative

/-! Automatic range contracts for connecting two certified Fourier evaluators
to the selector and its rational output to the numerical angle program. -/
namespace PESS.PaperWindowSelectorInputs
open PaperWindowSelector PaperWindowCompare PaperWindowFactors
open NumericSafeTrace
variable {m n q : ℕ} [NeZero q]

private theorem bound_of_decode (w : ℕ) (z : ℤ) (hz : (SignedWord.encode w z).toInt=z) :
    z.natAbs ≤ 2^w := by
  have h := @BitVec.le_two_mul_toInt w (SignedWord.encode w z)
  have t := @BitVec.two_mul_toInt_lt w (SignedWord.encode w z)
  rw [hz] at h t
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
  have hp : (0:ℤ)≤2^w := by positivity
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem computed_numerators (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    FitsPair (PaperWindowFactorsNative.width (q:=q) p d) (digits p d a k) := by
  obtain ⟨x,y⟩ := PaperWindowFactorsNative.signed_numerators p d a k
  exact ⟨bound_of_decode _ _ x,bound_of_decode _ _ y⟩

/-- All summands are logarithmic in the public numerical constants or are
the polynomial word widths of the two half evaluators. -/
def budget (p : ℕ) (d : Fin m → ℕ) (e : Fin n → ℕ) (dc : ℤ) (den scale : ℕ) :=
  PaperWindowFactorsNative.width (q:=q) p d + PaperWindowFactorsNative.width (q:=q) p e +
  q.log2 + dc.natAbs.log2 + den.log2 + scale.log2 + bits p + 5

theorem contracts (p : ℕ) (d : Fin m → ℕ) (e : Fin n → ℕ) (dc : ℤ) (den scale : ℕ)
    (a : Fin m → ZMod q) (b : Fin n → ZMod q) (k : ZMod q) :
    let t := budget (q:=q) p d e dc den scale
    k.val≤2^t ∧ FitsPair t (digits p d a k) ∧ FitsPair t (digits p e b k) ∧
      dc.natAbs≤2^t ∧ den≤2^t ∧ scale≤2^t ∧ bits p ≤ t := by
  intro t
  have lift (x u : ℕ) (h : x≤2^u) (hh : u≤t) : x≤2^t := h.trans (Nat.pow_le_pow_right (by decide) hh)
  have left := computed_numerators p d a k
  have right := computed_numerators p e b k
  have h (x : ℕ) (hx : x.log2+1≤t) : x≤2^t := lift x _ (Nat.lt_log2_self.le) hx
  refine ⟨k.val_lt.le.trans (h q ?_),⟨lift _ _ left.1 ?_,lift _ _ left.2 ?_⟩,
    ⟨lift _ _ right.1 ?_,lift _ _ right.2 ?_⟩,h _ ?_,h _ ?_,h _ ?_,?_⟩ <;> unfold t budget <;> omega

theorem selected_bound (t bits k : ℕ) (dc : ℤ) (den scale : ℕ) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (side : Bool) (hl : FitsPair t l) (hr : FitsPair t r)
    (hc : dc.natAbs≤2^t) (hden : den≤2^t) (hscale : scale≤2^t) (hbits : bits≤t) :
    PairBound (2*t) (number bits k dc den scale hd hs l r side) := by
  have hp : 2^bits≤(2:ℕ)^t := Nat.pow_le_pow_right (by decide) hbits
  have ht : (2:ℕ)^t≤2^(2*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have dx := Nat.mul_le_mul hden hscale
  have db := Nat.mul_le_mul hp hscale
  rw [←pow_add,←two_mul] at dx db
  by_cases h : k=0 <;> cases c : pick k l r <;> cases side <;>
    simp_all [PairBound,number,unscaled,FitsPair] <;> omega

end PESS.PaperWindowSelectorInputs
