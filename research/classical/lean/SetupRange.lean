import Setup
import LegalWidth
import FilterCost

/-! A common quadratic magnitude width for the integer operations.

The large coefficient is fixed independently of the input length.
It bounds the setup comparisons and box arithmetic, the list cap,
the entropy products, and the residues and exact tree weights.
For signed values the width below describes the magnitude.
-/
namespace PESS.ClassicalBridge.Parameters.Setup
open ClassicalMass ClassicalTree ClassicalTree.Execution ClassicalTree.Execution.Index
open Matrices Matrices.Search
noncomputable section
set_option maxHeartbeats 600000
set_option exponentiation.threshold 200000
variable {m : ℕ}

def coefficient (C K : ℕ) := 100000*(C+1)+300000+K
def capacity (C K m : ℕ) := coefficient C K * (m+1)^2 + 1
abbrev wordCoefficient := coefficient p₃ keyConstant
abbrev wordBits (m : ℕ) := capacity p₃ keyConstant m

private theorem envelopes (C K m : ℕ) :
    let b := capacity C K m
    bits C m < b ∧ 300000*(m+1)^2 < b ∧ (m+1)*K < b ∧
    1+4*(C*m)+4*(m+6) < b ∧ m+10 < b ∧ 301*(m+1) < b := by
  dsimp only [bits,capacity,coefficient]
  ring_nf
  omega

private theorem fit (m : ℕ) :
    bits p₃ m < wordBits m ∧ 300000*(m+1)^2 < wordBits m ∧
    (m+1)*keyConstant < wordBits m ∧ 1+4*(p₃*m)+4*(m+6) < wordBits m ∧
    m+10 < wordBits m ∧ 301*(m+1) < wordBits m := by
  exact envelopes p₃ keyConstant m

private theorem lift {x d : ℕ} (h : x ≤ 2^d) (hd : d < wordBits m) :
    x < 2^(wordBits m) := h.trans_lt (Nat.pow_lt_pow_right (by decide) hd)

def Comparisons (p r m : ℕ) : Prop :=
  ∀ j < (compute p r m).tests,
    (Index.Filter.power 2 (r*m)).peak < 2^(wordBits m) ∧
    (Index.Filter.power (p^j) 100000).peak < 2^(wordBits m)

theorem comparison_fit {p r : ℕ} (hp : p.Prime) (hc : p ≤ p₃) (hr : r ≤ 19980) (m : ℕ) :
    Comparisons p r m := by
  intro j hj
  obtain ⟨hl,hu⟩ := compared_bits hc hp hr j hj
  exact ⟨lift hl (fit m).1,lift hu (fit m).1⟩

/-- The denominator used to round the prefix box width. -/
def divisor (P : Params) (m : ℕ) := 2*(P.a*P.b*P.c*P.d)*(m+6)^4

private theorem divisor_le {P : Params} {B : ℕ}
    (h : P.a ≤ 2^B ∧ P.b ≤ 2^B ∧ P.c ≤ 2^B ∧ P.d ≤ 2^B) (m : ℕ) :
    divisor P m ≤ 2^(1+4*B+4*(m+6)) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hp := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  have hq := Nat.pow_le_pow_left (show m+6 ≤ 2^(m+6) from Nat.lt_two_pow_self.le) 4
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hq).trans
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul,
    show (2:ℕ) * 2^(B+B+B+B) = 2^(1+(B+B+B+B)) by rw [pow_add 2 1,pow_one], ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cap_fit (m : ℕ) : cap m < 2^(wordBits m) := by
  have h := Nat.pow_le_pow_left (show m+1 ≤ 2^(m+1) from Nat.lt_two_pow_self.le) 300
  apply lift _ (fit m).2.2.2.2.2
  apply (Nat.mul_le_mul_right (2^((19980*m+99999)/100000)) h).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

structure WidthCertificate (a : Legal (m+6) (budget m)) : Prop where
  level0 : Comparisons p₀ 18624 m
  level1 : Comparisons p₁ 19980 m
  level2 : Comparisons p₂ 19828 m
  level3 : Comparisons p₃ 19315 m
  radices : ∀ i : Fin 6, radix (settings m) i < 2^(wordBits m)
  denominator : divisor (settings m) m < 2^(wordBits m)
  prefixWidth : (settings m).U < 2^(wordBits m)
  prefixBudget : budget m < 2^(wordBits m)
  listCap : cap m < 2^(wordBits m)
  filters : ∀ k (x : Block (left m) (right m) k),
    (Index.Filter.perform k x).peak < 2^(wordBits m)
  weight : ∀ k ≤ 4, ∀ x : Block (left m) (right m) k,
    (wt (instanceOf a.val) k x).natAbs < 2^(wordBits m)
  keys : KeyBounds (instanceOf a.val) (wordBits m)

theorem width_certificate (a : Legal (m+6) (budget m)) : WidthCertificate a := by
  obtain ⟨_,h01,h12,h23,h₀,h₁,h₂,h₃⟩ := primes
  obtain ⟨hbase,hfilter,hkey,hdiv,hw,_⟩ := fit m
  have hw' : m+6 < wordBits m := by omega
  have hb : budget m ≤ 2^(m+6) := Nat.sub_le _ _
  refine ⟨comparison_fit h₀ ((h01.trans h12).trans h23).le (by decide) m,
    comparison_fit h₁ (h12.trans h23).le (by decide) m,
    comparison_fit h₂ h23.le (by decide) m,
    comparison_fit h₃ le_rfl (by decide) m,
    fun i => lift (radix_bits m i) hbase, lift (divisor_le (moduli_bits m) m) hdiv,
    lift (width_bits m) hw', lift hb hw', cap_fit m, ?_, ?_, ?_⟩
  · intro k x
    apply lift (checkPass_peak k x)
    rw [lengths]
    exact hfilter
  · intro k hk x
    have hu := (weights a k x).trans (Nat.mul_le_mul_left _ hb)
    rw [← pow_add] at hu
    exact lift hu (by omega)
  · have he := Nat.pow_le_pow_right (by decide : 0 < 2)
      ((keyBits_le m).trans hkey.le)
    exact ⟨fun k x => ((Search.keys a).residue k x).trans_le he,
      fun x => ((Search.keys a).root x).trans_le he⟩

#print axioms comparison_fit
#print axioms cap_fit
#print axioms width_certificate
end
end PESS.ClassicalBridge.Parameters.Setup
