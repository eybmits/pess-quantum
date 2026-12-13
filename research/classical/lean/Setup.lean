import PowerSearch

/-! Four power searches, the box width and the six mixed-radix bases.

The primes are fixed constants. The input-dependent work includes
forming the targets by repeated multiplication. The width and six
bases add a linear allowance for the power of two and a constant
allowance for fixed powers, products, division and comparisons.
-/
namespace PESS.ClassicalBridge.Parameters.Setup
open ClassicalTree.Execution.Index.Filter
set_option maxHeartbeats 550000
set_option exponentiation.threshold 200000
variable {p r m : ℕ}

structure Powers where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  tests : ℕ
  ticks : ℕ

def runWith (p q r s m : ℕ) : Powers :=
  let a := compute p 18624 m
  let b := compute q 19980 m
  let c := compute r 19828 m
  let d := compute s 19315 m
  ⟨a.data,b.data,c.data,d.data,a.tests+b.tests+c.tests+d.tests,
    a.ticks+b.ticks+c.ticks+d.ticks+(m+6)+64⟩

def run (m : ℕ) := runWith p₀ p₁ p₂ p₃ m

theorem run_data (m : ℕ) :
    (run m).a = (settings m).a ∧ (run m).b = (settings m).b ∧
    (run m).c = (settings m).c ∧ (run m).d = (settings m).d :=
  ⟨(compute_spec (p := p₀) (primeAfter_spec _).2 (r := 18624) (by decide) m).1,
   (compute_spec (p := p₁) (primeAfter_spec _).2 (r := 19980) (by decide) m).1,
   (compute_spec (p := p₂) (primeAfter_spec _).2 (r := 19828) (by decide) m).1,
   (compute_spec (p := p₃) (primeAfter_spec _).2 (r := 19315) (by decide) m).1⟩

theorem run_tests (m : ℕ) : (run m).tests ≤ 4*(m+1) := by
  obtain ⟨_,_,_,_,h₀,h₁,h₂,h₃⟩ := primes
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (compute_tests h₀ (r := 18624) (by decide) m)
    (compute_tests h₁ (r := 19980) (by decide) m))
    (compute_tests h₂ (r := 19828) (by decide) m))
    (compute_tests h₃ (r := 19315) (by decide) m)).trans
  omega

theorem run_ticks (m : ℕ) : (run m).ticks ≤ 500000*(m+1) := by
  have h₀ := compute_ticks p₀ (r := 18624) (by decide) m
  have h₁ := compute_ticks p₁ (r := 19980) (by decide) m
  have h₂ := compute_ticks p₂ (r := 19828) (by decide) m
  have h₃ := compute_ticks p₃ (r := 19315) (by decide) m
  simp only [run,runWith]
  omega

/-- Build the same parameters from the bounded exponent loops. -/
def params (m : ℕ) : Params where
  U := max 1 (width m (run m).a (run m).b (run m).c (run m).d)
  a := (run m).a
  b := (run m).b
  c := (run m).c
  d := (run m).d
  hU := ⟨by omega⟩
  ha := ⟨by rw [(run_data m).1]; exact NeZero.ne _⟩
  hb := ⟨by rw [(run_data m).2.1]; exact NeZero.ne _⟩
  hc := ⟨by rw [(run_data m).2.2.1]; exact NeZero.ne _⟩
  hd := ⟨by rw [(run_data m).2.2.2]; exact NeZero.ne _⟩

private theorem fields {P Q : Params} (h : P.U = Q.U) (h₁ : P.a = Q.a)
    (h₂ : P.b = Q.b) (h₃ : P.c = Q.c) (h₄ : P.d = Q.d) : P = Q := by
  cases P
  cases Q
  simp only at h h₁ h₂ h₃ h₄
  subst_vars
  rfl

theorem run_settings (m : ℕ) : params m = settings m := by
  obtain ⟨ha,hb,hc,hd⟩ := run_data m
  apply fields _ ha hb hc hd
  change max 1 (width m (run m).a (run m).b (run m).c (run m).d) = _
  rw [ha,hb,hc,hd]
  rfl

theorem moduli_bits (m : ℕ) :
    (settings m).a ≤ 2^(p₃*m) ∧ (settings m).b ≤ 2^(p₃*m) ∧
    (settings m).c ≤ 2^(p₃*m) ∧ (settings m).d ≤ 2^(p₃*m) := by
  obtain ⟨_,h01,h12,h23,h₀,h₁,h₂,h₃⟩ := primes
  obtain ⟨ha,hb,hc,hd⟩ := run_data m
  rw [← ha, ← hb, ← hc, ← hd]
  exact ⟨compute_bits ((h01.trans h12).trans h23).le h₀ (r := 18624) (by decide) m,
    compute_bits (h12.trans h23).le h₁ (r := 19980) (by decide) m,
    compute_bits h23.le h₂ (r := 19828) (by decide) m,
    compute_bits le_rfl h₃ (r := 19315) (by decide) m⟩

private theorem radix_le {P : Params} {B : ℕ} (h : P.a ≤ B ∧ P.b ≤ B ∧ P.c ≤ B ∧ P.d ≤ B)
    (i : Fin 6) : radix P i ≤ B^5 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  fin_cases i
  · exact Nat.pow_le_pow_left ha _
  · exact Nat.pow_le_pow_left ha _
  · exact Nat.pow_le_pow_left ha _
  · exact Nat.pow_le_pow_left hb _
  · rw [show (5:ℕ) = 3+2 by decide, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hc 3) (Nat.pow_le_pow_left hb 2)
  · exact hd.trans (by simpa only [pow_one] using
      Nat.pow_le_pow_right ((NeZero.pos _).trans_le hd) (show (1:ℕ) ≤ 5 by decide))

theorem radix_bound (m : ℕ) (i : Fin 6) :
    radix (settings m) i ≤ (2^(p₃*m))^5 := radix_le (moduli_bits m) i

theorem radix_bits (m : ℕ) (i : Fin 6) :
    radix (settings m) i ≤ 2^(bits p₃ m) := by
  apply (radix_bound m i).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  rw [Nat.mul_comm (p₃*m), Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul (by omega) (by omega))

theorem width_bits (m : ℕ) : (settings m).U ≤ 2^(m+6) := by
  let P := settings m
  have he : P.U = max 1 (width m P.a P.b P.c P.d) := rfl
  change P.U ≤ _
  rw [he]
  refine max_le (by exact Nat.one_le_pow _ _ (by decide)) ?_
  apply (Nat.le_mul_of_pos_right _ (show 0 < (m+6)^4 by positivity)).trans
  exact (prefix_fit _ _ _ _ _).trans (Nat.sub_le _ _)

#print axioms run_data
#print axioms run_tests
#print axioms run_ticks
#print axioms run_settings
#print axioms moduli_bits
#print axioms radix_bits
#print axioms width_bits

end PESS.ClassicalBridge.Parameters.Setup
