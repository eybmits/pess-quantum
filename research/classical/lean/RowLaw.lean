import Typical
import ColumnRates

/-!
The actual single-row marginal under the mixture. The recurrence for
the integer coefficients is checked on the required finite domain.
-/

namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 1500000

abbrev totalAt {n : ℕ} (x : Fin n → Trit) := ∑ i, (x i).val

def tritWeight (i : ℤ) : ℝ := if i = 0 then 927 / 1000 else 73 / 2000

def baseAt {n : ℕ} (x : Fin n → Trit) := ∏ i, tritWeight (x i).val

def independent (n : ℕ) (d : ℤ) : ℝ :=
  fibre (@totalAt n) baseAt d

/-- Split off one coordinate, optionally reweighting its value. -/
private theorem decompose (n : ℕ) (d : ℤ) (f : ℤ → ℝ) :
    fibre (@totalAt (n+1)) (fun x => baseAt x * f (x 0).val) d =
      73 / 2000 * f (-1) * independent n (d + 1) +
      927 / 1000 * f 0 * independent n d +
      73 / 2000 * f 1 * independent n (d - 1) := by
  let g (i : ℤ) := tritWeight i * f i * independent n (d-i)
  calc
    _ = ∑ a : Trit, g a.val := by
      unfold fibre
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Trit)).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl ?_
      intro a _
      unfold g independent fibre
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [totalAt, baseAt, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> first | omega | ring
    _ = ∑ i ∈ ({-1, 0, 1} : Finset ℤ), g i := sum_attach _ _
    _ = _ := by
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      norm_num [g, tritWeight]
      ring

def D (n : ℕ) (d : ℤ) := coeff 73 1854 n d.natAbs

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem recurrence : ∀ n : Fin 16, ∀ b : Fin 65,
    let d := (b.val : ℤ) - 32
    D (n.val+1) d = 73 * D n.val (d+1) + 1854 * D n.val d + 73 * D n.val (d-1) := by
  decide +kernel

theorem convolution (n : ℕ) (d : ℤ) (hn : n ≤ 16) (hd : d.natAbs + n ≤ 32) :
    independent n d = (D n d : ℝ) / 2000 ^ n := by
  induction n generalizing d with
  | zero =>
    have h : D 0 d = if 0 = d then 1 else 0 := by
      suffices h : ∀ b : Fin 65, D 0 ((b.val : ℤ) - 32) =
          (if 0 = (b.val : ℤ)-32 then 1 else 0) by
        let b : Fin 65 := ⟨(d+32).toNat, by omega⟩
        have hb : (b.val : ℤ) - 32 = d := by unfold b; simp; omega
        simpa only [hb] using h b
      decide +kernel
    simp [independent, fibre, totalAt, baseAt, h]
  | succ n ih =>
    let b : Fin 65 := ⟨(d+32).toNat, by omega⟩
    have hb : (b.val : ℤ) - 32 = d := by unfold b; simp; omega
    have hrec : D (n+1) d = 73 * D n (d+1) + 1854 * D n d + 73 * D n (d-1) := by
      simpa only [hb] using recurrence ⟨n, by omega⟩ b
    have hstep := decompose n d (fun _ => 1)
    simp only [mul_one] at hstep
    change independent (n+1) d = _ at hstep
    rw [hstep, ih (d+1) (by omega) (by omega), ih d (by omega) (by omega),
      ih (d-1) (by omega) (by omega), hrec, pow_succ]
    push_cast
    ring

private theorem occupied_fibre (d : ℤ) :
    fibre total (fun c => law c * occupied 0 c) d =
      (73 / 2000 * independent 15 (d+1) + 73 / 2000 * independent 15 (d-1)) *
        (ternary d / independent 16 d) := by
  let act (v : ℤ) : ℝ := if v ≠ 0 then 1 else 0
  have ha (c : Column) : occupied 0 c = act (c 0).val := by
    change (if digit (c 0) ≠ 1 then (1:ℝ) else 0) = _
    simp only [digit_ne_one, act]
  calc
    _ = fibre total (fun c => base c * act (c 0).val) d * (ternary d / independent 16 d) := by
      unfold fibre
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro c _
      by_cases h : total c = d
      · rw [ite_eq_left h, ite_eq_left h]
        dsimp only
        rw [ha, law, mixture, h]
        change base c * (ternary d / independent 16 d) * act (c 0).val = _
        ring
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    _ = _ := by
      apply congrArg (· * (ternary d / independent 16 d))
      have h := decompose 15 d act
      have ha' : act 1 = 1 := by simp [act]
      have hb' : act (-1) = 1 := by simp [act]
      have hc' : act 0 = 0 := by simp [act]
      rw [ha', hb', hc', mul_one, mul_zero, zero_mul, add_zero] at h
      exact h

private theorem first_row :
    average (occupied 0) law = (numerator : ℝ) / denominator := by
  let w (c : Column) := law c * occupied 0 c
  have hs : average (occupied 0) law =
      fibre total w 0 + fibre total w 1 + fibre total w (-1) := by
    unfold average fibre
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    by_cases h : total c = 0
    · simp [w,h]
    by_cases h' : total c = 1
    · simp [w,h']
    by_cases h'' : total c = -1
    · simp [w,h'']
    simp [w,law,mixture,ternary,h,h',h'']
  unfold w at hs
  rw [hs, occupied_fibre, occupied_fibre, occupied_fibre]
  simp (disch := decide) only [convolution]
  norm_num [D, ternary, numerator, denominator]
  have hx : (0 : ℝ) < coeff 73 1854 16 0 := Nat.cast_pos.mpr (by decide +kernel)
  have hy : (0 : ℝ) < coeff 73 1854 16 1 := Nat.cast_pos.mpr (by decide +kernel)
  field_simp
  ring

/-- The mixture is invariant under every permutation of the rows. -/
theorem law_permute (p : Equiv.Perm (Fin 16)) (x : Column) : law (x ∘ p) = law x := by
  have ht : total (x ∘ p) = total x := Equiv.sum_comp p (fun i => (x i).val)
  have hb : base (x ∘ p) = base x := Equiv.prod_comp p (fun i => tritWeight (x i).val)
  unfold law mixture
  rw [ht, hb]

/-- The convolution formula checked numerically in ColumnRates is the actual
marginal, regardless of which row is inspected. -/
theorem row_mean (j : Fin 16) : average (occupied j) law = (numerator : ℝ) / denominator := by
  rw [← first_row]
  let p := Equiv.swap j (0 : Fin 16)
  let e : Column ≃ Column := Equiv.arrowCongr p.symm (Equiv.refl Trit)
  unfold average
  rw [← e.sum_comp (fun c => law c * occupied j c)]
  apply sum_congr rfl
  intro x _
  change law (x ∘ p) * occupied j (x ∘ p) = _
  rw [law_permute]
  have hj : row (x ∘ p) j = row x 0 := by
    have hr : (⟨j.val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    unfold row
    rw [hr, Function.comp_apply, show p j = 0 from Equiv.swap_apply_left _ _]
    rfl
  unfold occupied
  rw [hj]
  rfl

theorem row_strict (j : Fin 16) : average (occupied j) law < z := by
  rw [row_mean, z, div_lt_div_iff₀ (Nat.cast_pos.mpr row_cap.1) (by norm_num)]
  rw [mul_comm (numerator : ℝ)]
  exact_mod_cast row_cap.2.2.2

/-- Exact rational weight of any supported total under the unconditioned law. -/
theorem base_total_weight (d : ℤ) (hd : d.natAbs ≤ 1) :
    fibre total base d = (coeff 73 1854 16 d.natAbs : ℝ) / 2000 ^ 16 :=
  convolution 16 d (by decide) (by omega)

set_option pp.fullNames true
#print axioms base_total_weight
#print axioms row_mean
#print axioms row_strict

end
end PESS.ClassicalBridge.Matrices.Typical
