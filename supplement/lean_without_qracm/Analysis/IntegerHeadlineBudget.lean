import Historical.PivotLabels
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite parameters for the ordinary-RAM integer algorithm at time exponent
9/32. The radius is chosen from binomial counts and uses only integer arithmetic.
These bounds concern the sizes in the algorithm; they do not assert that a
complete solver runs within those bounds. -/
namespace PESS.IntegerHeadlineBudget

open Finset

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-- A certificate for a block of 1620 coordinates, checked by the kernel. -/
private theorem tile : 2^810 ≤ (1620 : ℕ).choose 180 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

private theorem product_le_choose (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun z : ℕ × ℕ => a.choose z.1 * b.choose z.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ Finset.antidiagonal (i+j) from Finset.mem_antidiagonal.mpr rfl)

private theorem choose_tiles (k : ℕ) :
    2^(810*k) ≤ (1620*k).choose (180*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, pow_add]
    exact (Nat.mul_le_mul ih tile).trans (product_le_choose _ _ _ _)

/-- Round half the block length down to a multiple of 810. This loses at
most a constant factor in the exponential table bounds. -/
def scale (h : ℕ) := 810*(h/1620)

private theorem threshold_exists (h : ℕ) :
    ∃ d, 2^(scale h) ≤ (h+1)^2 * h.choose d := by
  refine ⟨180*(h/1620), ?_⟩
  have room : 1620*(h/1620) ≤ h := by omega
  exact (choose_tiles _).trans ((Nat.choose_le_choose _ room).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

/-- First binomial count within the polynomial tolerance of the dyadic scale. -/
def radius (h : ℕ) := Nat.find (threshold_exists h)

theorem radius_bounds (h : ℕ) :
    9*radius h ≤ h ∧
    2^(scale h) ≤ (h+1)^2 * h.choose (radius h) ∧
    h.choose (radius h) ≤ 2^(scale h) ∧
    (radius h ≠ 0 → (h+1) * h.choose (radius h) ≤ 2^(scale h)) := by
  have room : 1620*(h/1620) ≤ h := by omega
  have atTile := (choose_tiles (h/1620)).trans
    ((Nat.choose_le_choose (180*(h/1620)) room).trans
     (Nat.le_mul_of_pos_left (h.choose (180*(h/1620))) (show 0<(h+1)^2 by positivity)))
  have hr : radius h ≤ 180*(h/1620) := Nat.find_min' (threshold_exists h) atTile
  have reached := Nat.find_spec (threshold_exists h)
  change 2^(scale h) ≤ (h+1)^2 * h.choose (radius h) at reached
  have cap : radius h ≠ 0 → (h+1)*h.choose (radius h) ≤ 2^(scale h) := by
    intro nz
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have before := Nat.find_min (threshold_exists h) (m := k)
      (show k < radius h by omega)
    change ¬ 2^(scale h) ≤ (h+1)^2*h.choose k at before
    have step := Nat.choose_succ_right_eq h k
    have inc : h.choose (k+1) ≤ h.choose k * (h+1) := by
      calc
        h.choose (k+1) ≤ h.choose (k+1)*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ = h.choose k*(h-k) := step
        _ ≤ h.choose k*(h+1) := Nat.mul_le_mul_left _ (by omega)
    rw [hk]
    calc
      (h+1)*h.choose (k+1) ≤ (h+1)*(h.choose k*(h+1)) := Nat.mul_le_mul_left _ inc
      _ = (h+1)^2*h.choose k := by ring
      _ ≤ 2^(scale h) := by omega
  refine ⟨by omega, reached, ?_, cap⟩
  by_cases hz : radius h = 0
  · rw [hz, Nat.choose_zero_right]
    exact Nat.one_le_pow _ _ (by decide)
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (cap hz)

/-- The two reciprocal setup factors for every actual block. -/
theorem pivot_table_bounds (h : ℕ) :
    let R := h.choose (radius h)
    R ≤ 2^(h/2) ∧ 2^h ≤ 2^810*(h+1)^2 * 2^((h+1)/2) * R := by
  dsimp only
  obtain ⟨_,reach,cap,_⟩ := radius_bounds h
  have lo : scale h ≤ h/2 := by unfold scale; omega
  have hi : h ≤ scale h + 810 + (h+1)/2 := by unfold scale; omega
  refine ⟨cap.trans (Nat.pow_le_pow_right (by decide) lo), ?_⟩
  calc
    2^h ≤ 2^(scale h+810+(h+1)/2) := Nat.pow_le_pow_right (by decide) hi
    _ = 2^(scale h)*(2^810*2^((h+1)/2)) := by rw [pow_add, pow_add]; ac_rfl
    _ ≤ ((h+1)^2 * h.choose (radius h))*(2^810*2^((h+1)/2)) :=
      Nat.mul_le_mul_right _ reach
    _ = _ := by ac_rfl

open PESSProof.Dictionary

private theorem signedVolume_sum (m d : ℕ) :
    signedVolume m d = ∑ i ∈ range (d+1), 2^i * m.choose i := by
  induction d with
  | zero => simp [signedVolume]
  | succ d ih =>
    rw [sum_range_succ, signedVolume, ih, PaperPivotLabels.binom_eq_choose, Nat.mul_comm (m.choose _)]

private theorem signedVolume_mono (a b d : ℕ) (hab : a ≤ b) :
    signedVolume a d ≤ signedVolume b d := by
  rw [signedVolume_sum, signedVolume_sum]
  exact sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hab))

/-- Apply the weighted binomial identity at (2,7).  The exact numerical
inequality for one block of nine positions replaces a Stirling estimate. -/
theorem signedVolume_bound (m d : ℕ) (hd : 9*d ≤ 2*m) : signedVolume m d ≤ 2^m := by
  have weighted : signedVolume m d * 7^(m-d) ≤ 9^m := by
    rw [signedVolume_sum, Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ range (d+1), 2^i * 7^(m-i) * m.choose i := by
        apply sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        calc
          2^i * m.choose i * 7^(m-d) ≤ 2^i * m.choose i * 7^(m-i) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ = _ := by ac_rfl
      _ ≤ ∑ i ∈ range (m+1), 2^i * 7^(m-i) * m.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = 9^m := (add_pow (2:ℕ) 7 m).symm
  have whole : 9^m ≤ 2^m * 7^(m-d) := by
    apply (Nat.pow_le_pow_iff_left (n:=9) (by decide)).mp
    calc
      (9^m)^9 = (9^9)^m := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
      _ ≤ (2^9*7^7)^m := Nat.pow_le_pow_left (by decide) _
      _ = (2^m)^9 * 7^(7*m) := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 9]
      _ ≤ (2^m)^9 * 7^((m-d)*9) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [mul_pow,pow_mul]
  exact Nat.le_of_mul_le_mul_right (weighted.trans whole) (by positivity)

/-- For each actual dictionary cut, the two deterministic joins have at most
four times the square-root domain size in insert/lookup operations. -/
theorem cut_budget (ws : List ℕ) (cutIndex : ℕ) :
    cutTreeBudget ws (radius ws.length) cutIndex ≤ 4 * 2^((ws.length+1)/2) := by
  have hr := (radius_bounds ws.length).1
  have upper := signedVolume_bound ((ws.length+1)/2) (radius ws.length) (by omega)
  have lower := (signedVolume_mono (ws.length/2) ((ws.length+1)/2) (radius ws.length)
    (by omega)).trans upper
  have base := cutTreeBudget_le ws (radius ws.length) cutIndex
  omega

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 10000 in
private theorem sharp_tile : 2 ^ 4860 ≤ (9720 : ℕ).choose 1072 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

private theorem choose_sharp_tiles (k : ℕ) :
    2 ^ (4860 * k) ≤ (9720 * k).choose (1072 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, pow_add]
    exact (Nat.mul_le_mul ih sharp_tile).trans (product_le_choose _ _ _ _)

/-- Group six of the original 1620-coordinate tiles to improve the bound on
the existing radius to `134/1215` of the block length, up to a constant. -/
theorem radius_bound (h : ℕ) : 1215 * radius h ≤ 134 * h + 8100 := by
  let k := h / 9720
  let j := h / 1620 % 6
  let rest := 1620 * j
  have quotient : h / 1620 / 6 = k := by
    rw [Nat.div_div_eq_div_mul]
  have decomp : h / 1620 = 6 * k + j := by
    have := Nat.mod_add_div (h / 1620) 6
    omega
  have room : 9720 * k + rest ≤ h := by dsimp [rest]; omega
  have hj : j ≤ 5 := by dsimp [j]; omega
  have split : scale h = 4860 * k + scale rest := by
    unfold scale
    dsimp [rest]
    omega
  have remainder := (radius_bounds rest).2.1
  have fits : radius h ≤ 1072 * k + radius rest := by
    unfold radius at ⊢
    apply Nat.find_min'
    change 2 ^ (scale h) ≤ (h + 1) ^ 2 * h.choose (1072 * k + radius rest)
    rw [split, pow_add]
    calc
      _ ≤ (9720 * k).choose (1072 * k) * ((rest + 1) ^ 2 * rest.choose (radius rest)) :=
        Nat.mul_le_mul (choose_sharp_tiles k) remainder
      _ = (rest + 1) ^ 2 * ((9720 * k).choose (1072 * k) * rest.choose (radius rest)) := by
        ac_rfl
      _ ≤ (h + 1) ^ 2 * h.choose (1072 * k + radius rest) := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_left (by omega) _
        · exact (product_le_choose _ _ _ _).trans (Nat.choose_le_choose _ room)
  have restBound := (radius_bounds rest).1
  change 9 * radius rest ≤ 1620 * j at restBound
  change 9720 * k + 1620 * j ≤ h at room
  omega

/-- The same dyadic schedule, with an asymptotically tighter budget. -/
def budgetBits (n : ℕ) := min (9*n/32) (281*n/1000+8)

theorem budgetBits_le_old (n : ℕ) : budgetBits n ≤ 9*n/32 :=
  min_le_left ..

theorem budgetBits_le_sharp (n : ℕ) : budgetBits n ≤ 281*n/1000+8 :=
  min_le_right ..

theorem budgetBits_ge_quarter (n : ℕ) : n/4 ≤ budgetBits n := by
  unfold budgetBits
  exact le_min (by omega) (by omega)

/-- A computed cap for the radii of every prefix of a block. -/
def radiusCap (h : ℕ) := min (h/9) ((134*h+8100)/1215)

theorem radius_le_cap (a h : ℕ) (h_le : a ≤ h) : radius a ≤ radiusCap h := by
  have old := (radius_bounds a).1
  have sharp := radius_bound a
  unfold radiusCap
  exact le_min (by omega) (by omega)

theorem radius_cap_exponent (n h : ℕ) (hh : h ≤ 2*budgetBits n) :
    radiusCap h + ((n+1)/2 - budgetBits n) ≤ budgetBits n + 2 := by
  unfold budgetBits at hh ⊢
  by_cases old : 9*n/32 ≤ 281*n/1000+8
  · rw [min_eq_left old] at hh ⊢
    have cap : radiusCap h ≤ h/9 := min_le_left ..
    omega
  · rw [min_eq_right (by omega : 281*n/1000+8 ≤ 9*n/32)] at hh ⊢
    have cap : radiusCap h ≤ (134*h+8100)/1215 := min_le_right ..
    omega

/-- Work for corrections is proportional to 2^d times the domain-to-bin
ratio D. In the headline regime D is rounded up to 2^((n+1)/2-k). -/
theorem correction_budget (n h : ℕ) (hh : h ≤ 2*budgetBits n) :
    budgetBits n ≤ (9*n+31)/32 ∧
    (n+1)/2 - budgetBits n ≤ budgetBits n + 2 ∧
    2^(radius h) * 2^((n+1)/2 - budgetBits n) ≤ 4 * 2^(budgetBits n) := by
  have old := budgetBits_le_old n
  have quarter := budgetBits_ge_quarter n
  have exponent := radius_cap_exponent n h hh
  have cap := radius_le_cap h h le_rfl
  refine ⟨by omega, by omega, ?_⟩
  rw [←pow_add, show 4=2^2 by decide, ←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Integer inequalities supplying the parameter part of the 9/32 bound in a
single statement. They cover every block that can be tried, not just the
unknown block witnessing a good multiplicity tier. The last expression is
the batched sampling budget with dyadic rounding of max(1,D/S). -/
theorem integer_headline_parameters (n : ℕ) (ws : List ℕ) (cutIndex : ℕ)
    (within : ws.length ≤ 2*budgetBits n) :
    let k := budgetBits n
    let S := 2^k
    let h := ws.length
    let d := radius h
    let R := h.choose d
    let b := (n+1)/2 - k
    S^32 ≤ 2^(9*n) ∧ R ≤ S ∧
      2^h ≤ 2^810 * (h+1)^2 * S * R ∧
      cutTreeBudget ws d cutIndex ≤ 4*S ∧
      2^d * 2^b * 2^(b-k) ≤ 16*S := by
  dsimp only
  have rounded : 32 * budgetBits n ≤ 9*n := by have := budgetBits_le_old n; omega
  have smaller : (ws.length+1)/2 ≤ budgetBits n := by omega
  have Sbound := Nat.pow_le_pow_right (n:=2) (by decide) smaller
  obtain ⟨rUp, rLow⟩ := pivot_table_bounds ws.length
  obtain ⟨_, bUp, correction⟩ := correction_budget n ws.length within
  refine ⟨?_, rUp.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_, ?_⟩
  · rw [←pow_mul, Nat.mul_comm (budgetBits n)]
    exact Nat.pow_le_pow_right (by decide) rounded
  · exact rLow.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Sbound))
  · exact (cut_budget ws cutIndex).trans (Nat.mul_le_mul_left _ Sbound)
  · have batch : 2^(((n+1)/2 - budgetBits n) - budgetBits n) ≤ 4 :=
      Nat.pow_le_pow_right (n:=2) (j:=2) (by decide) (by omega)
    exact (Nat.mul_le_mul correction batch).trans_eq (by ring)

end PESS.IntegerHeadlineBudget
