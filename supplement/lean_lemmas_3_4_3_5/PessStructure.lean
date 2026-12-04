/-
  Machine-checked parts of the section "The structure of pigeonhole instances".
  Core Lean 4 only (no external library).  Checked with Lean 4.24.0:   lean PessStructure.lean

  What is proved here (no `sorry`, no axioms beyond Lean's standard ones):

    Lemma "Rank strip"
      * strip, rank_close       -- sigma(x) - r(x) lies in [-A_-, A_+]; equal sums force ranks
                                   within A of each other
    Lemma "Carry weights and lift"
      * total_eq, carry_weight  -- the telescoping identity  c_j - Q = eta_j - sum_{i<h<j} eta_h
      * carry_bound             -- |c_j - Q| <= A
      * lift_sum                -- sigma(phi_j(x,z)) = m_j + sigma_i(x) + z c_j
      * lift_inj                -- phi_j is injective
      * core_collision_lifts    -- every collision of (a_1..a_i, c_j) lifts to the original list
    Lemma "Kernel"
      * kernel_nowrap_lifts     -- Cases 0 and 1: a collision of a prefix modulo a number larger
                                   than the sum of the prefix lifts (pad with zeros)
      * kernel_carry_below      -- Case 2: the choice of j gives c_j < Q
      * kernel_carry            -- Case 2: Q - A <= c_j and W_i <= Q - 1 + A give 0 < c_j, W_i < 2 c_j
      * wrap_once               -- Case 2: two numbers in [0, 2c) that agree modulo c differ by 0 or c
      * kernel_carry_lifts      -- Case 2: a collision of the prefix modulo c_j lifts

  What is NOT formalised: the stability theorem and its two lemmas (they need trigonometric
  functions and counting of finite sets), the existence of the index j in Case 2 of the kernel
  lemma (only the arithmetic that follows from its definition is checked), the cores lemma, and
  every statement about quantum procedures.
-/

namespace PESS

/-- `sigma a x = Σ a_i x_i`: the sum of the chosen items. -/
def sigma : List Int → List Bool → Int
  | a :: as, b :: bs => (if b then a else 0) + sigma as bs
  | _, _ => 0

/-- Sum of all items. -/
def total : List Int → Int
  | [] => 0
  | a :: as => a + total as

/-- Binary rank, with place value `p` for the first position: `Σ p 2^k x_k`. -/
def rank (p : Int) : List Bool → Int
  | [] => 0
  | b :: bs => (if b then p else 0) + rank (2 * p) bs

/-- Total upward deviation `Σ (a_k - p 2^k)_+`. -/
def devPos (p : Int) : List Int → Int
  | [] => 0
  | a :: as => (if p ≤ a then a - p else 0) + devPos (2 * p) as

/-- Total downward deviation `Σ (p 2^k - a_k)_+`. -/
def devNeg (p : Int) : List Int → Int
  | [] => 0
  | a :: as => (if p ≤ a then 0 else p - a) + devNeg (2 * p) as

/-- `dev 1 a` is the quantity `A = Σ |a_i - 2^(i-1)|` of the paper. -/
def dev (p : Int) (a : List Int) : Int := devPos p a + devNeg p a

/-- Signed deviation `Σ (a_k - p 2^k)`. -/
def etaSum (p : Int) : List Int → Int
  | [] => 0
  | a :: as => (a - p) + etaSum (2 * p) as

/-- Place value of the position that follows the list: `p 2^(length)`. -/
def placeAfter (p : Int) : List Int → Int
  | [] => p
  | _ :: as => placeAfter (2 * p) as

theorem devPos_nonneg (a : List Int) : ∀ p, 0 ≤ devPos p a := by
  induction a with
  | nil => intro p; simp [devPos]
  | cons a as ih =>
    intro p
    have := ih (2 * p)
    simp only [devPos]
    by_cases hp : p ≤ a <;> simp [hp] <;> omega

theorem devNeg_nonneg (a : List Int) : ∀ p, 0 ≤ devNeg p a := by
  induction a with
  | nil => intro p; simp [devNeg]
  | cons a as ih =>
    intro p
    have := ih (2 * p)
    simp only [devNeg]
    by_cases hp : p ≤ a <;> simp [hp] <;> omega

/-- The strip: `sigma a x - rank x` lies between `-A_-` and `A_+`. -/
theorem strip (a : List Int) : ∀ (p : Int) (x : List Bool), x.length = a.length →
    - devNeg p a ≤ sigma a x - rank p x ∧ sigma a x - rank p x ≤ devPos p a := by
  induction a with
  | nil =>
    intro p x h
    cases x with
    | nil => simp [sigma, rank, devPos, devNeg]
    | cons b bs => simp at h
  | cons a as ih =>
    intro p x h
    cases x with
    | nil => simp at h
    | cons b bs =>
      have hl : bs.length = as.length := by simpa using h
      have := ih (2 * p) bs hl
      simp only [sigma, rank, devPos, devNeg]
      cases b <;> by_cases hp : p ≤ a <;> simp [hp] <;> omega

/-- Rank strip lemma: two subsets with the same sum have ranks at distance at most `A`. -/
theorem rank_close (a : List Int) (x y : List Bool)
    (hx : x.length = a.length) (hy : y.length = a.length) (h : sigma a x = sigma a y) :
    rank 1 x - rank 1 y ≤ dev 1 a ∧ rank 1 y - rank 1 x ≤ dev 1 a := by
  have h1 := strip a 1 x hx
  have h2 := strip a 1 y hy
  unfold dev
  omega

/-- Telescoping of the binary place values. -/
theorem total_eq (l : List Int) : ∀ q, total l = etaSum q l + (placeAfter q l - q) := by
  induction l with
  | nil => intro q; simp [total, etaSum, placeAfter]
  | cons a as ih =>
    intro q
    have := ih (2 * q)
    simp only [total, etaSum, placeAfter]
    omega

/-- Carry weights, first identity: `c_j - Q = eta_j - Σ_{i<h<j} eta_h`. -/
theorem carry_weight (q aj : Int) (mid : List Int) :
    (aj - total mid) - q = (aj - placeAfter q mid) - etaSum q mid := by
  have := total_eq mid q
  omega

theorem etaSum_bounds (l : List Int) : ∀ q, - devNeg q l ≤ etaSum q l ∧ etaSum q l ≤ devPos q l := by
  induction l with
  | nil => intro q; simp [etaSum, devPos, devNeg]
  | cons a as ih =>
    intro q
    have := ih (2 * q)
    simp only [etaSum, devPos, devNeg]
    by_cases hp : q ≤ a <;> simp [hp] <;> omega

theorem devPos_append (l1 l2 : List Int) : ∀ p,
    devPos p (l1 ++ l2) = devPos p l1 + devPos (placeAfter p l1) l2 := by
  induction l1 with
  | nil => intro p; simp [devPos, placeAfter]
  | cons a as ih =>
    intro p
    have := ih (2 * p)
    simp only [List.cons_append, devPos, placeAfter]
    omega

theorem devNeg_append (l1 l2 : List Int) : ∀ p,
    devNeg p (l1 ++ l2) = devNeg p l1 + devNeg (placeAfter p l1) l2 := by
  induction l1 with
  | nil => intro p; simp [devNeg, placeAfter]
  | cons a as ih =>
    intro p
    have := ih (2 * p)
    simp only [List.cons_append, devNeg, placeAfter]
    omega

/-- Carry weights: `c_j = a_j - Σ_{i<h<j} a_h` satisfies `|c_j - Q| ≤ A`,
    where `Q = 2^i` is the place value after the prefix `lo`. -/
theorem carry_bound (lo mid hi : List Int) (aj : Int) :
    (aj - total mid) - placeAfter 1 lo ≤ dev 1 (lo ++ (mid ++ aj :: hi)) ∧
    placeAfter 1 lo - (aj - total mid) ≤ dev 1 (lo ++ (mid ++ aj :: hi)) := by
  have hc := carry_weight (placeAfter 1 lo) aj mid
  have hb := etaSum_bounds mid (placeAfter 1 lo)
  have e1 := devPos_append lo (mid ++ aj :: hi) 1
  have e2 := devNeg_append lo (mid ++ aj :: hi) 1
  have e3 := devPos_append mid (aj :: hi) (placeAfter 1 lo)
  have e4 := devNeg_append mid (aj :: hi) (placeAfter 1 lo)
  have n1 := devPos_nonneg lo 1
  have n2 := devNeg_nonneg lo 1
  have n3 := devPos_nonneg mid (placeAfter 1 lo)
  have n4 := devNeg_nonneg mid (placeAfter 1 lo)
  have n5 := devPos_nonneg hi (2 * placeAfter (placeAfter 1 lo) mid)
  have n6 := devNeg_nonneg hi (2 * placeAfter (placeAfter 1 lo) mid)
  unfold dev
  simp only [devPos, devNeg] at e3 e4
  by_cases hp : placeAfter (placeAfter 1 lo) mid ≤ aj <;> simp [hp] at e3 e4 <;> omega

theorem sigma_append (a1 a2 : List Int) : ∀ (x1 x2 : List Bool), x1.length = a1.length →
    sigma (a1 ++ a2) (x1 ++ x2) = sigma a1 x1 + sigma a2 x2 := by
  induction a1 with
  | nil =>
    intro x1 x2 h
    cases x1 with
    | nil => simp [sigma]
    | cons b bs => simp at h
  | cons a as ih =>
    intro x1 x2 h
    cases x1 with
    | nil => simp at h
    | cons b bs =>
      have hl : bs.length = as.length := by simpa using h
      have := ih bs x2 hl
      simp only [List.cons_append, sigma]
      omega

theorem sigma_replicate_true (l : List Int) : sigma l (List.replicate l.length true) = total l := by
  induction l with
  | nil => simp [sigma, total]
  | cons a as ih => simp [List.replicate_succ, sigma, total, ih]

theorem sigma_replicate_false (l : List Int) : ∀ k, sigma l (List.replicate k false) = 0 := by
  induction l with
  | nil => intro k; cases k <;> simp [sigma]
  | cons a as ih =>
    intro k
    cases k with
    | zero => simp [sigma]
    | succ k => simp [List.replicate_succ, sigma, ih k]

/-- The lift `phi_j(x, z)`: keep `x` on the prefix, put `1 - z` on the positions strictly
    between `i` and `j`, put `z` on position `j`, and `0` above. -/
def lift (x : List Bool) (z : Bool) (k r : Nat) : List Bool :=
  x ++ (List.replicate k (!z) ++ z :: List.replicate r false)

/-- The lift identity: `sigma(phi_j(x,z)) = m_j + sigma_i(x) + z c_j`, with `m_j = total mid`. -/
theorem lift_sum (lo mid hi : List Int) (aj : Int) (x : List Bool) (z : Bool)
    (hx : x.length = lo.length) :
    sigma (lo ++ (mid ++ aj :: hi)) (lift x z mid.length hi.length)
      = total mid + sigma lo x + (if z then aj - total mid else 0) := by
  unfold lift
  rw [sigma_append lo (mid ++ aj :: hi) x _ hx]
  rw [sigma_append mid (aj :: hi) (List.replicate mid.length (!z)) _ (by simp)]
  cases z with
  | false =>
    have h1 := sigma_replicate_true mid
    have h2 := sigma_replicate_false hi hi.length
    simp [sigma, h1, h2]
    omega
  | true =>
    have h1 := sigma_replicate_false mid mid.length
    have h2 := sigma_replicate_false hi hi.length
    simp [sigma, h1, h2]
    omega

/-- The lift is injective. -/
theorem lift_inj (x x' : List Bool) (z z' : Bool) (k r : Nat) (h : x.length = x'.length)
    (heq : lift x z k r = lift x' z' k r) : x = x' ∧ z = z' := by
  unfold lift at heq
  have h1 := List.append_inj heq h
  have h2 := List.append_inj h1.2 (by simp)
  have h3 := h2.2
  simp at h3
  exact ⟨h1.1, h3⟩

/-- Every collision of the list `(a_1, …, a_i, c_j)`
    lifts to a collision of the original list. -/
theorem core_collision_lifts (lo mid hi : List Int) (aj : Int) (x x' : List Bool) (z z' : Bool)
    (hx : x.length = lo.length) (hx' : x'.length = lo.length)
    (hne : x ≠ x' ∨ z ≠ z')
    (hcol : sigma lo x + (if z then aj - total mid else 0)
          = sigma lo x' + (if z' then aj - total mid else 0)) :
    lift x z mid.length hi.length ≠ lift x' z' mid.length hi.length ∧
    sigma (lo ++ (mid ++ aj :: hi)) (lift x z mid.length hi.length)
      = sigma (lo ++ (mid ++ aj :: hi)) (lift x' z' mid.length hi.length) := by
  constructor
  · intro heq
    have := lift_inj x x' z z' mid.length hi.length (by omega) heq
    cases hne with
    | inl h => exact h this.1
    | inr h => exact h this.2
  · rw [lift_sum lo mid hi aj x z hx, lift_sum lo mid hi aj x' z' hx']
    omega

/-! ### Arithmetic steps of the kernel lemma -/

/-- Case 2: `Q - A ≤ c_j` and `W_i ≤ Q - 1 + A` give `0 < c_j` and `W_i < 2 c_j`. -/
theorem kernel_carry (Q A c Wi : Int) (hA : 1 ≤ A) (hQ : 8 * A ≤ Q)
    (hc : Q - A ≤ c) (hW : Wi ≤ Q - 1 + A) : 0 < c ∧ Wi < 2 * c := by
  omega

/-- Case 2, choice of `j`: `e_{j-1} ≥ e_i > e_j` gives `c_j < Q`, since `c_j - Q = eta_j - (e_{j-1} - e_i)`. -/
theorem kernel_carry_below (Q c ei ejm1 ej : Int) (h1 : ei ≤ ejm1) (h2 : ej < ei)
    (hc : c - Q = (ej - ejm1) - (ejm1 - ei)) : c < Q := by
  omega

/-- Two numbers in `[0, 2c)` whose difference is a multiple of `c` differ by `0` or `±c`. -/
theorem wrap_once (c s t k : Int) (hc : 0 < c) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs2 : s < 2 * c) (ht2 : t < 2 * c) (hk : s - t = k * c) :
    s = t ∨ s = t + c ∨ t = s + c := by
  have hk1 : k ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have h2 : (2 : Int) ≤ k := by omega
    have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hc)
    omega
  have hk2 : -1 ≤ k := by
    apply Classical.byContradiction
    intro h
    have h2 : k ≤ (-2 : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hc)
    omega
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with h | h | h <;> subst h <;> simp at hk <;> omega

/-! ### Kernel lemma: modular collisions of the kernel lift to integer collisions -/

/-- For non-negative weights every subset sum lies in `[0, total]`. -/
theorem sigma_bounds (l : List Int) (hpos : ∀ a ∈ l, 0 ≤ a) :
    ∀ x : List Bool, 0 ≤ sigma l x ∧ sigma l x ≤ total l := by
  induction l with
  | nil => intro x; cases x <;> simp [sigma, total]
  | cons a as ih =>
    intro x
    have ha : 0 ≤ a := hpos a (by simp)
    have hrest : ∀ b ∈ as, 0 ≤ b := fun b hb => hpos b (by simp [hb])
    have ht : 0 ≤ total as := by
      have := (ih hrest []).2
      simp [sigma] at this
      exact this
    cases x with
    | nil => simp [sigma, total]; omega
    | cons b bs =>
      have := ih hrest bs
      simp only [sigma, total]
      cases b <;> simp <;> omega

/-- Kernel lemma, Case 2 ("prefix modulo `c_j`"): if the prefix sums stay below `2 c_j`,
    every collision of the prefix modulo `c_j` yields two distinct subsets of the
    original list with the same integer sum. -/
theorem kernel_carry_lifts (lo mid hi : List Int) (aj : Int) (x y : List Bool)
    (hpos : ∀ a ∈ lo, 0 ≤ a)
    (hx : x.length = lo.length) (hy : y.length = lo.length) (hne : x ≠ y)
    (hc : 0 < aj - total mid) (hW : total lo < 2 * (aj - total mid))
    (hmod : sigma lo x % (aj - total mid) = sigma lo y % (aj - total mid)) :
    ∃ X Y : List Bool, X ≠ Y ∧
      sigma (lo ++ (mid ++ aj :: hi)) X = sigma (lo ++ (mid ++ aj :: hi)) Y := by
  have bx := sigma_bounds lo hpos x
  have by' := sigma_bounds lo hpos y
  have hz : (sigma lo x - sigma lo y) % (aj - total mid) = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).1 hmod
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hz
  have hk' : sigma lo x - sigma lo y = k * (aj - total mid) := by
    rw [hk, Int.mul_comm]
  have hcases := wrap_once (aj - total mid) (sigma lo x) (sigma lo y) k hc bx.1 by'.1
    (by omega) (by omega) hk'
  rcases hcases with h | h | h
  · have := core_collision_lifts lo mid hi aj x y false false hx hy (Or.inl hne) (by simp [h])
    exact ⟨_, _, this.1, this.2⟩
  · have := core_collision_lifts lo mid hi aj x y false true hx hy (Or.inr (by simp)) (by simp; omega)
    exact ⟨_, _, this.1, this.2⟩
  · have := core_collision_lifts lo mid hi aj x y true false hx hy (Or.inr (by simp)) (by simp; omega)
    exact ⟨_, _, this.1, this.2⟩

/-- Kernel lemma, Cases 0 and 1 (no wrap-around): a collision modulo `q > total lo`
    is an integer collision, and padding with zeros lifts it. -/
theorem kernel_nowrap_lifts (lo hi : List Int) (q : Int) (x y : List Bool)
    (hpos : ∀ a ∈ lo, 0 ≤ a)
    (hx : x.length = lo.length) (hy : y.length = lo.length) (hne : x ≠ y)
    (hq : total lo < q) (hmod : sigma lo x % q = sigma lo y % q) :
    x ++ List.replicate hi.length false ≠ y ++ List.replicate hi.length false ∧
    sigma (lo ++ hi) (x ++ List.replicate hi.length false)
      = sigma (lo ++ hi) (y ++ List.replicate hi.length false) := by
  have bx := sigma_bounds lo hpos x
  have by' := sigma_bounds lo hpos y
  have e1 : sigma lo x % q = sigma lo x := Int.emod_eq_of_lt bx.1 (by omega)
  have e2 : sigma lo y % q = sigma lo y := Int.emod_eq_of_lt by'.1 (by omega)
  constructor
  · intro heq
    exact hne (List.append_inj heq (by omega)).1
  · rw [sigma_append lo hi x _ hx, sigma_append lo hi y _ hy]
    rw [sigma_replicate_false hi hi.length]
    omega

end PESS

/-! Axiom audit: the statements below depend only on Lean's standard axioms. -/
#print axioms PESS.rank_close
#print axioms PESS.carry_bound
#print axioms PESS.lift_sum
#print axioms PESS.lift_inj
#print axioms PESS.core_collision_lifts
#print axioms PESS.wrap_once
#print axioms PESS.kernel_carry
#print axioms PESS.kernel_carry_below
#print axioms PESS.kernel_carry_lifts
#print axioms PESS.kernel_nowrap_lifts
