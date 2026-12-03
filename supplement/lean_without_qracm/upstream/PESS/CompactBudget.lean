module

public import PESS.CompactBitSplit

@[expose] public section

/-!
# Selecting the compact table split from its budget

The scan multiplies completed digit sizes until the next digit would exceed
S. It then cuts that digit at the largest power of two fitting the remaining
budget. The returned table has R in (S/2,S], and the padded right search has
at most 4M/S points. No exponentially large domain is enumerated by the scan.
-/

namespace PESS.CompactBudget

structure Cut where
  index : ℕ
  prefixSize : ℕ
  digit : ℕ
  suffixSize : ℕ
  lowBits : ℕ

def choose (S : ℕ) : ℕ → List ℕ → Option Cut
  | _, [] => none
  | P, d :: ds =>
    if P * d ≤ S then
      (choose S (P * d) ds).map (fun c => { c with index := c.index + 1 })
    else some ⟨0, P, d, ds.prod, (S / P).log2⟩

theorem choose_exists (S P : ℕ) (ds : List ℕ)
    (hP : 0 < P) (hPS : P ≤ S) (hd : ∀ d ∈ ds, 1 ≤ d)
    (hSM : S < P * ds.prod) :
    ∃ c, choose S P ds = some c ∧
      0 < c.prefixSize ∧ c.prefixSize ≤ S ∧ S < c.prefixSize * c.digit ∧
      c.prefixSize * c.digit * c.suffixSize = P * ds.prod ∧
      c.lowBits = (S / c.prefixSize).log2 ∧ c.index < ds.length := by
  induction ds generalizing P with
  | nil => simp at hSM; omega
  | cons d ds ih =>
    have hd0 : 0 < d := lt_of_lt_of_le (by decide : 0 < 1) (hd d (by simp))
    by_cases hPd : P * d ≤ S
    · have htail : S < (P * d) * ds.prod := by simpa [List.prod_cons, mul_assoc] using hSM
      obtain ⟨c, hc, hp, hps, hcross, hpop, hbits, hidx⟩ := ih
        (P * d) (Nat.mul_pos hP hd0) hPd (fun e he => hd e (by simp [he])) htail
      refine ⟨{ c with index := c.index + 1 }, ?_, hp, hps, hcross, ?_, hbits, ?_⟩
      · simp [choose, hPd, hc]
      · simpa [List.prod_cons, mul_assoc] using hpop
      · simp only [List.length_cons]
        omega
    · exact ⟨⟨0, P, d, ds.prod, (S / P).log2⟩,
        by simp [choose, hPd], hP, hPS, by change S < P * d; omega,
        by simp [List.prod_cons, mul_assoc], rfl, by simp⟩

/-- The exact integer choice of low-bit width has no digit-size dependence. -/
theorem dyadic_cut_bounds (S P d : ℕ) (hP : 0 < P) (hPS : P ≤ S)
    (hcross : S < P * d) :
    let h := 2 ^ (S / P).log2
    0 < h ∧ h ≤ d ∧ P * h ≤ S ∧ S < 2 * (P * h) := by
  dsimp only
  have hdiv : 0 < S / P := Nat.div_pos hPS hP
  have hl : 2 ^ (S / P).log2 ≤ S / P := Nat.log2_self_le hdiv.ne'
  have hu : S / P < 2 ^ ((S / P).log2 + 1) := Nat.lt_log2_self
  have hdd : S / P < d := by
    exact (Nat.div_lt_iff_lt_mul hP).mpr (by simpa [mul_comm] using hcross)
  have hPS' := Nat.mul_div_le S P
  have hupper : S < P * 2 ^ ((S / P).log2 + 1) := by
    exact (Nat.div_lt_iff_lt_mul hP).mp hu |>.trans_eq (mul_comm _ _)
  refine ⟨by positivity, le_trans hl hdd.le, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left P hl).trans (by simpa [mul_comm] using hPS')
  · rw [pow_succ] at hupper
    nlinarith

/-- A chosen split yields the exact claimed left-size interval. -/
theorem chosen_left_budget (S P : ℕ) (ds : List ℕ)
    (hP : 0 < P) (hPS : P ≤ S) (hd : ∀ d ∈ ds, 1 ≤ d)
    (hSM : S < P * ds.prod) :
    ∃ c, choose S P ds = some c ∧
      0 < 2 ^ c.lowBits ∧ 2 ^ c.lowBits ≤ c.digit ∧
      c.prefixSize * 2 ^ c.lowBits ≤ S ∧ S < 2 * (c.prefixSize * 2 ^ c.lowBits) ∧
      c.prefixSize * c.digit * c.suffixSize = P * ds.prod := by
  obtain ⟨c, hc, hp, hps, hcross, hpop, hbits, hidx⟩ := choose_exists S P ds hP hPS hd hSM
  obtain ⟨hh, hhd, hleft, hright⟩ := dyadic_cut_bounds S c.prefixSize c.digit hp hps hcross
  exact ⟨c, hc, by positivity, by simpa [hbits] using hhd,
    by simpa [hbits] using hleft, by simpa [hbits] using hright, hpop⟩

/-- Integer cross-multiplication form of |right| < 4 M / S. -/
theorem right_budget (P T d h S : ℕ) (hhd : h ≤ d) (hleft : S < 2 * (P * h))
    (hT : 0 < T) :
    S * ((d / h + 1) * T) < 4 * (P * d * T) := by
  have hpad := PartialDigitSplit.full_split_product_bound P T d h hhd
  have hright : 0 < (d / h + 1) * T := Nat.mul_pos (Nat.succ_pos (d / h)) hT
  have hs := Nat.mul_lt_mul_of_pos_right hleft hright
  nlinarith

def scanSteps (S : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | P, d :: ds => if P * d ≤ S then scanSteps S (P * d) ds + 1 else 1

theorem scanSteps_bound (S P : ℕ) (ds : List ℕ) : scanSteps S P ds ≤ ds.length := by
  induction ds generalizing P with
  | nil => simp [scanSteps]
  | cons d ds ih =>
    simp only [scanSteps, List.length_cons]
    split
    · have h := ih (P * d)
      omega
    · omega

end PESS.CompactBudget
