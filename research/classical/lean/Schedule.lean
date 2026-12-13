import Parameters
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

/-! Explicit arithmetic schedule for the sixteen-row search. -/
namespace PESS.ClassicalBridge.Parameters
open ClassicalMass Filter
noncomputable section
set_option exponentiation.threshold 100000

def baseBound := (18).factorial * 16^18

def primeAfter (a : ℕ) := Nat.find (Nat.exists_infinite_primes (a+1))

theorem primeAfter_spec (a : ℕ) :
    a < primeAfter a ∧ Nat.Prime (primeAfter a) :=
  Nat.find_spec (Nat.exists_infinite_primes (a+1))

def p₀ := primeAfter baseBound
def p₁ := primeAfter p₀
def p₂ := primeAfter p₁
def p₃ := primeAfter p₂

theorem primes :
    baseBound < p₀ ∧ p₀ < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧
    p₀.Prime ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime :=
  ⟨(primeAfter_spec _).1, (primeAfter_spec _).1, (primeAfter_spec _).1,
   (primeAfter_spec _).1, (primeAfter_spec _).2, (primeAfter_spec _).2,
   (primeAfter_spec _).2, (primeAfter_spec _).2⟩

theorem threshold_exists {p : ℕ} (hp : p.Prime) (r m : ℕ) :
    ∃ k : ℕ, 2^(r*m) ≤ (p^k)^100000 := by
  refine ⟨r*m, ?_⟩
  apply (Nat.pow_le_pow_left hp.two_le (r*m)).trans
  simpa only [pow_one] using Nat.pow_le_pow_right (pow_pos hp.pos (r*m))
    (show (1:ℕ) ≤ 100000 by decide)

def pick (p : ℕ) (hp : p.Prime) (r m : ℕ) := p ^ Nat.find (threshold_exists hp r m)

theorem pick_two {p : ℕ} (hp : p.Prime) {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    chosen p r m (pick p hp r m) := by
  have he := threshold_exists hp r m
  have ha := Nat.find_spec he
  unfold pick
  cases h : Nat.find he with
  | zero =>
    rw [h, pow_zero, one_pow] at ha
    have := Nat.one_lt_pow (Nat.mul_pos hr hm).ne' (show (1:ℕ) < 2 by decide)
    omega
  | succ k =>
    rw [h] at ha
    exact ⟨k, rfl, lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega)), ha⟩

theorem pick_pos (p : ℕ) (hp : p.Prime) (r m : ℕ) : 0 < pick p hp r m :=
  pow_pos hp.pos _

def settings (m : ℕ) : Params :=
  let a := pick p₀ (primeAfter_spec _).2 18624 m
  let b := pick p₁ (primeAfter_spec _).2 19980 m
  let c := pick p₂ (primeAfter_spec _).2 19828 m
  let d := pick p₃ (primeAfter_spec _).2 19315 m
  { U := max 1 (width m a b c d)
    a := a, b := b, c := c, d := d
    hU := ⟨by omega⟩
    ha := ⟨(pick_pos _ _ _ _).ne'⟩
    hb := ⟨(pick_pos _ _ _ _).ne'⟩
    hc := ⟨(pick_pos _ _ _ _).ne'⟩
    hd := ⟨(pick_pos _ _ _ _).ne'⟩ }

theorem width_pos {m a b c d C : ℕ}
    (ha : a ≤ C) (hb : b ≤ C) (hc : c ≤ C) (hd : d ≤ C)
    (hC : 2 ≤ C) (hfit : C^5 * (m+6)^4 ≤ budget m)
    (hs : 0 < a*b*c*d) : 0 < width m a b c d := by
  let step := 2 * (a*b*c*d)
  have he : step ≤ C^5 := by
    calc
      _ ≤ C * (C*C*C*C) := Nat.mul_le_mul hC (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd)
      _ = _ := by ring
  exact Nat.mul_pos (Nat.mul_pos (by decide) hs) (Nat.div_pos
    ((Nat.mul_le_mul_right _ he).trans hfit) (Nat.mul_pos
      (Nat.mul_pos (by decide) hs) (by positivity)))

theorem sizes : ∀ᶠ m in atTop, Sizes (settings m) p₀ p₁ p₂ p₃ m := by
  filter_upwards [five_fit p₃, eventually_ge_atTop 1] with m hfit hm
  obtain ⟨_,h01,h12,h23,hp₀,hp₁,hp₂,hp₃⟩ := primes
  have ha : chosen p₀ 18624 m (settings m).a := pick_two hp₀ (by decide) hm
  have hb : chosen p₁ 19980 m (settings m).b := pick_two hp₁ (by decide) hm
  have hc : chosen p₂ 19828 m (settings m).c := pick_two hp₂ (by decide) hm
  have hd : chosen p₃ 19315 m (settings m).d := pick_two hp₃ (by decide) hm
  refine ⟨?_,ha,hb,hc,hd⟩
  have hh : 2 ≤ bound p₃ m := hp₃.two_le.trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  apply max_eq_right
  exact width_pos (ha.le (by omega) (by decide)) (hb.le (by omega) (by decide))
    (hc.le (by omega) (by decide)) (hd.le le_rfl (by decide)) hh hfit
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pick_pos _ _ _ _) (pick_pos _ _ _ _))
      (pick_pos _ _ _ _)) (pick_pos _ _ _ _))

set_option pp.fullNames true
#print axioms primes
#print axioms pick_two
#print axioms sizes
end
end PESS.ClassicalBridge.Parameters
