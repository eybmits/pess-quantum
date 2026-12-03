module

public import PESS.RawCharacterProgram

@[expose] public section

namespace PESS.RawNumericProgram

open RawProgram RawNumeric

abbrev DoubleRegs (n : ℕ) := PairRegs n × PairRegs n

def DoubleRegs.lift {n m : ℕ} (x : DoubleRegs n) (p : Program n m) : DoubleRegs m :=
  (x.1.lift p, x.2.lift p)

def DoubleRegs.Represents {n : ℕ} (x : DoubleRegs n) (v : Fin n → ℤ) (a : Pair × Pair) : Prop :=
  x.1.Represents v a.1 ∧ x.2.Represents v a.2

theorem DoubleRegs.lift_represents {n m : ℕ} (x : DoubleRegs n) (p : Program n m)
    (v : Fin n → ℤ) (a : Pair × Pair) (h : x.Represents v a) :
    (x.lift p).Represents (p.eval v) a :=
  ⟨x.1.lift_represents p v a.1 h.1, x.2.lift_represents p v a.2 h.2⟩

def pairMulRounded {n : ℕ} (p : ℕ) (x y : PairRegs n) : Build n PairRegs :=
  let m := pairMul x y
  m.append (pairRounded p m.result)

theorem pairMulRounded_correct {n : ℕ} (p : ℕ) (x y : PairRegs n) (v : Fin n → ℤ) (a b : Pair)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (pairMulRounded p x y).result.Represents ((pairMulRounded p x y).code.eval v) ((a.mul b).rounded p) := by
  have h := pairRounded_correct p (pairMul x y).result ((pairMul x y).code.eval v) (a.mul b)
    (pairMul_correct x y v a b hx hy)
  simpa only [pairMulRounded, Build.append, Program.eval_append] using h

theorem pairMulRounded_steps {n : ℕ} (p : ℕ) (x y : PairRegs n) :
    (pairMulRounded p x y).code.steps = 12 := rfl

def blend {n : ℕ} (p : ℕ) (t : Scalar) (x y : PairRegs n) : Build n PairRegs :=
  let first := pairScaleConstant t x
  let second := pairScaleConstant ((Scalar.integer 1).add t.neg) (y.lift first.code)
  let sum := pairAdd (first.result.lift second.code) second.result
  first.append (second.append (sum.append (pairRounded p sum.result)))

theorem blend_correct {n : ℕ} (p : ℕ) (t : Scalar) (x y : PairRegs n) (v : Fin n → ℤ) (a b : Pair)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (blend p t x y).result.Represents ((blend p t x y).code.eval v)
      (RawNumericCoefficient.blend p t a b) := by
  let first := pairScaleConstant t x
  let second := pairScaleConstant ((Scalar.integer 1).add t.neg) (y.lift first.code)
  let sum := pairAdd (first.result.lift second.code) second.result
  have hf := pairScaleConstant_correct t x v a hx
  have hy' := y.lift_represents first.code v b hy
  have hs := pairScaleConstant_correct ((Scalar.integer 1).add t.neg) (y.lift first.code)
    (first.code.eval v) b hy'
  have hf' := first.result.lift_represents second.code (first.code.eval v) (Pair.scale t a) hf
  have hsum := pairAdd_correct (first.result.lift second.code) second.result (second.code.eval (first.code.eval v))
    (Pair.scale t a) (Pair.scale ((Scalar.integer 1).add t.neg) b) hf' hs
  have hr := pairRounded_correct p sum.result (sum.code.eval (second.code.eval (first.code.eval v)))
    ((Pair.scale t a).add (Pair.scale ((Scalar.integer 1).add t.neg) b)) hsum
  simpa only [blend, first, second, sum, Build.append, Program.eval_append, RawNumericCoefficient.blend] using hr

theorem blend_steps {n : ℕ} (p : ℕ) (t : Scalar) (x y : PairRegs n) :
    (blend p t x y).code.steps = 22 := rfl

def combine {n : ℕ} (p : ℕ) (t : Scalar) (x y : DoubleRegs n) : Build n DoubleRegs :=
  let first := pairMulRounded p x.1 y.1
  let second := pairMulRounded p (x.1.lift first.code) (y.2.lift first.code)
  let average := blend p t (x.2.lift (first.code.append second.code)) second.result
  ⟨average.out, first.code.append (second.code.append average.code),
    (first.result.lift (second.code.append average.code), average.result)⟩

theorem combine_correct {n : ℕ} (p : ℕ) (t : Scalar) (x y : DoubleRegs n) (v : Fin n → ℤ) (a b : Pair × Pair)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (combine p t x y).result.Represents ((combine p t x y).code.eval v)
      (RawNumericCoefficient.combine p t a b) := by
  let first := pairMulRounded p x.1 y.1
  let second := pairMulRounded p (x.1.lift first.code) (y.2.lift first.code)
  let average := blend p t (x.2.lift (first.code.append second.code)) second.result
  have hf := pairMulRounded_correct p x.1 y.1 v a.1 b.1 hx.1 hy.1
  have hs := pairMulRounded_correct p (x.1.lift first.code) (y.2.lift first.code) (first.code.eval v) a.1 b.2
    (x.1.lift_represents first.code v a.1 hx.1) (y.2.lift_represents first.code v b.2 hy.2)
  have hx2 := x.2.lift_represents (first.code.append second.code) v a.2 hx.2
  rw [Program.eval_append] at hx2
  have hb := blend_correct p t (x.2.lift (first.code.append second.code)) second.result
    (second.code.eval (first.code.eval v)) a.2 ((a.1.mul b.2).rounded p) hx2 hs
  have hf' := first.result.lift_represents (second.code.append average.code) (first.code.eval v)
    ((a.1.mul b.1).rounded p) hf
  rw [Program.eval_append] at hf'
  exact ⟨by simpa only [combine, first, second, average, Program.eval_append, RawNumericCoefficient.combine] using hf',
    by simpa only [combine, first, second, average, Program.eval_append, RawNumericCoefficient.combine] using hb⟩

theorem combine_steps {n : ℕ} (p : ℕ) (t : Scalar) (x y : DoubleRegs n) :
    (combine p t x y).code.steps = 46 := rfl

def geometricZero (n : ℕ) : Build n DoubleRegs :=
  let first := pairConstant n Pair.one
  let second := pairConstant first.out Pair.zero
  ⟨second.out, first.code.append second.code, (first.result.lift second.code, second.result)⟩

theorem geometricZero_correct (n : ℕ) (v : Fin n → ℤ) :
    (geometricZero n).result.Represents ((geometricZero n).code.eval v) (Pair.one, Pair.zero) := by
  let first := pairConstant n Pair.one
  let second := pairConstant first.out Pair.zero
  have h1 := first.result.lift_represents second.code (first.code.eval v) Pair.one (pairConstant_correct n Pair.one v)
  have h2 := pairConstant_correct first.out Pair.zero (first.code.eval v)
  exact ⟨by simpa only [geometricZero, first, second, Program.eval_append] using h1,
    by simpa only [geometricZero, first, second, Program.eval_append] using h2⟩

def geometric {n : ℕ} (p : ℕ) (w : PairRegs n) (D : ℕ) : Build n DoubleRegs :=
  if hD : D = 0 then geometricZero n
  else
    let h := D / 2
    let prev := geometric p w h
    let doubled := combine p (Scalar.constant ((h : ℚ) / (h + h : ℕ))) prev.result prev.result
    if D % 2 = 0 then prev.append doubled
    else
      let one := pairConstant doubled.out Pair.one
      let all := prev.code.append (doubled.code.append one.code)
      let last := combine p (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
        (doubled.result.lift one.code) (w.lift all, one.result)
      prev.append (doubled.append (one.append last))
termination_by D
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hD) (by decide)

theorem geometric_correct {n : ℕ} (p : ℕ) (w : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hw : w.Represents v a) (D : ℕ) :
    (geometric p w D).result.Represents ((geometric p w D).code.eval v)
      (RawNumericCoefficient.geometric p a D) := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases hz : D = 0
    · subst D
      have he : geometric p w 0 = geometricZero n := by rw [geometric, dif_pos rfl]
      have hr : RawNumericCoefficient.geometric p a 0 = (Pair.one, Pair.zero) := by
        rw [RawNumericCoefficient.geometric, dif_pos rfl]
      rw [he, hr]
      exact geometricZero_correct n v
    · let h := D / 2
      let prev := geometric p w h
      let t := Scalar.constant ((h : ℚ) / (h + h : ℕ))
      let doubled := combine p t prev.result prev.result
      have hp : prev.result.Represents (prev.code.eval v) (RawNumericCoefficient.geometric p a h) :=
        ih h (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      have hd := combine_correct p t prev.result prev.result (prev.code.eval v)
        (RawNumericCoefficient.geometric p a h) (RawNumericCoefficient.geometric p a h) hp hp
      have he : geometric p w D =
          if D % 2 = 0 then prev.append doubled
          else
            let one := pairConstant doubled.out Pair.one
            let all := prev.code.append (doubled.code.append one.code)
            let last := combine p (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
              (doubled.result.lift one.code) (w.lift all, one.result)
            prev.append (doubled.append (one.append last)) := by
        rw [geometric, dif_neg hz]
      have hr : RawNumericCoefficient.geometric p a D =
          if D % 2 = 0 then
            RawNumericCoefficient.combine p t (RawNumericCoefficient.geometric p a h)
              (RawNumericCoefficient.geometric p a h)
          else RawNumericCoefficient.combine p
            (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
            (RawNumericCoefficient.combine p t (RawNumericCoefficient.geometric p a h)
              (RawNumericCoefficient.geometric p a h)) (a, Pair.one) := by
        rw [RawNumericCoefficient.geometric, dif_neg hz]
      by_cases heven : D % 2 = 0
      · rw [if_pos heven] at he hr
        rw [he, hr]
        simpa only [Build.append, Program.eval_append] using hd
      · rw [if_neg heven] at he hr
        rw [he, hr]
        let one := pairConstant doubled.out Pair.one
        let all := prev.code.append (doubled.code.append one.code)
        have hd' := doubled.result.lift_represents one.code (doubled.code.eval (prev.code.eval v))
          (RawNumericCoefficient.combine p t (RawNumericCoefficient.geometric p a h)
            (RawNumericCoefficient.geometric p a h)) hd
        have hw' := w.lift_represents all v a hw
        simp only [all, Program.eval_append] at hw'
        have ho := pairConstant_correct doubled.out Pair.one (doubled.code.eval (prev.code.eval v))
        have hl := combine_correct p (Scalar.constant (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)))
          (doubled.result.lift one.code) (w.lift all, one.result)
          (one.code.eval (doubled.code.eval (prev.code.eval v))) _ (a, Pair.one) hd' ⟨hw', ho⟩
        simpa only [h, prev, t, doubled, one, all, Build.append, Program.eval_append] using hl

theorem geometric_steps {n : ℕ} (p : ℕ) (w : PairRegs n) (D : ℕ) :
    (geometric p w D).code.steps ≤ 95 * GeometricEvaluation.rounds D + 6 := by
  let count : Build n DoubleRegs → ℕ := fun b => b.code.steps
  change count (geometric p w D) ≤ _
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases hz : D = 0
    · subst D
      rw [geometric, GeometricEvaluation.rounds, dite_eq_left rfl, dite_eq_left rfl]
      change (6 : ℕ) ≤ 95 * 0 + 6
      omega
    · have hh := ih (D / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      dsimp only [count] at hh
      rw [geometric, GeometricEvaluation.rounds, dite_eq_right hz, dite_eq_right hz]
      dsimp only
      by_cases heven : D % 2 = 0
      · rw [ite_eq_left heven]
        dsimp only [count, Build.append]
        rw [Program.steps_append, combine_steps]
        omega
      · rw [ite_eq_right heven]
        dsimp only [count, Build.append]
        simp only [Program.steps_append, combine_steps,
          show ∀n, (pairConstant n Pair.one).code.steps = 3 from fun _ => rfl]
        omega

end PESS.RawNumericProgram
