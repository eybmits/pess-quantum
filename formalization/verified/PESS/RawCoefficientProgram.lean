module

public import PESS.RawGeometricProgram

@[expose] public section

/-!
# Literal integer programs for the complete Fourier coefficient

The frequency is an input register, not a precomputed table index.  The
public weights and digit sizes determine one straight-line program.  This
file links that program to the numerical source used by the sampler.
-/

open scoped BigOperators

namespace PESS.RawCoefficientProgram

open RawProgram RawNumeric RawNumericProgram

set_option maxHeartbeats 3000000

def residue {n : ℕ} (q a : ℕ) (index : Fin n) : Build n Fin :=
  ⟨n + 4,
    .step (.const a)
      (.step (.multiply (new (n := n) (extra := 1) 0 (by omega)) (lift index 1))
        (.step (.const q)
          (.step (.remainder (new (n := n) (extra := 3) 1 (by omega))
            (new (n := n) (extra := 3) 2 (by omega))) (.done _)))),
    new (extra := 4) 3 (by omega)⟩

theorem residue_correct {n : ℕ} (q a : ℕ) (index : Fin n) (v : Fin n → ℤ)
    (j : ℕ) (hj : v index = j) :
    (residue q a index).code.eval v (residue q a index).result = (a * j % q : ℕ) := by
  have hi := index.isLt
  simp (disch := omega) [residue, Program.eval, Op.eval, extend, new, lift, hj,
    Int.natCast_emod, Int.natCast_mul]

def digit {n : ℕ} (p D q a : ℕ) (index : Fin n) : Build n PairRegs :=
  let r := residue q a index
  let c := RawNumericProgram.character (NumericCoefficient.digitPrecision p D) q r.result
  let g := geometric (NumericCoefficient.digitPrecision p D) c.result D
  r.append (c.append (g.map (fun _ z => z.2)))

theorem digit_correct {n : ℕ} (p D q a : ℕ) (hq : 0 < q)
    (index : Fin n) (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) :
    (digit p D q a index).result.Represents ((digit p D q a index).code.eval v)
      (RawNumericCoefficient.digit p D q hq ((a * j : ℕ) : ZMod q)) := by
  let r := residue q a index
  let c := RawNumericProgram.character (NumericCoefficient.digitPrecision p D) q r.result
  let g := geometric (NumericCoefficient.digitPrecision p D) c.result D
  have hv : ((a * j : ℕ) : ZMod q).val = a * j % q := ZMod.val_natCast _ _
  have hr := residue_correct q a index v j hj
  have hc := character_correct (NumericCoefficient.digitPrecision p D) q hq r.result
    (r.code.eval v) (a * j % q) hr
  have hg := geometric_correct (NumericCoefficient.digitPrecision p D) c.result
    (c.code.eval (r.code.eval v))
    (RawNumeric.character (NumericCoefficient.digitPrecision p D) q (a * j % q) hq) hc D
  simpa only [digit, r, c, g, Build.append, Build.map, Program.eval_append,
    RawNumericCoefficient.digit, hv] using hg.2

/-- The list order is the numerical product's order, including each dyadic reset. -/
def factors {n : ℕ} (p q : ℕ) (index : Fin n) : List (ℕ × ℕ) → Build n PairRegs
  | [] => pairConstant n Pair.one
  | (D, a) :: xs =>
      let first := digit p D q a index
      let rest := factors p q (Fin.castLE first.code.le index) xs
      first.append (rest.append (pairMulRounded p (first.result.lift rest.code) rest.result))

def factorValues (p q : ℕ) (hq : 0 < q) (j : ℕ) (xs : List (ℕ × ℕ)) : List Pair :=
  xs.map (fun da => RawNumericCoefficient.digit p da.1 q hq ((da.2 * j : ℕ) : ZMod q))

theorem factors_correct {n : ℕ} (p q : ℕ) (hq : 0 < q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) (xs : List (ℕ × ℕ)) :
    (factors p q index xs).result.Represents ((factors p q index xs).code.eval v)
      (RawNumericCoefficient.product p (factorValues p q hq j xs)) := by
  induction xs generalizing n with
  | nil =>
      exact pairConstant_correct n Pair.one v
  | cons da xs ih =>
      rcases da with ⟨D, a⟩
      let first := digit p D q a index
      let rest := factors p q (Fin.castLE first.code.le index) xs
      have hf := digit_correct p D q a hq index v j hj
      have hj' : first.code.eval v (Fin.castLE first.code.le index) = j := by
        rw [Program.eval_prefix, hj]
      have ht := ih (Fin.castLE first.code.le index) (first.code.eval v) hj'
      have hf' := first.result.lift_represents rest.code (first.code.eval v) _ hf
      have hm := pairMulRounded_correct p (first.result.lift rest.code) rest.result
        (rest.code.eval (first.code.eval v)) _ _ hf' ht
      simpa only [factors, first, rest, Build.append, Program.eval_append,
        factorValues, List.map_cons, RawNumericCoefficient.product] using hm

def normalized {n m q : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) : Build n PairRegs :=
  factors (p + 2 * m + 1) q index (List.ofFn fun i : Fin m => (d i, (a i).val))

theorem normalized_correct {n m q : ℕ} [NeZero q] (p : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) :
    (normalized p d a index).result.Represents ((normalized p d a index).code.eval v)
      (RawNumericCoefficient.normalized p (Nat.pos_of_ne_zero (NeZero.ne q)) d a (j : ZMod q)) := by
  have h := factors_correct (p + 2 * m + 1) q (Nat.pos_of_ne_zero (NeZero.ne q))
    index v j hj (List.ofFn fun i : Fin m => (d i, (a i).val))
  have he : factorValues (p + 2 * m + 1) q (Nat.pos_of_ne_zero (NeZero.ne q)) j
      (List.ofFn fun i : Fin m => (d i, (a i).val)) =
      List.ofFn (fun i : Fin m => RawNumericCoefficient.digit (p + 2 * m + 1)
        (d i) q (Nat.pos_of_ne_zero (NeZero.ne q)) (a i * (j : ZMod q))) := by
    rw [factorValues, List.map_ofFn]
    apply congrArg (fun f : Fin m → Pair => List.ofFn f)
    apply funext
    intro i
    have hcast : (((a i).val * j : ℕ) : ZMod q) = a i * (j : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact congrArg (fun z : ZMod q => RawNumericCoefficient.digit (p + 2 * m + 1)
      (d i) q (Nat.pos_of_ne_zero (NeZero.ne q)) z) hcast
  rw [he] at h
  exact h

def selectPair {n : ℕ} (condition : Fin n) (x y : PairRegs n) : Build n PairRegs :=
  ⟨n + 3,
    .step (.select condition x.re y.re)
      (.step (.select (lift condition 1) (lift x.im 1) (lift y.im 1))
        (.step (.select (lift condition 2) (lift x.den 2) (lift y.den 2)) (.done _))),
    ⟨new (extra := 3) 0 (by omega), new (extra := 3) 1 (by omega), new (extra := 3) 2 (by omega)⟩⟩

theorem selectPair_correct {n : ℕ} (condition : Fin n) (x y : PairRegs n)
    (v : Fin n → ℤ) (a b : Pair) (hx : x.Represents v a) (hy : y.Represents v b) :
    (selectPair condition x y).result.Represents ((selectPair condition x y).code.eval v)
      (if v condition % 2 = 1 then a else b) := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  rcases hy with ⟨hyr, hyi, hyd⟩
  have hc := condition.isLt
  have hr := x.re.isLt
  have hi := x.im.isLt
  have hd := x.den.isLt
  have hrr := y.re.isLt
  have hii := y.im.isLt
  have hdd := y.den.isLt
  by_cases h : v condition % 2 = 1 <;>
    simp (disch := omega) [selectPair, PairRegs.Represents, Program.eval, Op.eval,
      extend, new, lift, hxr, hxi, hxd, hyr, hyi, hyd, h]

def zeroTest {n : ℕ} (index : Fin n) : Build n Fin :=
  ⟨n + 2, .step (.const 1)
    (.step (.less (lift index 1) (new (n := n) (extra := 1) 0 (by omega))) (.done _)),
    new (extra := 2) 1 (by omega)⟩

theorem zeroTest_correct {n : ℕ} (index : Fin n) (v : Fin n → ℤ)
    (j : ℕ) (hj : v index = j) :
    (zeroTest index).code.eval v (zeroTest index).result = if j = 0 then 1 else 0 := by
  have hi := index.isLt
  simp (disch := omega) [zeroTest, Program.eval, Op.eval, extend, new, lift, hj]

def coefficient {n m q : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) : Build n PairRegs :=
  let N := ∏ i, d i
  let norm := normalized (p + N.log2 + 1) d a index
  let scaled := pairScaleConstant (Scalar.integer N) norm.result
  let dc := pairConstant scaled.out ⟨(N : ℤ) - q, 0, 1, by decide⟩
  let all := norm.code.append (scaled.code.append dc.code)
  let test := zeroTest (Fin.castLE all.le index)
  norm.append (scaled.append (dc.append (test.append
    (selectPair test.result (dc.result.lift test.code)
      (scaled.result.lift (dc.code.append test.code))))))

theorem coefficient_correct {n m q : ℕ} [NeZero q] (p : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) (hjq : j < q) :
    (coefficient p d a index).result.Represents ((coefficient p d a index).code.eval v)
      (RawNumericCoefficient.coefficient p (Nat.pos_of_ne_zero (NeZero.ne q)) d a (j : ZMod q)) := by
  let N := ∏ i, d i
  let norm := normalized (p + N.log2 + 1) d a index
  let scaled := pairScaleConstant (Scalar.integer N) norm.result
  let dc := pairConstant scaled.out (⟨(N : ℤ) - q, 0, 1, by decide⟩ : Pair)
  let all := norm.code.append (scaled.code.append dc.code)
  let test := zeroTest (Fin.castLE all.le index)
  have hn := normalized_correct (p + N.log2 + 1) d a index v j hj
  have hs := pairScaleConstant_correct (Scalar.integer N) norm.result (norm.code.eval v) _ hn
  have hd := pairConstant_correct scaled.out (⟨(N : ℤ) - q, 0, 1, by decide⟩ : Pair)
    (scaled.code.eval (norm.code.eval v))
  have hj' : all.eval v (Fin.castLE all.le index) = j := by rw [Program.eval_prefix, hj]
  have ht := zeroTest_correct (Fin.castLE all.le index) (all.eval v) j hj'
  have hd' := dc.result.lift_represents test.code
    (dc.code.eval (scaled.code.eval (norm.code.eval v))) _ hd
  have hs' := scaled.result.lift_represents (dc.code.append test.code) (scaled.code.eval (norm.code.eval v)) _ hs
  rw [Program.eval_append] at hs'
  have hsel := selectPair_correct test.result (dc.result.lift test.code)
    (scaled.result.lift (dc.code.append test.code))
    (test.code.eval (dc.code.eval (scaled.code.eval (norm.code.eval v)))) _ _ hd' hs'
  have ht' : test.code.eval (dc.code.eval (scaled.code.eval (norm.code.eval v))) test.result =
      if j = 0 then 1 else 0 := by simpa only [all, Program.eval_append] using ht
  rw [ht'] at hsel
  have hjzero : (j : ZMod q) = 0 ↔ j = 0 := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hjq, ZMod.val_zero] using hv
    · rintro rfl
      exact Nat.cast_zero
  by_cases hz : j = 0
  · simpa only [coefficient, N, norm, scaled, dc, all, test, Build.append,
      Program.eval_append, RawNumericCoefficient.coefficient, (hjzero.mpr hz),
      hz, Nat.cast_zero, ↓reduceIte, Int.one_emod_two] using hsel
  · have hz' : (j : ZMod q) ≠ 0 := mt hjzero.mp hz
    simpa only [coefficient, N, norm, scaled, dc, all, test, Build.append,
      Program.eval_append, RawNumericCoefficient.coefficient, hz', hz,
      ↓reduceIte, Int.zero_emod, zero_ne_one] using hsel

def amplitude {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) : Build n PairRegs :=
  let coeff := coefficient p d a index
  coeff.append (pairScaleConstant (Scalar.constant (1 / (4 * B : ℕ))) coeff.result)

theorem amplitude_correct {n m q : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : ℕ) (hj : v index = j) (hjq : j < q) :
    (amplitude p B d a index).result.Represents ((amplitude p B d a index).code.eval v)
      (RawNumericCoefficient.amplitude p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a (j : ZMod q)) := by
  have hc := coefficient_correct p d a index v j hj hjq
  have hs := pairScaleConstant_correct (Scalar.constant (1 / (4 * B : ℕ)))
    (coefficient p d a index).result ((coefficient p d a index).code.eval v) _ hc
  simpa only [amplitude, Build.append, Program.eval_append, RawNumericCoefficient.amplitude] using hs

/-- Exact rational disk test; it uses a single signed comparison. -/
def outside {n : ℕ} (x : PairRegs n) : Build n Fin :=
  ⟨n + 9,
    .step (.multiply x.re x.re)
      (.step (.multiply (lift x.im 1) (lift x.im 1))
        (.step (.add (new (n := n) (extra := 2) 0 (by omega)) (new (n := n) (extra := 2) 1 (by omega)))
          (.step (.const 9)
            (.step (.multiply (new (n := n) (extra := 4) 3 (by omega)) (new (n := n) (extra := 4) 2 (by omega)))
              (.step (.multiply (lift x.den 5) (lift x.den 5))
                (.step (.const 4)
                  (.step (.multiply (new (n := n) (extra := 7) 6 (by omega)) (new (n := n) (extra := 7) 5 (by omega)))
                    (.step (.less (new (n := n) (extra := 8) 7 (by omega)) (new (n := n) (extra := 8) 4 (by omega)))
                      (.done _))))))))),
    new (extra := 9) 8 (by omega)⟩

theorem outside_correct {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (outside x).code.eval v (outside x).result =
      if 4 * (a.denominator : ℤ) ^ 2 < 9 * (a.re ^ 2 + a.im ^ 2) then 1 else 0 := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  have hr := x.re.isLt
  have hi := x.im.isLt
  have hd := x.den.isLt
  simp (disch := omega) [outside, Program.eval, Op.eval, extend, new, lift,
    hxr, hxi, hxd, pow_two]
  all_goals simp (disch := omega) only [ite_eq_left]

def clip {n : ℕ} (x : PairRegs n) : Build n PairRegs :=
  let test := outside x
  let zero := pairConstant test.out Pair.zero
  test.append (zero.append (selectPair (Fin.castLE zero.code.le test.result)
    zero.result (x.lift (test.code.append zero.code))))

theorem clip_correct {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (clip x).result.Represents ((clip x).code.eval v) (RawNumericCoefficient.clip a) := by
  let test := outside x
  let zero := pairConstant test.out Pair.zero
  have ht := outside_correct x v a hx
  have hz := pairConstant_correct test.out Pair.zero (test.code.eval v)
  have hx' := x.lift_represents (test.code.append zero.code) v a hx
  rw [Program.eval_append] at hx'
  have hs := selectPair_correct (Fin.castLE zero.code.le test.result) zero.result
    (x.lift (test.code.append zero.code)) (zero.code.eval (test.code.eval v)) Pair.zero a hz hx'
  rw [Program.eval_prefix, ht] at hs
  by_cases hc : 9 * (a.re ^ 2 + a.im ^ 2) ≤ 4 * (a.denominator : ℤ) ^ 2
  · have hc' : ¬ 4 * (a.denominator : ℤ) ^ 2 < 9 * (a.re ^ 2 + a.im ^ 2) := by omega
    simpa only [clip, test, zero, Build.append, Program.eval_append,
      RawNumericCoefficient.clip, hc, hc', ↓reduceIte, Int.zero_emod, zero_ne_one] using hs
  · have hc' : 4 * (a.denominator : ℤ) ^ 2 < 9 * (a.re ^ 2 + a.im ^ 2) := by omega
    simpa only [clip, test, zero, Build.append, Program.eval_append,
      RawNumericCoefficient.clip, hc, hc', ↓reduceIte, Int.one_emod_two] using hs

def inside {n : ℕ} (q : ℕ) (index : Fin n) : Build n Fin :=
  ⟨n + 2, .step (.const q)
    (.step (.less (lift index 1) (new (n := n) (extra := 1) 0 (by omega))) (.done _)),
    new (extra := 2) 1 (by omega)⟩

theorem inside_correct {n : ℕ} (q : ℕ) (index : Fin n) (v : Fin n → ℤ)
    (j : ℕ) (hj : v index = j) :
    (inside q index).code.eval v (inside q index).result = if j < q then 1 else 0 := by
  have hi := index.isLt
  simp (disch := omega) [inside, Program.eval, Op.eval, extend, new, lift, hj]

/-- A total circuit: even a padded frequency evaluates a valid modular coefficient
before the final guard replaces its amplitude by zero. -/
def padded {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) : Build n PairRegs :=
  let r := residue q 1 index
  let amp := amplitude p B d a r.result
  let disk := clip amp.result
  let before := r.code.append (amp.code.append disk.code)
  let test := inside q (Fin.castLE before.le index)
  let zero := pairConstant test.out Pair.zero
  r.append (amp.append (disk.append (test.append (zero.append
    (selectPair (Fin.castLE zero.code.le test.result)
      (disk.result.lift (test.code.append zero.code)) zero.result)))))

theorem padded_correct {n m q R : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : Fin R) (hj : v index = j.val) :
    (padded p B d a index).result.Represents ((padded p B d a index).code.eval v)
      (RawNumericCoefficient.padded p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a j) := by
  let r := residue q 1 index
  let amp := amplitude p B d a r.result
  let disk := clip amp.result
  let before := r.code.append (amp.code.append disk.code)
  let test := inside q (Fin.castLE before.le index)
  let zero := pairConstant test.out Pair.zero
  have hr : r.code.eval v r.result = (j.val % q : ℕ) := by
    simpa only [r, one_mul] using residue_correct q 1 index v j.val hj
  have ha := amplitude_correct p B d a r.result (r.code.eval v) (j.val % q) hr
    (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hd := clip_correct amp.result (amp.code.eval (r.code.eval v)) _ ha
  have hj' : before.eval v (Fin.castLE before.le index) = j.val := by rw [Program.eval_prefix, hj]
  have ht := inside_correct q (Fin.castLE before.le index) (before.eval v) j.val hj'
  have hz := pairConstant_correct test.out Pair.zero
    (test.code.eval (disk.code.eval (amp.code.eval (r.code.eval v))))
  have hd' := disk.result.lift_represents (test.code.append zero.code)
    (disk.code.eval (amp.code.eval (r.code.eval v))) _ hd
  rw [Program.eval_append] at hd'
  have hs := selectPair_correct (Fin.castLE zero.code.le test.result)
    (disk.result.lift (test.code.append zero.code)) zero.result
    (zero.code.eval (test.code.eval (disk.code.eval (amp.code.eval (r.code.eval v))))) _ Pair.zero hd' hz
  rw [Program.eval_prefix] at hs
  have ht' : test.code.eval (disk.code.eval (amp.code.eval (r.code.eval v))) test.result =
      if j.val < q then 1 else 0 := by simpa only [before, Program.eval_append] using ht
  rw [ht'] at hs
  by_cases hvalid : j.val < q
  · simpa only [padded, r, amp, disk, before, test, zero, Build.append, Program.eval_append,
      RawNumericCoefficient.padded, hvalid, ↓reduceIte, Int.one_emod_two,
      Nat.mod_eq_of_lt hvalid] using hs
  · simpa only [padded, r, amp, disk, before, test, zero, Build.append, Program.eval_append,
      RawNumericCoefficient.padded, hvalid, ↓reduceIte, Int.zero_emod, zero_ne_one] using hs

end PESS.RawCoefficientProgram
