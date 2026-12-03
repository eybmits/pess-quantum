module

public import PESS.RawProgram
public import PESS.RawNumericAngles

@[expose] public section

namespace PESS.RawNumericProgram

open RawProgram RawNumeric

set_option maxHeartbeats 2000000

theorem val_lt_plus {n : ℕ} (i : Fin n) (k : ℕ) : i.val < n + k := by have := i.isLt; omega
theorem val_le_plus {n : ℕ} (i : Fin n) (k : ℕ) : i.val ≤ n + k := by have := i.isLt; omega

structure ScalarRegs (n : ℕ) where
  num : Fin n
  den : Fin n

structure PairRegs (n : ℕ) where
  re : Fin n
  im : Fin n
  den : Fin n

def ScalarRegs.map {n m : ℕ} (f : Fin n → Fin m) (x : ScalarRegs n) : ScalarRegs m :=
  ⟨f x.num, f x.den⟩

def PairRegs.map {n m : ℕ} (f : Fin n → Fin m) (x : PairRegs n) : PairRegs m :=
  ⟨f x.re, f x.im, f x.den⟩

def ScalarRegs.lift {n m : ℕ} (x : ScalarRegs n) (p : Program n m) : ScalarRegs m :=
  x.map (Fin.castLE p.le)

def PairRegs.lift {n m : ℕ} (x : PairRegs n) (p : Program n m) : PairRegs m :=
  x.map (Fin.castLE p.le)

def ScalarRegs.Represents {n : ℕ} (x : ScalarRegs n) (v : Fin n → ℤ) (a : Scalar) : Prop :=
  v x.num = a.numerator ∧ v x.den = a.denominator

def PairRegs.Represents {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ) (a : Pair) : Prop :=
  v x.re = a.re ∧ v x.im = a.im ∧ v x.den = a.denominator

theorem ScalarRegs.lift_represents {n m : ℕ} (x : ScalarRegs n) (p : Program n m)
    (v : Fin n → ℤ) (a : Scalar) (h : x.Represents v a) :
    (x.lift p).Represents (p.eval v) a := by
  simpa only [Represents, lift, map, Program.eval_prefix] using h

theorem PairRegs.lift_represents {n m : ℕ} (x : PairRegs n) (p : Program n m)
    (v : Fin n → ℤ) (a : Pair) (h : x.Represents v a) :
    (x.lift p).Represents (p.eval v) a := by
  simpa only [Represents, lift, map, Program.eval_prefix] using h

def scalarConstant (n : ℕ) (x : Scalar) : Build n ScalarRegs :=
  ⟨n + 2, .step (.const x.numerator) (.step (.const x.denominator) (.done _)),
    ⟨new 0 (by omega), new 1 (by omega)⟩⟩

theorem scalarConstant_correct (n : ℕ) (x : Scalar) (v : Fin n → ℤ) :
    (scalarConstant n x).result.Represents ((scalarConstant n x).code.eval v) x := by
  simp (disch := omega) [scalarConstant, ScalarRegs.Represents, Program.eval, Op.eval, extend, new]

def pairConstant (n : ℕ) (x : Pair) : Build n PairRegs :=
  ⟨n + 3, .step (.const x.re) (.step (.const x.im) (.step (.const x.denominator) (.done _))),
    ⟨new 0 (by omega), new 1 (by omega), new 2 (by omega)⟩⟩

theorem pairConstant_correct (n : ℕ) (x : Pair) (v : Fin n → ℤ) :
    (pairConstant n x).result.Represents ((pairConstant n x).code.eval v) x := by
  simp (disch := omega) [pairConstant, PairRegs.Represents, Program.eval, Op.eval, extend, new]

def scalarAdd {n : ℕ} (x y : ScalarRegs n) : Build n ScalarRegs :=
  ⟨n + 4,
    .step (.multiply x.num y.den)
      (.step (.multiply (lift y.num 1) (lift x.den 1))
        (.step (.add (new (n := n) (extra := 2) 0 (by omega)) (new (n := n) (extra := 2) 1 (by omega)))
          (.step (.multiply (lift x.den 3) (lift y.den 3)) (.done _)))),
    ⟨new 2 (by omega), new 3 (by omega)⟩⟩

theorem scalarAdd_correct {n : ℕ} (x y : ScalarRegs n) (v : Fin n → ℤ) (a b : Scalar)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (scalarAdd x y).result.Represents ((scalarAdd x y).code.eval v) (a.add b) := by
  rcases hx with ⟨hxn, hxd⟩
  rcases hy with ⟨hyn, hyd⟩
  have hbound0 := x.num.isLt
  have hbound1 := x.den.isLt
  have hbound2 := y.num.isLt
  have hbound3 := y.den.isLt
  simp (disch := omega) [scalarAdd, ScalarRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxn, hxd, hyn, hyd, Scalar.add]
  all_goals simp (disch := omega) only [ite_eq_left]

def scalarNeg {n : ℕ} (x : ScalarRegs n) : Build n ScalarRegs :=
  ⟨n + 2, .step (.const 0) (.step (.subtract (new (n := n) 0 (by omega)) (lift x.num 1)) (.done _)),
    ⟨new 1 (by omega), lift x.den 2⟩⟩

theorem scalarNeg_correct {n : ℕ} (x : ScalarRegs n) (v : Fin n → ℤ) (a : Scalar)
    (hx : x.Represents v a) :
    (scalarNeg x).result.Represents ((scalarNeg x).code.eval v) a.neg := by
  rcases hx with ⟨hxn, hxd⟩
  simp (disch := omega) [scalarNeg, ScalarRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxn, hxd, Scalar.neg]

def scalarMul {n : ℕ} (x y : ScalarRegs n) : Build n ScalarRegs :=
  ⟨n + 2, .step (.multiply x.num y.num) (.step (.multiply (lift x.den 1) (lift y.den 1)) (.done _)),
    ⟨new 0 (by omega), new 1 (by omega)⟩⟩

theorem scalarMul_correct {n : ℕ} (x y : ScalarRegs n) (v : Fin n → ℤ) (a b : Scalar)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (scalarMul x y).result.Represents ((scalarMul x y).code.eval v) (a.mul b) := by
  rcases hx with ⟨hxn, hxd⟩
  rcases hy with ⟨hyn, hyd⟩
  simp (disch := omega) [scalarMul, ScalarRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxn, hxd, hyn, hyd, Scalar.mul]

def scalarDivideNat {n : ℕ} (x : ScalarRegs n) (D : ℕ) : Build n ScalarRegs :=
  ⟨n + 2, .step (.const D) (.step (.multiply (lift x.den 1) (new (n := n) 0 (by omega))) (.done _)),
    ⟨lift x.num 2, new 1 (by omega)⟩⟩

theorem scalarDivideNat_correct {n : ℕ} (x : ScalarRegs n) (v : Fin n → ℤ) (a : Scalar)
    (hx : x.Represents v a) (D : ℕ) (hD : 0 < D) :
    (scalarDivideNat x D).result.Represents ((scalarDivideNat x D).code.eval v) (a.divideNat D hD) := by
  rcases hx with ⟨hxn, hxd⟩
  simp (disch := omega) [scalarDivideNat, ScalarRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxn, hxd, Scalar.divideNat]

def pairMul {n : ℕ} (x y : PairRegs n) : Build n PairRegs :=
  ⟨n + 7,
    .step (.multiply x.re y.re)
      (.step (.multiply (lift x.im 1) (lift y.im 1))
        (.step (.multiply (lift x.re 2) (lift y.im 2))
          (.step (.multiply (lift x.im 3) (lift y.re 3))
            (.step (.subtract (new (n := n) (extra := 4) 0 (by omega)) (new (n := n) (extra := 4) 1 (by omega)))
              (.step (.add (new (n := n) (extra := 5) 2 (by omega)) (new (n := n) (extra := 5) 3 (by omega)))
                (.step (.multiply (lift x.den 6) (lift y.den 6)) (.done _))))))),
    ⟨new 4 (by omega), new 5 (by omega), new 6 (by omega)⟩⟩

theorem pairMul_correct {n : ℕ} (x y : PairRegs n) (v : Fin n → ℤ) (a b : Pair)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (pairMul x y).result.Represents ((pairMul x y).code.eval v) (a.mul b) := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  rcases hy with ⟨hyr, hyi, hyd⟩
  have hbound0 := x.re.isLt
  have hbound1 := x.im.isLt
  have hbound2 := x.den.isLt
  have hbound3 := y.re.isLt
  have hbound4 := y.im.isLt
  have hbound5 := y.den.isLt
  simp (disch := omega) [pairMul, PairRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxr, hxi, hxd, hyr, hyi, hyd, Pair.mul]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp (disch := omega)
  omega

def pairAdd {n : ℕ} (x y : PairRegs n) : Build n PairRegs :=
  ⟨n + 7,
    .step (.multiply x.re y.den)
      (.step (.multiply (lift y.re 1) (lift x.den 1))
        (.step (.add (new (n := n) (extra := 2) 0 (by omega)) (new (n := n) (extra := 2) 1 (by omega)))
          (.step (.multiply (lift x.im 3) (lift y.den 3))
            (.step (.multiply (lift y.im 4) (lift x.den 4))
              (.step (.add (new (n := n) (extra := 5) 3 (by omega)) (new (n := n) (extra := 5) 4 (by omega)))
                (.step (.multiply (lift x.den 6) (lift y.den 6)) (.done _))))))),
    ⟨new 2 (by omega), new 5 (by omega), new 6 (by omega)⟩⟩

theorem pairAdd_correct {n : ℕ} (x y : PairRegs n) (v : Fin n → ℤ) (a b : Pair)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (pairAdd x y).result.Represents ((pairAdd x y).code.eval v) (a.add b) := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  rcases hy with ⟨hyr, hyi, hyd⟩
  have hbound0 := x.re.isLt
  have hbound1 := x.im.isLt
  have hbound2 := x.den.isLt
  have hbound3 := y.re.isLt
  have hbound4 := y.im.isLt
  have hbound5 := y.den.isLt
  simp (disch := omega) [pairAdd, PairRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxr, hxi, hxd, hyr, hyi, hyd, Pair.add]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp (disch := omega)

def pairScale {n : ℕ} (s : ScalarRegs n) (x : PairRegs n) : Build n PairRegs :=
  ⟨n + 3,
    .step (.multiply s.num x.re)
      (.step (.multiply (lift s.num 1) (lift x.im 1))
        (.step (.multiply (lift s.den 2) (lift x.den 2)) (.done _))),
    ⟨new 0 (by omega), new 1 (by omega), new 2 (by omega)⟩⟩

theorem pairScale_correct {n : ℕ} (s : ScalarRegs n) (x : PairRegs n) (v : Fin n → ℤ) (r : Scalar) (a : Pair)
    (hs : s.Represents v r) (hx : x.Represents v a) :
    (pairScale s x).result.Represents ((pairScale s x).code.eval v) (Pair.scale r a) := by
  rcases hs with ⟨hsn, hsd⟩
  rcases hx with ⟨hxr, hxi, hxd⟩
  simp (disch := omega) [pairScale, PairRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hsn, hsd, hxr, hxi, hxd, Pair.scale]

def pairRounded {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n PairRegs :=
  ⟨n + 5,
    .step (.const ((2 : ℤ) ^ p))
      (.step (.multiply (lift x.re 1) (new (n := n) 0 (by omega)))
        (.step (.divide (new (n := n) (extra := 2) 1 (by omega)) (lift x.den 2))
          (.step (.multiply (lift x.im 3) (new (n := n) (extra := 3) 0 (by omega)))
            (.step (.divide (new (n := n) (extra := 4) 3 (by omega)) (lift x.den 4)) (.done _))))),
    ⟨new 2 (by omega), new 4 (by omega), new 0 (by omega)⟩⟩

theorem pairRounded_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hx : x.Represents v a) :
    (pairRounded p x).result.Represents ((pairRounded p x).code.eval v) (a.rounded p) := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  have hbound0 := x.re.isLt
  have hbound1 := x.im.isLt
  have hbound2 := x.den.isLt
  simp (disch := omega) [pairRounded, PairRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hxr, hxi, hxd, Pair.rounded, roundedNumerator]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp (disch := omega)

def scalarPower {n : ℕ} (x : ScalarRegs n) : ℕ → Build n ScalarRegs
  | 0 => scalarConstant n (Scalar.integer 1)
  | k + 1 =>
      let first := scalarPower x k
      first.append (scalarMul first.result (x.lift first.code))

theorem scalarPower_correct {n : ℕ} (x : ScalarRegs n) (v : Fin n → ℤ) (a : Scalar)
    (hx : x.Represents v a) (k : ℕ) :
    (scalarPower x k).result.Represents ((scalarPower x k).code.eval v) (a.power k) := by
  induction k with
  | zero => exact scalarConstant_correct _ _ _
  | succ k ih =>
      have h := scalarMul_correct (scalarPower x k).result (x.lift (scalarPower x k).code)
        ((scalarPower x k).code.eval v) (a.power k) a ih (x.lift_represents _ v a hx)
      simpa only [scalarPower, Build.append, Program.eval_append, Scalar.power] using h

theorem scalarPower_steps {n : ℕ} (x : ScalarRegs n) (k : ℕ) :
    (scalarPower x k).code.steps = 2 + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [scalarPower, Build.append, Program.steps_append, scalarMul, Program.steps, ih]
      omega

def pairPower {n : ℕ} (x : PairRegs n) : ℕ → Build n PairRegs
  | 0 => pairConstant n Pair.one
  | k + 1 =>
      let first := pairPower x k
      first.append (pairMul first.result (x.lift first.code))

theorem pairPower_correct {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hx : x.Represents v a) (k : ℕ) :
    (pairPower x k).result.Represents ((pairPower x k).code.eval v) (a.power k) := by
  induction k with
  | zero => exact pairConstant_correct _ _ _
  | succ k ih =>
      have h := pairMul_correct (pairPower x k).result (x.lift (pairPower x k).code)
        ((pairPower x k).code.eval v) (a.power k) a ih (x.lift_represents _ v a hx)
      simpa only [pairPower, Build.append, Program.eval_append, Pair.power] using h

theorem pairPower_steps {n : ℕ} (x : PairRegs n) (k : ℕ) :
    (pairPower x k).code.steps = 3 + 7 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [pairPower, Build.append, Program.steps_append, pairMul, Program.steps, ih]
      omega

end PESS.RawNumericProgram
