module

public import PESS.RawNumericProgram

@[expose] public section

namespace PESS.RawNumericProgram

open RawProgram RawNumeric

def pairScaleConstant {n : ℕ} (r : Scalar) (x : PairRegs n) : Build n PairRegs :=
  let c := scalarConstant n r
  c.append (pairScale c.result (x.lift c.code))

theorem pairScaleConstant_correct {n : ℕ} (r : Scalar) (x : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hx : x.Represents v a) :
    (pairScaleConstant r x).result.Represents ((pairScaleConstant r x).code.eval v) (Pair.scale r a) := by
  have h := pairScale_correct (scalarConstant n r).result (x.lift (scalarConstant n r).code)
    ((scalarConstant n r).code.eval v) r a (scalarConstant_correct n r v)
    (x.lift_represents _ v a hx)
  simpa only [pairScaleConstant, Build.append, Program.eval_append] using h

theorem pairScaleConstant_steps {n : ℕ} (r : Scalar) (x : PairRegs n) :
    (pairScaleConstant r x).code.steps = 5 := rfl

def exponential {n : ℕ} (x : PairRegs n) : ℕ → Build n PairRegs
  | 0 => pairConstant n Pair.zero
  | k + 1 =>
      let prev := exponential x k
      let power := pairPower (x.lift prev.code) k
      let term := power.append (pairScaleConstant
        ((Scalar.integer 1).divideNat k.factorial (Nat.factorial_pos k)) power.result)
      prev.append (term.append (pairAdd (prev.result.lift term.code) term.result))

theorem exponential_correct {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hx : x.Represents v a) (k : ℕ) :
    (exponential x k).result.Represents ((exponential x k).code.eval v) (RawNumeric.exponential a k) := by
  induction k with
  | zero => exact pairConstant_correct _ _ _
  | succ k ih =>
      let prev := exponential x k
      let power := pairPower (x.lift prev.code) k
      let coeff := (Scalar.integer 1).divideNat k.factorial (Nat.factorial_pos k)
      let term := power.append (pairScaleConstant coeff power.result)
      have hprev : prev.result.Represents (prev.code.eval v) (RawNumeric.exponential a k) := ih
      have hx' := x.lift_represents prev.code v a hx
      have hp : power.result.Represents (power.code.eval (prev.code.eval v)) (a.power k) :=
        pairPower_correct _ _ a hx' k
      have ht : term.result.Represents (term.code.eval (prev.code.eval v)) (Pair.scale coeff (a.power k)) := by
        simpa only [term, Build.append, Program.eval_append] using
          pairScaleConstant_correct coeff power.result (power.code.eval (prev.code.eval v)) (a.power k) hp
      have ho := prev.result.lift_represents term.code (prev.code.eval v) (RawNumeric.exponential a k) hprev
      have hs := pairAdd_correct (prev.result.lift term.code) term.result (term.code.eval (prev.code.eval v))
        (RawNumeric.exponential a k) (Pair.scale coeff (a.power k)) ho ht
      simpa only [exponential, prev, power, term, coeff, Build.append, Program.eval_append,
        RawNumeric.exponential] using hs

theorem exponential_steps {n : ℕ} (x : PairRegs n) (k : ℕ) :
    (exponential x k).code.steps ≤ 20 * (k + 1) ^ 2 := by
  induction k with
  | zero => change 3 ≤ 20 * (0 + 1) ^ 2; norm_num
  | succ k ih =>
      simp only [exponential, Build.append, Program.steps_append, pairPower_steps,
        pairScaleConstant_steps, pairAdd, Program.steps]
      nlinarith

/-- Public constants are compiled as literal integer registers; `residue`
remains a genuine input register throughout the graph. -/
def characterInput {n : ℕ} (p q : ℕ) (residue : Fin n) : Build n PairRegs :=
  ⟨n + 4,
    .step (.const 0)
      (.step (.const (NumericSeries.piApprox (p + 64)).num)
        (.step (.multiply (new (n := n) (extra := 2) 1 (by omega)) (lift residue 2))
          (.step (.const ((NumericSeries.piApprox (p + 64)).den * (16 * q))) (.done _)))),
    ⟨new 0 (by omega), new 2 (by omega), new 3 (by omega)⟩⟩

theorem characterInput_correct {n : ℕ} (p q : ℕ) (hq : 0 < q) (residue : Fin n)
    (v : Fin n → ℤ) (r : ℕ) (hr : v residue = r) :
    (characterInput p q residue).result.Represents ((characterInput p q residue).code.eval v)
      (RawNumeric.characterInput p q r hq) := by
  have hb := residue.isLt
  simp (disch := omega) [characterInput, PairRegs.Represents, Program.eval, Op.eval, extend,
    new, lift, hr, RawNumeric.characterInput]

def character {n : ℕ} (p q : ℕ) (residue : Fin n) : Build n PairRegs :=
  let input := characterInput p q residue
  let exp := exponential input.result (p + 64)
  input.append (exp.append (pairPower exp.result 32))

theorem character_correct {n : ℕ} (p q : ℕ) (hq : 0 < q) (residue : Fin n)
    (v : Fin n → ℤ) (r : ℕ) (hr : v residue = r) :
    (character p q residue).result.Represents ((character p q residue).code.eval v)
      (RawNumeric.character p q r hq) := by
  let input := characterInput p q residue
  let exp := exponential input.result (p + 64)
  have hi := characterInput_correct p q hq residue v r hr
  have he := exponential_correct input.result (input.code.eval v) (RawNumeric.characterInput p q r hq) hi (p + 64)
  have hp := pairPower_correct exp.result (exp.code.eval (input.code.eval v))
    (RawNumeric.exponential (RawNumeric.characterInput p q r hq) (p + 64)) he 32
  simpa only [character, input, exp, Build.append, Program.eval_append, RawNumeric.character] using hp

theorem character_steps {n : ℕ} (p q : ℕ) (residue : Fin n) :
    (character p q residue).code.steps ≤ 300 * (p + 65) ^ 2 := by
  have he := exponential_steps (characterInput p q residue).result (p + 64)
  simp only [character, Build.append, Program.steps_append, pairPower_steps]
  rw [show (characterInput p q residue).code.steps = 4 from rfl]
  rw [show p + 64 + 1 = p + 65 by omega] at he
  have hs0 : 0 < (p + 65) ^ 2 := by positivity
  have hs : 1 ≤ (p + 65) ^ 2 := by omega
  omega

end PESS.RawNumericProgram
