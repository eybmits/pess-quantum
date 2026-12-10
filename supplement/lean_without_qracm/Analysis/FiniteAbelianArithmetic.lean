import Analysis.FiniteAbelianCoefficients
import PESS.CoefficientProgramSafe
import PESS.RawCoefficientCost

/-! Compile product-group coefficient arithmetic into an integer register
program. Every character uses its input frequency as an actual register. -/
namespace PESS.FiniteAbelianArithmetic
open RawProgram RawNumeric RawNumericProgram CoefficientSafeTrace NumericSafeTrace
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

inductive Op where
  | plus
  | times (precision : ℕ)

def Op.eval : Op → Pair → Pair → Pair
  | .plus,x,y => x.add y
  | .times p,x,y => (x.mul y).rounded p

def Op.compile {n : ℕ} : Op → PairRegs n → PairRegs n → Build n PairRegs
  | .plus,x,y => pairAdd x y
  | .times p,x,y => pairMulRounded p x y

theorem Op.correct {n : ℕ} (o : Op) (x y : PairRegs n) (v : Fin n → ℤ) (a b : Pair)
    (hx : x.Represents v a) (hy : y.Represents v b) :
    (o.compile x y).result.Represents ((o.compile x y).code.eval v) (o.eval a b) := by
  cases o with
  | plus => exact pairAdd_correct _ _ _ _ _ hx hy
  | times p => exact pairMulRounded_correct _ _ _ _ _ _ hx hy

inductive Expr (k : ℕ) where
  | literal (z : Pair)
  | root (precision modulus weight : ℕ) (positive : 0<modulus) (digit : Fin k)
  | scale (c : Scalar) (x : Expr k)
  | binary (op : Op) (x y : Expr k)

namespace Expr
variable {k n : ℕ}

def eval (s : Fin k → ℕ) : Expr k → Pair
  | .literal z => z
  | .root p q a h i => RawNumeric.character p q (a*s i%q) h
  | .scale c x => Pair.scale c (eval s x)
  | .binary op x y => op.eval (eval s x) (eval s y)

def compile : (e : Expr k) → {n : ℕ} → (Fin k → Fin n) → Build n PairRegs
  | .literal z,n,_ => pairConstant n z
  | .root p q a _ i,_,indices =>
    let r := RawCoefficientProgram.residue q a (indices i)
    r.append (RawNumericProgram.character p q r.result)
  | .scale c x,_,indices =>
    let first := compile x indices
    first.append (pairScaleConstant c first.result)
  | .binary op x y,_,indices =>
    let left := compile x indices
    let right := compile y (fun i => Fin.castLE left.code.le (indices i))
    left.append (right.append (op.compile (left.result.lift right.code) right.result))

theorem correct (e : Expr k) (indices : Fin k → Fin n) (v : Fin n → ℤ) (s : Fin k → ℕ)
    (inputs : ∀ i,v (indices i)=s i) :
    (e.compile indices).result.Represents ((e.compile indices).code.eval v) (eval s e) := by
  induction e generalizing n with
  | literal a => exact pairConstant_correct ..
  | root p q a h i =>
    let r := RawCoefficientProgram.residue q a (indices i)
    have proof := character_correct p q h r.result (r.code.eval v) (a*s i%q)
      (RawCoefficientProgram.residue_correct q a (indices i) v (s i) (inputs i))
    simpa only [compile,Build.append,Program.eval_append,eval,r] using proof
  | scale c x ih =>
    let a := compile x indices
    have proof := pairScaleConstant_correct c a.result (a.code.eval v) (eval s x) (ih indices v inputs)
    simpa only [compile,Build.append,Program.eval_append,eval,a] using proof
  | binary op x y ihx ihy =>
    let a := compile x indices
    let js := fun i => Fin.castLE a.code.le (indices i)
    let b := compile y js
    have hi (i : Fin k) : a.code.eval v (js i)=s i := (a.code.eval_prefix v (indices i)).trans (inputs i)
    have hx := a.result.lift_represents b.code (a.code.eval v) (eval s x) (ihx indices v inputs)
    have hy := ihy js (a.code.eval v) hi
    have proof := op.correct (a.result.lift b.code) b.result (b.code.eval (a.code.eval v)) (eval s x) (eval s y) hx hy
    simpa only [compile,Build.append,Program.eval_append,eval,a,b,js] using proof

/-- A structural bound on the number of literal integer instructions. -/
def steps : Expr k → ℕ
  | .literal _ => 3
  | .root p _ _ _ _ => 4+300*(p+65)^2
  | .scale _ x => steps x+5
  | .binary _ x y => steps x+steps y+12

theorem steps_bound (e : Expr k) (indices : Fin k → Fin n) :
    (e.compile indices).code.steps ≤ e.steps := by
  induction e generalizing n with
  | literal => exact le_rfl
  | root p q a h i =>
    let r := RawCoefficientProgram.residue q a (indices i)
    simp only [compile,Build.append,Program.steps_append,steps,show (RawCoefficientProgram.residue q a (indices i)).code.steps=4 from rfl]
    exact Nat.add_le_add_left (character_steps p q r.result) 4
  | scale c x ih =>
    simp only [compile,Build.append,Program.steps_append,pairScaleConstant_steps,steps]
    exact Nat.add_le_add_right (ih _) _
  | binary op x y ihx ihy =>
    let a := compile x indices
    let b := compile y (fun i => Fin.castLE a.code.le (indices i))
    have cap : (op.compile (a.result.lift b.code) b.result).code.steps≤12 := by
      cases op with
      | plus => exact (by decide : 7≤12)
      | times p => exact le_of_eq (pairMulRounded_steps ..)
    have hx := ihx indices
    have hy := ihy (fun i => Fin.castLE a.code.le (indices i))
    simp only [compile,Build.append,Program.steps_append,steps]
    dsimp only [a,b] at cap hy
    omega

end Expr
end PESS.FiniteAbelianArithmetic
