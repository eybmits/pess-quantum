import Analysis.FiniteAbelianArithmetic
import Analysis.FiniteAbelianNumericSource

/-! The arithmetic expression emitted for the given list data has the same
coefficient as the numerical rotation word, uniformly in the input digits. -/
namespace PESS.FiniteAbelianCompiledCoefficient
open scoped BigOperators
open FiniteAbelianArithmetic FiniteAbelianCoefficients RawNumeric
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k m : ℕ}

def product (p : ℕ) : List (Expr k) → Expr k
  | [] => .literal Pair.one
  | x::xs => .binary (.times p) x (product p xs)

def sum : List (Expr k) → Expr k
  | [] => .literal Pair.zero
  | x::xs => .binary .plus x (sum xs)

theorem product_value (p : ℕ) (xs : List (Expr k)) (s : Fin k → ℕ) :
    (Expr.eval s (product p xs)).value = NumericCoefficient.product p (xs.map (fun x => (Expr.eval s x).value)) := by
  induction xs with
  | nil => exact Pair.value_one
  | cons x xs ih => simp [product,Expr.eval,Op.eval,NumericCoefficient.product,ih,RationalComplex.mulRounded]

theorem sum_value (xs : List (Expr k)) (s : Fin k → ℕ) :
    (Expr.eval s (sum xs)).value = RationalComplex.sum (xs.map (fun x => (Expr.eval s x).value)) := by
  induction xs with
  | nil => exact Pair.value_zero
  | cons x xs ih => simp [sum,Expr.eval,Op.eval,RationalComplex.sum,ih]

variable (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def roots (p : ℕ) (x : Group q) : Expr k :=
  let t := p+2*k+1
  product t (List.ofFn fun i => Expr.root t (q i) (x i).val (NeZero.pos _) i)

theorem roots_value (p : ℕ) (x s : Group q) :
    (Expr.eval (fun i => (s i).val) (roots q p x)).value = rootProduct q p s x := by
  rw [roots,rootProduct,product_value,List.map_ofFn]
  congr 2
  funext i
  simp [Expr.eval,RawNumeric.character_value,ZMod.val_mul,Nat.mul_comm]

def average (p : ℕ) (i : Fin m) : Expr k :=
  .scale (Scalar.constant (mkRat 1 (d i))) (sum (List.ofFn fun j => roots q p (a i j)))

theorem average_value (p : ℕ) (s : Group q) (i : Fin m) :
    (Expr.eval (fun j => (s j).val) (average q d a p i)).value = mean q d a p s i := by
  simp only [average,Expr.eval,Pair.value_scale,Scalar.value_constant,sum_value,List.map_ofFn,Function.comp_def,roots_value]
  rfl

def normalizedCode (p : ℕ) : Expr k :=
  let t := p+2*m+1
  product t (List.ofFn fun i => average q d a t i)

theorem normalized_value (p : ℕ) (s : Group q) :
    (Expr.eval (fun j => (s j).val) (normalizedCode q d a p)).value = normalized q d a p s := by
  simp only [normalizedCode,product_value,List.map_ofFn,Function.comp_def,average_value,normalized]

/-- Both branches are computed from public list data. Selection of the
DC term uses the zero test on the input frequency. -/
def branch (p : ℕ) (dc : Bool) : Expr k :=
  let M := (List.ofFn d).prod
  if dc then .literal ⟨(M:ℤ)-(List.ofFn q).prod,0,1,by decide⟩
  else .scale (Scalar.integer M) (normalizedCode q d a (p+M.log2+1))

theorem branch_value (p : ℕ) (s : Group q) :
    (Expr.eval (fun i => (s i).val) (branch q d a p (decide (s=0)))).value =
      FiniteAbelianCoefficients.coefficient q d a p s := by
  by_cases h : s=0
  · simp only [branch,h,decide_true,ite_true,Expr.eval,FiniteAbelianCoefficients.coefficient]
    change (((((List.ofFn d).prod : ℤ) - (List.ofFn q).prod : ℤ) : ℚ)/1, (0:ℚ)/1) =
      (((List.ofFn d).prod:ℚ)-(List.ofFn q).prod,0)
    simp only [Int.cast_sub,Int.cast_natCast,div_one]
  · rw [show decide (s=0)=false from decide_eq_false h]
    simp only [branch,Bool.false_eq_true,ite_false,Expr.eval,Pair.value_scale,Scalar.value_integer,
      normalized_value,FiniteAbelianCoefficients.coefficient,ite_eq_right h]
    rfl

theorem product_steps (p : ℕ) (xs : List (Expr k)) :
    (product p xs).steps = (xs.map Expr.steps).sum+12*xs.length+3 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [product,Expr.steps,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

theorem sum_steps (xs : List (Expr k)) :
    (sum xs).steps = (xs.map Expr.steps).sum+12*xs.length+3 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sum,Expr.steps,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

def rootCost (p : ℕ) := k*(16+300*(p+2*k+1+65)^2)+3

theorem roots_steps (p : ℕ) (x : Group q) : (roots q p x).steps = rootCost (k:=k) p := by
  simp [roots,product_steps,List.sum_ofFn,Expr.steps,rootCost]
  ring

noncomputable def work (p : ℕ) :=
  let t := p+(List.ofFn d).prod.log2+1+2*m+1
  8+20*m+(List.ofFn d).sum*(rootCost (k:=k) t+12)

theorem program_steps (p : ℕ) (dc : Bool) {n : ℕ} (ix : Fin k → Fin n) :
    ((branch q d a p dc).compile ix).code.steps ≤ work (k:=k) d p := by
  apply (Expr.steps_bound _ _).trans
  cases dc
  · simp [branch,Expr.steps,normalizedCode,product_steps,List.sum_ofFn,average,sum_steps,roots_steps,work,
      Function.comp_def,Finset.sum_add_distrib,Finset.sum_mul]
    ring_nf
    rw [Finset.sum_add_distrib]
    simp only [mul_comm (rootCost _),Nat.add_assoc,le_refl]
  · simp [branch,Expr.steps,work]
    omega

end PESS.FiniteAbelianCompiledCoefficient
