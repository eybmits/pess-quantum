import PESS.TableWordProgram
import PESS.HybridClassicalExecution

/-! Classical reevaluation after measuring an address uses one stored word
per register. Each instruction reads operands from the current array and
copies its old cells into the enlarged array before storing one result. -/
namespace PESS.QRACMMeasuredRegisters
open TableWordProgram ClassicalCoordinates
noncomputable section

def reads {w n : ℕ} : Op w n → List Operation
  | .read _ _ => [.read,.compare,.read]
  | .arithmetic op =>
    match op with
    | .const _ => [.read]
    | .select _ _ _ => [.read,.read,.read,.compare]
    | .copy _ => [.read]
    | .bitnot _ => [.read,.subtract]
    | .add _ _ => [.read,.read,.add]
    | .subtract _ _ => [.read,.read,.subtract]
    | .multiply _ _ => [.read,.read,.multiply]
    | .divide _ _ => [.read,.read,.divide]
    | .remainder _ _ => [.read,.read,.remainder]
    | .less _ _ | .equal _ _ => [.read,.read,.compare]

theorem reads_length {w n : ℕ} (a : Op w n) : (reads a).length≤4 := by
  cases a with
  | read _ _ => exact Nat.le_succ 3
  | arithmetic op => cases op <;> simp [reads]

def view {w n : ℕ} (v : Vector (BitVec w) n) (i : Fin n) : BitVec w := v[i.val]

def step {w n : ℕ} (a : Op w n) (v : Vector (BitVec w) n) : Run (Vector (BitVec w) (n+1)) :=
  let x := a.eval (view v)
  ⟨Vector.ofFn (Fin.snoc (view v) x),reads a ++ (List.replicate n [.read,.write]).flatten ++ [.write]⟩

theorem step_value {w n : ℕ} (a : Op w n) (v : Vector (BitVec w) n) :
    view (step a v).value=Fin.snoc (view v) (a.eval (view v)) := by
  funext i; simp [view,step]

theorem step_cost {w n : ℕ} (a : Op w n) (v : Vector (BitVec w) n) : (step a v).cost≤2*n+5 := by
  have H := reads_length a
  simp [Run.cost,step,List.length_flatten]
  omega

def evaluate {w : ℕ} : {n m : ℕ} → Program w n m → Vector (BitVec w) n → Run (Vector (BitVec w) m)
  | _,_,.done _,v => ⟨v,[]⟩
  | _,_,.step a tail,v =>
    let next := step a v
    let final := evaluate tail next.value
    ⟨final.value,next.trace++final.trace⟩

theorem value {w n m : ℕ} (p : Program w n m) (v : Vector (BitVec w) n) :
    view (evaluate p v).value=p.eval (view v) := by
  induction p with
  | done => rfl
  | step a tail ih =>
    change view (evaluate tail (step a v).value).value=_
    rw [ih,step_value]; rfl

theorem cost {w n m : ℕ} (p : Program w n m) (v : Vector (BitVec w) n) :
    (evaluate p v).cost≤(2*m+5)*p.steps := by
  induction p with
  | done => simp [evaluate,Run.cost,Program.steps]
  | @step n m a tail ih =>
    have H := step_cost a v
    have le := tail.le
    have C := ih (step a v).value
    change ((step a v).trace++(evaluate tail (step a v).value).trace).length≤_
    rw [List.length_append,Program.steps,Nat.mul_succ]
    unfold Run.cost at H C; omega

/-- Count the live old and new word registers during persistent copies. -/
def peak {w : ℕ} : {n m : ℕ} → Program w n m → ℕ
  | n,_,.done _ => n
  | n,_,.step _ tail => max (n+(n+1)+4) (peak tail)

theorem peak_bound {w n m : ℕ} (p : Program w n m) : peak p≤2*m+4 := by
  induction p with
  | done => simp only [peak]; omega
  | step a tail ih => have h:=tail.le; exact max_le (by omega) ih
end
end PESS.QRACMMeasuredRegisters
