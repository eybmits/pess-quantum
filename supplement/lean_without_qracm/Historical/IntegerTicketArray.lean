import Historical.IntegerFairProgram

/-! A linear construction of the tape exposed to the ordinary decoders.
Every reached rank conses one element, then a single reversal and array
materialization provide indexed constant-word reads. -/
namespace PESS.IntegerTicketArray
open IntegerFairProgram
variable {A : Type} {d : ℕ}

def collect (m : ℕ) (pos : 0<m) (finish : List (Fin m) → Program A d) :
    (k : ℕ) → List (Fin m) → Program A (d+k)
  | 0,acc => finish acc.reverse
  | k+1,acc => .rank m pos fun x => collect m pos finish k (x::acc)

theorem collect_eq (m : ℕ) (pos : 0<m) (finish : List (Fin m) → Program A d)
    (k : ℕ) (acc : List (Fin m)) :
    collect m pos finish k acc = vector m pos k (fun v => finish (acc.reverse++List.ofFn v)) := by
  induction k generalizing acc with
  | zero => simp [collect,vector]
  | succ k ih =>
    simp only [collect,vector]
    congr 1
    funext x
    rw [ih]
    congr 1
    funext v
    simp [List.ofFn_succ,List.append_assoc]

def indexed (m : ℕ) (pos : 0<m) (k : ℕ) (next : (Fin k → Fin m) → Program A d) : Program A (d+k) :=
  collect m pos (fun xs =>
    let a := xs.toArray
    next (fun i => a[i.val]?.getD ⟨0,pos⟩)) k []

theorem indexed_eq (m : ℕ) (pos : 0<m) (k : ℕ) (next : (Fin k → Fin m) → Program A d) :
    indexed m pos k next=vector m pos k next := by
  rw [indexed,collect_eq]
  apply congrArg (vector m pos k)
  funext v
  apply congrArg next
  funext i
  simp

/-- Include a loop step for each cons, a pass in reverse order and an array
write per coordinate. Each completed tape supports its later reads by index. -/
def fields (k : ℕ) : ℕ := match k with
  | 0 => 2
  | j+1 => fields j+4

theorem build_work (k : ℕ) : fields k=4*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fields,ih]; omega

end PESS.IntegerTicketArray
