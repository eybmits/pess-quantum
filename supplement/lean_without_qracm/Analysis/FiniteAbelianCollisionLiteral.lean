import PESS.RawWordNative

/-! Literal selection code for explicit input lists. The quantum circuit
compares its digit with public indices and adds the associated constants.
The source program contains no coherent table-read instruction. -/
namespace PESS.FiniteAbelianCollision

open RawProgram RawWordLowering
set_option maxHeartbeats 60000
set_option maxRecDepth 3500

private theorem safe_append {n m k w : ℕ} (p : Program n m) (q : Program m k) (v : Fin n → ℤ) :
    SafeTrace w (p.append q) v ↔ SafeTrace w p v ∧ SafeTrace w q (p.eval v) := by
  induction p with
  | done _ => simp [Program.append,SafeTrace,Program.eval]
  | step op rest ih =>
    simp only [Program.append,SafeTrace,Program.eval,ih,and_assoc]

/-- Exactly one of the two strict comparisons is true for unequal inputs. -/
def equalWord {n : ℕ} (left right : Fin n) : Build n Fin :=
  ⟨n+5,
    .step (.less left right)
      (.step (.less right.castSucc left.castSucc)
        (.step (.add (Fin.last n).castSucc (Fin.last (n+1)))
          (.step (.const 1)
            (.step (.subtract (Fin.last (n+3)) (Fin.last (n+2)).castSucc) (.done _))))),
    Fin.last (n+4)⟩

private theorem comparisons (x y : ℤ) :
    (1:ℤ)-((if x<y then 1 else 0)+(if y<x then 1 else 0)) = if x=y then 1 else 0 := by
  rcases lt_trichotomy x y with h | h | h
  · simp [h,(not_lt_of_ge h.le),ne_of_lt h]
  · subst y
    simp
  · simp [h,(not_lt_of_ge h.le),ne_of_gt h]

theorem equal_word_value {n : ℕ} (left right : Fin n) (v : Fin n → ℤ) :
    (equalWord left right).code.eval v (equalWord left right).result = if v left = v right then 1 else 0 := by
  simp only [equalWord, Program.eval, Op.eval, extend_old, extend_last]
  exact comparisons (v left) (v right)

theorem equal_word_safe {n w : ℕ} (left right : Fin n) (v : Fin n → ℤ)
    (hl : SignedWord.Fits w (v left)) (hr : SignedWord.Fits w (v right)) :
    SafeTrace w (equalWord left right).code v := by
  simp [equalWord,SafeTrace,OpSafe,hl,hr]

private def contribution {n : ℕ} (acc flag : Fin n) (amount : ℤ) : Build n Fin :=
  ⟨n+3,.step (.const amount)
    (.step (.multiply flag.castSucc (Fin.last n))
      (.step (.add acc.castSucc.castSucc (Fin.last (n+1))) (.done _))),Fin.last (n+2)⟩

private theorem contribution_value {n : ℕ} (acc flag : Fin n) (amount : ℤ) (v : Fin n → ℤ) :
    (contribution acc flag amount).code.eval v (contribution acc flag amount).result =
      v acc + v flag*amount := by
  simp [contribution,Program.eval,Op.eval]

def literalStep {n : ℕ} (digit acc : Fin n) (entry : ℤ × ℤ) : Build n Fin :=
  let key := Build.emit (Op.const entry.1 : Op n)
  let test := equalWord (Fin.castLE key.code.le digit) key.result
  key.append (test.append
    (contribution (Fin.castLE test.code.le (Fin.castLE key.code.le acc)) test.result entry.2))

theorem literal_step_value {n : ℕ} (digit acc : Fin n) (entry : ℤ × ℤ) (v : Fin n → ℤ) :
    (literalStep digit acc entry).code.eval v (literalStep digit acc entry).result =
      v acc + if v digit = entry.1 then entry.2 else 0 := by
  simp only [literalStep,Build.append,Program.eval_append,contribution_value,
    Program.eval_prefix,equal_word_value,Build.emit_value,Op.eval]
  split <;> simp

theorem literal_step_safe {n w : ℕ} (digit acc : Fin n) (entry : ℤ × ℤ) (v : Fin n → ℤ)
    (hd : SignedWord.Fits w (v digit)) (hk : SignedWord.Fits w entry.1) :
    SafeTrace w (literalStep digit acc entry).code v := by
  unfold literalStep
  simp only [Build.append,safe_append]
  refine ⟨by simp [Build.emit,Program.single,SafeTrace,OpSafe],?_,?_⟩
  · apply equal_word_safe
    · simpa only [Program.eval_prefix] using hd
    · simpa only [Build.emit_value,Op.eval] using hk
  · simp [contribution,SafeTrace,OpSafe]

/-- Each row entry is literal program data. Scan all of them, including
those failing the equality test, in the same fixed instruction sequence. -/
def literalScan : (entries : List (ℤ × ℤ)) → {n : ℕ} → Fin n → Fin n → Build n Fin
  | [],_,_,acc => .pure acc
  | row::rows,_,digit,acc =>
    let step := literalStep digit acc row
    step.append (literalScan rows (Fin.castLE step.code.le digit) step.result)

theorem literal_scan_value (entries : List (ℤ × ℤ)) {n : ℕ} (digit acc : Fin n) (v : Fin n → ℤ) :
    let run := literalScan entries digit acc
    run.code.eval v run.result = v acc+(entries.map fun e => if v digit=e.1 then e.2 else 0).sum := by
  induction entries generalizing n with
  | nil => simp [literalScan,Build.pure,Program.eval]
  | cons row rows ih =>
    simp only [literalScan,Build.append,Program.eval_append,ih,Program.eval_prefix,
      literal_step_value,List.map_cons,List.sum_cons,Int.add_assoc]

theorem literal_scan_safe (entries : List (ℤ × ℤ)) {n w : ℕ} (digit acc : Fin n) (v : Fin n → ℤ)
    (hd : SignedWord.Fits w (v digit)) (keys : ∀ e∈entries, SignedWord.Fits w e.1) :
    SafeTrace w (literalScan entries digit acc).code v := by
  induction entries generalizing n with
  | nil => trivial
  | cons row rows ih =>
    let step := literalStep digit acc row
    simp only [literalScan,Build.append,safe_append]
    refine ⟨literal_step_safe digit acc row v hd (keys row (by simp)), ih _ _ _ ?_ ?_⟩
    · simpa only [Program.eval_prefix] using hd
    · exact fun e he => keys e (List.mem_cons_of_mem _ he)

theorem literal_scan_steps (entries : List (ℤ × ℤ)) {n : ℕ} (digit acc : Fin n) :
    (literalScan entries digit acc).code.steps = 9*entries.length := by
  induction entries generalizing n with
  | nil => rfl
  | cons row rows ih =>
    simp only [literalScan,Build.append,Program.steps_append,ih,literalStep,Build.emit,
      Program.single,Program.steps,equalWord,contribution,List.length_cons,Nat.mul_succ]
    omega

end PESS.FiniteAbelianCollision
