module

public import PESS.TableWordProgram
public import PESS.SignedWordProgram
public import PESS.CountingCost

@[expose] public section

/-!
# Literal finite-word unranking blocks with captured transition/count records

State zero denotes rejection; a live state `s` is stored as `s+1`.
Every decoder step consists of three fixed-table reads and four ordinary
word operations. Rejected paths continue uniformly through the zero row.
The finite-word execution is proved equal to the independently specified
natural-number traversal, under explicit representability bounds.
-/

namespace PESS.UnrankWordProgram

open PESS.TableWordProgram PESS.CountingAutomaton PESS.SignedWordProgram

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

def stateNumber {q : ℕ} : Option (Fin q) → ℕ
  | none => 0
  | some s => s.val + 1

theorem stateNumber_le {q : ℕ} (s : Option (Fin q)) : stateNumber s ≤ q := by
  cases s with
  | none => simp [stateNumber]
  | some s => simp only [stateNumber]; have := s.isLt; omega

def stateIndex {q : ℕ} (s : Option (Fin q)) : Fin (q + 1) :=
  ⟨stateNumber s, by have := stateNumber_le s; omega⟩

def stateAt {q : ℕ} (i : Fin (q + 1)) : Option (Fin q) :=
  if h : i.val = 0 then none else some ⟨i.val - 1, by have := i.isLt; omega⟩

theorem stateAt_index {q : ℕ} (s : Option (Fin q)) : stateAt (stateIndex s) = s := by
  cases s with
  | none => simp [stateAt, stateIndex, stateNumber]
  | some s => simp [stateAt, stateIndex, stateNumber]

def stateWord (w : ℕ) {q : ℕ} (s : Option (Fin q)) : BitVec w :=
  BitVec.ofNat w (stateNumber s)

/-- Materialize each of the `q+1` records once, including the rejecting row. -/
def captured (w : ℕ) {q : ℕ} (f : Option (Fin q) → BitVec w) : Table w where
  size := q + 1
  entries := Vector.ofFn (fun i => f (stateAt i))

theorem captured_read {w q : ℕ} (hw : q < 2 ^ w) (f : Option (Fin q) → BitVec w)
    (s : Option (Fin q)) : (captured w f).read (stateWord w s) = f s := by
  have hs : stateNumber s < 2 ^ w := (stateNumber_le s).trans_lt hw
  have hi : stateNumber s < q + 1 := by have := stateNumber_le s; omega
  simp only [captured, Table.read, stateWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, hi, ↓reduceDIte,
    Vector.getElem_ofFn]
  exact congrArg f (stateAt_index s)

def nextState {q : ℕ} (t : Step q) (s : Option (Fin q)) (b : Bool) : Option (Fin q) :=
  s.bind (fun v => t v b)

def rowValue {q : ℕ} (row : Row q) (s : Option (Fin q)) : ℕ :=
  branchValue (fun v => row[v]) s

def transitionTable (w : ℕ) {q : ℕ} (t : Step q) (b : Bool) : Table w :=
  captured w (fun s => stateWord w (nextState t s b))

def countTable (w : ℕ) {q : ℕ} (row : Row q) : Table w :=
  captured w (fun s => BitVec.ofNat w (rowValue row s))

def leftCount {q : ℕ} (t : Step q) (row : Row q) (s : Option (Fin q)) : ℕ :=
  rowValue row (nextState t s false)

def selectedState {q : ℕ} (t : Step q) (row : Row q) (s : Option (Fin q)) (z : ℕ) :=
  if z < leftCount t row s then nextState t s false else nextState t s true

def residualRank {q : ℕ} (t : Step q) (row : Row q) (s : Option (Fin q)) (z : ℕ) : ℕ :=
  if z < leftCount t row s then z else z - leftCount t row s

theorem residualRank_le {q : ℕ} (t : Step q) (row : Row q) (s : Option (Fin q)) (z : ℕ) :
    residualRank t row s z ≤ z := by
  unfold residualRank
  split_ifs <;> omega

/-- Three reads, one comparison, two selections, and one subtraction. -/
def stepCode {w n q : ℕ} (t : Step q) (row : Row q) (state rank : Fin n) :
    Program w n (n + 7) :=
  .step (.read (transitionTable w t false) state) <|
  .step (.read (countTable w row) (fresh (n := n) (k := 1) 0 (by decide))) <|
  .step (.arithmetic (.less (old rank 2) (fresh (n := n) (k := 2) 1 (by decide)))) <|
  .step (.read (transitionTable w t true) (old state 3)) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 4) 2 (by decide))
    (fresh (n := n) (k := 4) 0 (by decide)) (fresh (n := n) (k := 4) 3 (by decide)))) <|
  .step (.arithmetic (.subtract (old rank 5) (fresh (n := n) (k := 5) 1 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 6) 2 (by decide))
    (old rank 6) (fresh (n := n) (k := 6) 5 (by decide)))) <|
  .done _

def stateResult {n : ℕ} : Fin (n + 7) := fresh 4 (by decide)
def rankResult {n : ℕ} : Fin (n + 7) := fresh 6 (by decide)
def choiceResult {n : ℕ} : Fin (n + 7) := fresh 2 (by decide)

theorem stepCode_steps {w n q : ℕ} (t : Step q) (row : Row q) (state rank : Fin n) :
    (stepCode (w := w) t row state rank).steps = 7 := rfl

theorem stepCode_capturedRecords {w n q : ℕ} (t : Step q) (row : Row q) (state rank : Fin n) :
    (stepCode (w := w) t row state rank).capturedRecords = 3 * (q + 1) := by
  simp [stepCode, Program.capturedRecords, Op.capturedRecords, transitionTable, countTable, captured]
  omega

theorem stepCode_state {w n q : ℕ} (hw : 0 < w) (t : Step q) (row : Row q)
    (state rank : Fin n) (values : Fin n → BitVec w) :
    (stepCode t row state rank).eval values stateResult =
      if (values rank).ult ((countTable w row).read ((transitionTable w t false).read (values state)))
      then (transitionTable w t false).read (values state)
      else (transitionTable w t true).read (values state) := by
  simp only [stepCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, stateResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2), snoc_old (n := n) (k := 3),
    snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), old_zero, Nat.reduceLT, ↓reduceDIte,
    booleanWord_lsb hw]

theorem stepCode_rank {w n q : ℕ} (hw : 0 < w) (t : Step q) (row : Row q)
    (state rank : Fin n) (values : Fin n → BitVec w) :
    (stepCode t row state rank).eval values rankResult =
      if (values rank).ult ((countTable w row).read ((transitionTable w t false).read (values state)))
      then values rank
      else values rank - (countTable w row).read ((transitionTable w t false).read (values state)) := by
  simp only [stepCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, rankResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2), snoc_old (n := n) (k := 3),
    snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), old_zero, Nat.reduceLT, ↓reduceDIte,
    booleanWord_lsb hw]

theorem stepCode_choice {w n q : ℕ} (hw : 0 < w) (t : Step q) (row : Row q)
    (state rank : Fin n) (values : Fin n → BitVec w) :
    ((stepCode t row state rank).eval values choiceResult).getLsbD 0 =
      (values rank).ult ((countTable w row).read ((transitionTable w t false).read (values state))) := by
  simp only [stepCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, choiceResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2), snoc_old (n := n) (k := 3),
    snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), old_zero, Nat.reduceLT, ↓reduceDIte,
    booleanWord_lsb hw]

theorem leftCount_bound {w q : ℕ} (t : Step q) (row : Row q)
    (hrow : ∀ s : Fin q, row[s] < 2 ^ w) (s : Option (Fin q)) :
    leftCount t row s < 2 ^ w := by
  unfold leftCount rowValue
  cases nextState t s false with
  | none => simp [branchValue]
  | some v => exact hrow v

/-- Every intermediate value of one decoder block has the intended finite-word value. -/
theorem stepCode_correct {w n q : ℕ} (hw : 0 < w) (hq : q < 2 ^ w)
    (t : Step q) (row : Row q) (hrow : ∀ s : Fin q, row[s] < 2 ^ w)
    (state rank : Fin n) (values : Fin n → BitVec w) (s : Option (Fin q)) (z : ℕ)
    (hz : z < 2 ^ w) (hs : values state = stateWord w s)
    (hr : values rank = BitVec.ofNat w z) :
    (stepCode t row state rank).eval values stateResult = stateWord w (selectedState t row s z) ∧
    (stepCode t row state rank).eval values rankResult = BitVec.ofNat w (residualRank t row s z) ∧
    ((stepCode t row state rank).eval values choiceResult).getLsbD 0 = decide (z < leftCount t row s) := by
  have hleft := leftCount_bound t row hrow s
  have htrans (b : Bool) : (transitionTable w t b).read (values state) =
      stateWord w (nextState t s b) := by rw [hs]; exact captured_read hq _ _
  have hcount : (countTable w row).read ((transitionTable w t false).read (values state)) =
      BitVec.ofNat w (leftCount t row s) := by
    rw [htrans]
    exact captured_read hq _ _
  rw [stepCode_state hw, stepCode_rank hw, stepCode_choice hw, htrans false, htrans true]
  have hc : (countTable w row).read (stateWord w (nextState t s false)) =
      BitVec.ofNat w (leftCount t row s) := captured_read hq _ _
  simp only [hc, hr, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt hleft]
  by_cases h : z < leftCount t row s
  · simp [h, selectedState, residualRank]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, selectedState, residualRank,
      and_true, true_and]
    exact BitVec.ofNat_sub_ofNat_of_le z (leftCount t row s) hleft (by omega)

end PESS.UnrankWordProgram
