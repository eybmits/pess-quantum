import Historical.IntegerRunResources

/-! Persistent inserts in the two tries of a prepared row. The next
insert keeps the old root through the return of its replacement. All
suspended calls keep their scalar arguments and child pointers. -/
namespace PESS.ConcreteAllocatorPathCopy
open IntegerHeadlineBuckets IntegerHeadlinePrimary IntegerRunResources PivotAccess
noncomputable section
set_option maxHeartbeats 400000

/-- Only leaves at the designated depth may store keys. -/
def Level : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d+1, .branch a b => Level d a ∧ Level d b
  | _, _ => False

theorem level_empty (d : ℕ) : Level d .empty := by cases d <;> trivial

/-- Keeping the old trie and a copy of the complete result is safe even
if the compiler does not share the untouched subtrees during insertion. -/
theorem grow (d k : ℕ) (x : ℤ) (t : Trie) (ht : Level d t) :
    let u := (IntegerHeadlineBuckets.insert d k x t).1
    Level d u ∧ trieWords t+1 ≤ trieWords u ∧ d+2 ≤ trieWords u := by
  induction d generalizing k t with
  | zero =>
    cases t <;> simp [Level,IntegerHeadlineBuckets.insert,contents,add,trieWords] at ht ⊢
    omega
  | succ d ih =>
    have H (b : Bool) : Level d (child t b) := by
      cases t <;> cases b <;> simp [child,Level,level_empty] at ht ⊢ <;> tauto
    have G := ih (k/2) (child t (decide (k%2=0))) (H _)
    cases t <;> cases e : decide (k%2=0) <;>
      simp only [IntegerHeadlineBuckets.insert,e,child,replaceChild,Level,trieWords,Bool.false_eq_true,ite_true,ite_false] at ht G ⊢
    all_goals simp only [G.1,true_and,and_true] at *
    all_goals first | omega | exact ⟨ht.1,by omega⟩ | exact ⟨ht.2,by omega⟩

/-- Both roots, plus four words per suspended path frame. -/
def insertPeak (d k : ℕ) (x : ℤ) (t : Trie) :=
  trieWords t + trieWords (IntegerHeadlineBuckets.insert d k x t).1 + 4*(d+1)

theorem insert_peak (d k : ℕ) (x : ℤ) (t : Trie) (ht : Level d t) :
    insertPeak d k x t ≤ 6*trieWords (IntegerHeadlineBuckets.insert d k x t).1 := by
  have H := grow d k x t ht
  unfold insertPeak
  omega

/-- An installation frame holds the offset, the input tail, a return
address and a result pointer. The insert begins after the tail returns. -/
def installPeak (ws : List ℕ) (d : ℕ) : ℕ → List Mask → ℕ
  | _, [] => 0
  | off, x::xs => 4 + max (installPeak ws d (off+1) xs)
      (insertPeak d (sumKey ws x).1 (off:ℤ) (install ws d (off+1) xs).1)

theorem install_peak (ws : List ℕ) (d off : ℕ) (xs : List Mask) :
    let t := (install ws d off xs).1
    Level d t ∧ installPeak ws d off xs ≤ 10*trieWords t := by
  induction xs generalizing off with
  | nil => exact ⟨level_empty d,Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨A,B⟩ := ih (off+1)
    have G := grow d (sumKey ws x).1 (off:ℤ) _ A
    have C := insert_peak d (sumKey ws x).1 (off:ℤ) _ A
    simp only [install,installPeak]
    exact ⟨G.1,by omega⟩

/-- Secondary construction releases the superseded root after each
insert. Only four scalar or cursor words survive in a caller. -/
def compilePeak (r : ℕ) : List ℤ → Trie → ℕ
  | [], t => trieWords t
  | x::xs, t => 4 + max (insertPeak r.size (address r x) x t)
      (compilePeak r xs (IntegerHeadlineBuckets.insert r.size (address r x) x t).1)

theorem compile_peak (r : ℕ) (xs : List ℤ) (t : Trie) (ht : Level r.size t) :
    let u := (compile r xs t).1
    trieWords t ≤ trieWords u ∧ compilePeak r xs t+4*trieWords t ≤ 10*trieWords u := by
  induction xs generalizing t with
  | nil => simp only [compile,compilePeak]; omega
  | cons x xs ih =>
    have G := grow r.size (address r x) x t ht
    have C := insert_peak r.size (address r x) x t ht
    have K := ih _ G.1
    simp only [compile,compilePeak]
    omega

def rowPeak (ws : List ℕ) (r : ℕ) (xs : List Mask) :=
  installPeak ws ws.sum.size 0 xs + compilePeak r (keys ws xs).1 .empty

theorem row_peak (ws : List ℕ) (r : ℕ) (xs : List Mask) :
    rowPeak ws r xs ≤ 10*storedWords ws.length (prepareRow ws r xs).1 := by
  have H := (install_peak ws ws.sum.size 0 xs).2
  have K := (compile_peak r (keys ws xs).1 .empty (level_empty _)).2
  simp only [rowPeak,storedWords,prepareRow,prepare]
  omega

end
end PESS.ConcreteAllocatorPathCopy
