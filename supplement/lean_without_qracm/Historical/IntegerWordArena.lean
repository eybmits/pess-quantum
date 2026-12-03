import Historical.IntegerScratchMemory

/-! One fixed ordinary word array for the simultaneous original-input layout.
The initialization loop appends one zero word per cell into preallocated
capacity. Addresses of disjoint intervals never alias. -/
namespace PESS.IntegerWordArena
open IntegerStructure IntegerHeadlineBudget IntegerPhaseMemory IntegerRunResources

noncomputable section

def capacity (n : ℕ) := fullStoragePolynomial.eval n * 2^budgetBits n

/-- The word has room for any arena address and for an additional
linear-width payload. -/
def wordBits (n : ℕ) := (capacity n).size + 8*(n+1)

abbrev Word (n : ℕ) := Fin (2^wordBits n)
abbrev Address (n : ℕ) := Fin (capacity n)
abbrev Arena (n : ℕ) := Vector (Word n) (capacity n)

theorem width_bound (n : ℕ) : wordBits n ≤ fullStoragePolynomial.eval n + 9*n+9 := by
  let P := fullStoragePolynomial.eval n
  have k : budgetBits n≤n := by unfold budgetBits; omega
  have size : capacity n ≤ 2^(P+n) := by
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) k)
  have h := (Nat.size_le_size size).trans_eq Nat.size_pow
  unfold wordBits
  dsimp only [P] at h
  omega

private def appendZeros {α : Type} (z : α) : ℕ → Array α → ℕ → Array α × ℕ
  | 0, a, w => (a,w)
  | k+1,a,w => appendZeros z k (a.push z) (w+1)

private theorem appended {α : Type} (z : α) (k : ℕ) (a : Array α) (w : ℕ) :
    (appendZeros z k a w).1.toList = a.toList ++ List.replicate k z ∧
      (appendZeros z k a w).2 = w+k := by
  induction k generalizing a w with
  | zero => simp [appendZeros]
  | succ k ih =>
    have h := ih (a.push z) (w+1)
    exact ⟨by simpa only [appendZeros,Array.toList_push,List.append_assoc,List.singleton_append,List.replicate_succ] using h.1,
      by simpa only [appendZeros] using h.2.trans (by omega)⟩

/-- The first component is an initialized arena and the second counts the
ordinary word writes performed by this loop. -/
def allocate (n : ℕ) : Arena n × ℕ :=
  let cap := capacity n
  let zero : Word n := 0
  let data := appendZeros zero cap (Array.emptyWithCapacity cap) 0
  let eq : data.1.toList=List.replicate cap zero := by
    simpa [data] using (appended zero cap (Array.emptyWithCapacity cap) 0).1
  (⟨data.1,by simpa using congrArg List.length eq⟩,data.2)

theorem allocate_writes (n : ℕ) : (allocate n).2 = capacity n := by
  simpa only [allocate,Nat.zero_add] using
    (appended (0:Word n) (capacity n) (Array.emptyWithCapacity (capacity n)) 0).2

theorem allocate_length (n : ℕ) : (allocate n).1.toArray.size = capacity n :=
  (allocate n).1.size_toArray

def read {n : ℕ} (a : Arena n) (i : Address n) : Word n := a[i.val]
def write {n : ℕ} (a : Arena n) (i : Address n) (v : Word n) : Arena n := a.set i.val v i.isLt

theorem allocate_zero (n : ℕ) (i : Address n) : read (allocate n).1 i = 0 := by
  have h := (appended (0:Word n) (capacity n) (Array.emptyWithCapacity (capacity n)) 0).1
  have eq : (allocate n).1.toArray.toList=List.replicate (capacity n) 0 := by simpa [allocate] using h
  have hmem : read (allocate n).1 i ∈ (allocate n).1.toArray.toList := List.getElem_mem ..
  rw [eq] at hmem
  exact List.eq_of_mem_replicate hmem

theorem read_write {n : ℕ} (a : Arena n) (i j : Address n) (v : Word n) :
    read (write a i v) j = if i=j then v else read a j := by
  simp only [read,write,Vector.getElem_set,Fin.ext_iff]

def encode {n : ℕ} (x : ℕ) (fits : x.size ≤ wordBits n) : Word n :=
  ⟨x,(Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide) fits)⟩

theorem encode_exact {n x : ℕ} (fits : x.size≤wordBits n) :
    (encode x fits).val=x := rfl

def pointer {n : ℕ} (i : Address n) : Word n :=
  ⟨i.val,(i.isLt.trans (Nat.lt_size_self _)).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _))⟩

def decodePointer {n : ℕ} (p : Word n) : Option (Address n) :=
  if h : p.val < capacity n then some ⟨p.val,h⟩ else none

theorem pointer_exact {n : ℕ} (i : Address n) : decodePointer (pointer i)=some i := by
  simp [decodePointer,pointer,i.isLt]

/-- These checked pointer operations use only an ordinary word address. -/
def load {n : ℕ} (a : Arena n) (p : Word n) := (decodePointer p).map (read a)
def store {n : ℕ} (a : Arena n) (p v : Word n) := (decodePointer p).map (fun i => write a i v)

theorem store_load {n : ℕ} (a : Arena n) (i j : Address n) (x : Word n) :
    (store a (pointer i) x).bind (fun b => load b (pointer j)) =
      some (if i=j then x else read a j) := by
  simp only [store,load,pointer_exact,Option.map_some,Option.bind_some,read_write]

/-- Embed each numbered local cell in a contiguous interval of the arena. -/
def segment {n off len : ℕ} (room : off+len ≤ capacity n) : Fin len ↪ Address n where
  toFun i := ⟨off+i.val,(Nat.add_lt_add_left i.isLt off).trans_le room⟩
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem segments_disjoint {n a b k l : ℕ} (ra : a+k≤capacity n) (rb : b+l≤capacity n)
    (separate : a+k≤b) (i : Fin k) (j : Fin l) : segment ra i ≠ segment rb j := by
  intro eq
  have x := congrArg Fin.val eq
  change a+i.val=b+j.val at x
  omega

variable {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (runs : Fin 2 → ScheduledTapes a hp)
  (log : AnyMeasuredLog n)

def cell : Fin (totalCells a hp runs log) ↪ Address n :=
  Fin.castLEEmb (total_cells_bound a hp runs log)

theorem layout_pointer (i : Fin (totalCells a hp runs log)) :
    decodePointer (pointer (cell a hp runs log i)) = some (cell a hp runs log i) := pointer_exact _

theorem layout_read_write (arena : Arena n) (i j : Fin (totalCells a hp runs log)) (v : Word n) :
    read (write arena (cell a hp runs log i) v) (cell a hp runs log j) =
      if i=j then v else read arena (cell a hp runs log j) := by
  simp only [read_write,Function.Embedding.apply_eq_iff_eq]

end
end PESS.IntegerWordArena
