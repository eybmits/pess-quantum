import PESS.TableWordProgram

/-! A uniform read-only table can be compiled into an unrolled list of literal
comparisons and conditional XORs. The read address is never used to fetch
a program constant. The bound below counts literal word instructions. -/
namespace PESS.PaperLiteralRead

open TableWordProgram

/-- Each instruction stores an address literal and a mask in the code. -/
structure Instruction (w : ℕ) where
  literal : ℕ
  mask : BitVec w

def emit {w : ℕ} (base : ℕ) : List (BitVec w) → List (Instruction w)
  | [] => []
  | v :: vs => ⟨base,v⟩ :: emit (base+1) vs

def exec {w : ℕ} (ops : List (Instruction w)) (addr dst : BitVec w) : BitVec w :=
  match ops with
  | [] => dst
  | op :: rest =>
    exec rest addr (if addr.toNat = op.literal then dst ^^^ op.mask else dst)

private theorem below {w : ℕ} (vs : List (BitVec w)) (base : ℕ) (a b : BitVec w)
    (h : a.toNat < base) : exec (emit base vs) a b = b := by
  induction vs generalizing base b with
  | nil => rfl
  | cons v vs ih =>
    simp only [emit, exec, ite_eq_right (show a.toNat ≠ base by omega)]
    apply ih
    omega

private theorem scan {w : ℕ} (vs : List (BitVec w)) (base : ℕ) (a b : BitVec w)
    (h : base ≤ a.toNat) :
    exec (emit base vs) a b = b ^^^ vs[a.toNat-base]?.getD 0 := by
  induction vs generalizing base b with
  | nil => simp [emit,exec]
  | cons v vs ih =>
    by_cases hz : a.toNat = base
    · simp only [emit,exec,hz, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
      apply below
      omega
    · have hsub : a.toNat-base = (a.toNat-(base+1))+1 := by omega
      rw [hsub]
      simp only [emit,exec,ite_eq_right hz, List.getElem?_cons_succ]
      apply ih
      omega

def compile {w : ℕ} (t : Table w) := emit 0 t.entries.toList

theorem instruction_count {w : ℕ} (t : Table w) : (compile t).length = t.size := by
  have hl (vs : List (BitVec w)) (base : ℕ) : (emit base vs).length = vs.length := by
    induction vs generalizing base with
    | nil => rfl
    | cons v vs ih => simp [emit, ih]
  simp [compile, hl]

theorem exact_read {w : ℕ} (t : Table w) (x : BitVec w × BitVec w) :
    (x.1, exec (compile t) x.1 x.2) = readBasis t x := by
  simp only [compile, scan _ 0 x.1 x.2 (Nat.zero_le _), Nat.sub_zero, readBasis]
  by_cases h : x.1.toNat < t.size
  · simp [Table.read, h, Vector.length_toList]
  · simp [Table.read, h, Vector.length_toList]

/-- Pointwise equality on arbitrary superpositions in the pullback
representation of an involutive permutation. -/
theorem exact_amplitudes {w : ℕ} (t : Table w) (ψ : BitVec w × BitVec w → ℂ) :
    (fun x => ψ (x.1, exec (compile t) x.1 x.2)) = fun x => ψ (readEquiv t x) := by
  funext x
  exact congrArg ψ (exact_read t x)

end PESS.PaperLiteralRead
