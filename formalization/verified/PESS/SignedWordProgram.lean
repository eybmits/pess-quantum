module

public import PESS.WordArithmeticSSA
public import PESS.SignedWord

@[expose] public section

/-!
# Literal finite-word blocks for signed arithmetic

These blocks consist only of previously verified unsigned word instructions.
Their independent semantics is the signed arithmetic used by the numerical
source program. No signed division or signed comparison is a primitive gate.
-/

namespace PESS.SignedWordProgram

open WordArithmeticProgram

set_option maxHeartbeats 2000000

def old {n : ℕ} (i : Fin n) (k : ℕ) : Fin (n + k) := Fin.castAdd k i

def fresh {n k : ℕ} (j : ℕ) (h : j < k) : Fin (n + k) := ⟨n + j, by omega⟩

@[simp] theorem snoc_old {α : Type*} {n k : ℕ} (values : Fin (n + k) → α)
    (v : α) (i : Fin n) : Fin.snoc (α := fun _ : Fin (n + k + 1) => α) values v (old i (k + 1)) = values (old i k) :=
  Fin.snoc_castAdd _ _ _

@[simp] theorem old_zero {n : ℕ} (i : Fin n) : old i 0 = i := rfl

@[simp] theorem snoc_fresh {α : Type*} {n k : ℕ} (values : Fin (n + k) → α)
    (v : α) (j : ℕ) (hj : j < k + 1) :
    Fin.snoc (α := fun _ : Fin (n + k + 1) => α) values v (fresh (n := n) (k := k + 1) j hj) =
      if h : j < k then values (fresh (n := n) j h) else v := by
  by_cases h : j < k
  · have he : fresh (n := n) (k := k + 1) j hj = (fresh (n := n) j h).castSucc := Fin.ext rfl
    simp [he, h]
  · have heq : j = k := by omega
    subst j
    have he : fresh (n := n) (k := k + 1) k hj = Fin.last (n + k) := Fin.ext rfl
    simp [he]

def floorCode {w n : ℕ} (x d : Fin n) : Program w n (n + 11) :=
  .step (.const 0) <|
  .step (.const (BitVec.ofNat w (2 ^ (w - 1)))) <|
  .step (.less (old x 2) (fresh (n := n) (k := 2) 1 (by decide))) <|
  .step (.subtract (fresh (n := n) (k := 3) 0 (by decide)) (old x 3)) <|
  .step (.select (fresh (n := n) (k := 4) 2 (by decide)) (old x 4) (fresh (n := n) (k := 4) 3 (by decide))) <|
  .step (.divide (fresh (n := n) (k := 5) 4 (by decide)) (old d 5)) <|
  .step (.remainder (fresh (n := n) (k := 6) 4 (by decide)) (old d 6)) <|
  .step (.less (fresh (n := n) (k := 7) 0 (by decide)) (fresh (n := n) (k := 7) 6 (by decide))) <|
  .step (.subtract (fresh (n := n) (k := 8) 0 (by decide)) (fresh (n := n) (k := 8) 5 (by decide))) <|
  .step (.subtract (fresh (n := n) (k := 9) 8 (by decide)) (fresh (n := n) (k := 9) 7 (by decide))) <|
  .step (.select (fresh (n := n) (k := 10) 2 (by decide)) (fresh (n := n) (k := 10) 5 (by decide)) (fresh (n := n) (k := 10) 9 (by decide))) <|
  .done _

@[simp] theorem floorCode_steps {w n : ℕ} (x d : Fin n) : (floorCode (w := w) x d).steps = 11 := rfl

theorem booleanWord_lsb {w : ℕ} (hw : 0 < w) (b : Bool) :
    (booleanWord w b).getLsbD 0 = b := by cases b <;> simp [booleanWord, hw]

theorem floorCode_value {w n : ℕ} (hw : 0 < w) (x d : Fin n) (values : Fin n → BitVec w) :
    (floorCode x d).eval values (Fin.last (n + 10)) = SignedWord.floorDivide (values x) (values d) := by
  simp only [floorCode, Program.eval, Op.eval, Fin.snoc_last,
    snoc_old (n := n) (k := 0),
    snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3),
    snoc_old (n := n) (k := 4),
    snoc_old (n := n) (k := 5),
    snoc_fresh (n := n) (k := 0),
    snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2),
    snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4),
    snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6),
    snoc_fresh (n := n) (k := 7),
    snoc_fresh (n := n) (k := 8),
    snoc_fresh (n := n) (k := 9),
    old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw]
  cases hx : (values x).ult (BitVec.ofNat w (2 ^ (w - 1))) <;>
    simp [SignedWord.floorDivide, SignedWord.magnitude, SignedWord.sign, hx, booleanWord,
      BitVec.zero_sub]

def lessCode {w n : ℕ} (x y : Fin n) : Program w n (n + 8) :=
  .step (.const (BitVec.ofNat w (2 ^ (w - 1)))) <|
  .step (.less (old x 1) (fresh (n := n) (k := 1) 0 (by decide))) <|
  .step (.less (old y 2) (fresh (n := n) (k := 2) 0 (by decide))) <|
  .step (.equal (fresh (n := n) (k := 3) 1 (by decide)) (fresh (n := n) (k := 3) 2 (by decide))) <|
  .step (.less (old x 4) (old y 4)) <|
  .step (.const 1) <|
  .step (.subtract (fresh (n := n) (k := 6) 5 (by decide)) (fresh (n := n) (k := 6) 4 (by decide))) <|
  .step (.select (fresh (n := n) (k := 7) 3 (by decide)) (fresh (n := n) (k := 7) 4 (by decide)) (fresh (n := n) (k := 7) 6 (by decide))) <|
  .done _

@[simp] theorem lessCode_steps {w n : ℕ} (x y : Fin n) : (lessCode (w := w) x y).steps = 8 := rfl

theorem lessCode_value {w n : ℕ} (hw : 0 < w) (x y : Fin n) (values : Fin n → BitVec w) :
    (lessCode x y).eval values (Fin.last (n + 7)) = booleanWord w (SignedWord.less (values x) (values y)) := by
  simp only [lessCode, Program.eval, Op.eval, Fin.snoc_last,
    snoc_old (n := n) (k := 0),
    snoc_old (n := n) (k := 1),
    snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3),
    snoc_fresh (n := n) (k := 0),
    snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2),
    snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4),
    snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6),
    old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw]
  have hone : (1 : BitVec w) ≠ 0 := by
    intro h
    have hbit := congrArg (fun z : BitVec w => z.getLsbD 0) h
    simp [hw] at hbit
  cases hx : (values x).ult (BitVec.ofNat w (2 ^ (w - 1))) <;>
    cases hy : (values y).ult (BitVec.ofNat w (2 ^ (w - 1))) <;>
    cases hc : (values x).ult (values y) <;>
    simp_all [SignedWord.less, SignedWord.sign, booleanWord]

end PESS.SignedWordProgram
