module

public import PESS.FixedLookupLoop
public import PESS.TableWordProgram
public import PESS.SignedWordProgram

@[expose] public section

/-! Literal finite-word binary-search round, using one captured-key read. -/

namespace PESS.FixedLookupWordProgram

open PESS.TableWordProgram PESS.SignedWordProgram

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

def keyTable (w : ℕ) {N : ℕ} (keys : Vector ℤ N) : Table w :=
  ⟨N, keys.map (PESS.SignedWord.encode w)⟩

theorem keyTable_read {w N : ℕ} (keys : Vector ℤ N) (mid : ℕ)
    (hm : mid < N) (hw : mid < 2 ^ w) :
    (keyTable w keys).read (BitVec.ofNat w mid) = PESS.SignedWord.encode w keys[mid] := by
  simp only [keyTable, Table.read, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, hm,
    ↓reduceDIte, Vector.getElem_map]

def preCode {w n N : ℕ} (keys : Vector ℤ N) (lo len target : Fin n) : Program w n (n + 8) :=
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.const 1)) <|
  .step (.arithmetic (.const 2)) <|
  .step (.arithmetic (.divide (old len 3) (fresh (n := n) (k := 3) 2 (by decide)))) <|
  .step (.arithmetic (.add (old lo 4) (fresh (n := n) (k := 4) 3 (by decide)))) <|
  .step (.read (keyTable w keys) (fresh (n := n) (k := 5) 4 (by decide))) <|
  .step (.arithmetic (.equal (old target 6) (fresh (n := n) (k := 6) 5 (by decide)))) <|
  .step (.arithmetic (.less (fresh (n := n) (k := 7) 0 (by decide)) (old len 7))) <|
  .done _

def preValues {w n N : ℕ} (keys : Vector ℤ N) (lo len target : Fin n)
    (values : Fin n → BitVec w) : Fin 8 → BitVec w :=
  let half := values len / 2
  let mid := values lo + half
  let key := (keyTable w keys).read mid
  fun j => match j.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => half
  | 4 => mid
  | 5 => key
  | 6 => PESS.WordArithmeticProgram.booleanWord w (values target == key)
  | _ => PESS.WordArithmeticProgram.booleanWord w ((0 : BitVec w).ult (values len))

theorem preCode_values {w n N : ℕ} (keys : Vector ℤ N) (lo len target : Fin n)
    (values : Fin n → BitVec w) (j : Fin 8) :
    (preCode keys lo len target).eval values (fresh j.val j.isLt) = preValues keys lo len target values j := by
  fin_cases j <;>
    simp only [preCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, preValues,
      snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
      snoc_old (n := n) (k := 3), snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
      snoc_old (n := n) (k := 6),
      snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
      snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
      snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
      snoc_fresh (n := n) (k := 6), snoc_fresh (n := n) (k := 7),
      old_zero, Nat.reduceLT, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.isValue] <;> rfl

def beforeCode {w n N : ℕ} (keys : Vector ℤ N) (lo len target : Fin n) : Program w n (n + 16) :=
  (preCode keys lo len target).append
    (PESS.TableWordProgram.arithmetic (lessCode (old target 8) (fresh (n := n) (k := 8) 5 (by decide))))

theorem beforeCode_old {w n N : ℕ} (keys : Vector ℤ N) (lo len target : Fin n)
    (values : Fin n → BitVec w) (i : Fin n) :
    (beforeCode keys lo len target).eval values (old i 16) = values i :=
  (beforeCode keys lo len target).eval_prefix values i

theorem beforeCode_values {w n N : ℕ} (keys : Vector ℤ N) (lo len target : Fin n)
    (values : Fin n → BitVec w) (j : Fin 8) :
    (beforeCode keys lo len target).eval values (fresh (k := 16) j.val (by have := j.isLt; omega)) =
      preValues keys lo len target values j := by
  rw [beforeCode, Program.eval_append]
  have h := (PESS.TableWordProgram.arithmetic
    (lessCode (w := w) (old target 8) (fresh (n := n) (k := 8) 5 (by decide)))).eval_prefix
      ((preCode keys lo len target).eval values) (fresh (n := n) (k := 8) j.val j.isLt)
  exact h.trans (preCode_values keys lo len target values j)

theorem beforeCode_less {w n N : ℕ} (hw : 0 < w) (keys : Vector ℤ N) (lo len target : Fin n)
    (values : Fin n → BitVec w) :
    ((beforeCode keys lo len target).eval values (fresh (k := 16) 15 (by decide))).getLsbD 0 =
      PESS.SignedWord.less (values target) ((keyTable w keys).read (values lo + values len / 2)) := by
  rw [beforeCode, Program.eval_append, arithmetic_eval]
  change ((lessCode (old target 8) (fresh (n := n) (k := 8) 5 (by decide))).eval
    ((preCode keys lo len target).eval values) (Fin.last (n + 15))).getLsbD 0 = _
  rw [lessCode_value hw, booleanWord_lsb hw]
  have hp := (preCode keys lo len target).eval_prefix values target
  change (preCode keys lo len target).eval values (old target 8) = values target at hp
  rw [hp, preCode_values keys lo len target values (⟨5, by decide⟩ : Fin 8)]
  rfl

def tailCode {w n : ℕ} (lo len found half mid equal active less zero one : Fin n) :
    Program w n (n + 10) :=
  .step (.arithmetic (.add mid one)) <|
  .step (.arithmetic (.subtract (old len 1) (old half 1))) <|
  .step (.arithmetic (.subtract (fresh (n := n) (k := 2) 1 (by decide)) (old one 2))) <|
  .step (.arithmetic (.select (old less 3) (old half 3) (fresh (n := n) (k := 3) 2 (by decide)))) <|
  .step (.arithmetic (.select (old equal 4) (old zero 4) (fresh (n := n) (k := 4) 3 (by decide)))) <|
  .step (.arithmetic (.select (old active 5) (fresh (n := n) (k := 5) 4 (by decide)) (old len 5))) <|
  .step (.arithmetic (.select (old less 6) (old lo 6) (fresh (n := n) (k := 6) 0 (by decide)))) <|
  .step (.arithmetic (.select (old active 7) (fresh (n := n) (k := 7) 6 (by decide)) (old lo 7))) <|
  .step (.arithmetic (.select (old equal 8) (fresh (n := n) (k := 8) 0 (by decide)) (old found 8))) <|
  .step (.arithmetic (.select (old active 9) (fresh (n := n) (k := 9) 8 (by decide)) (old found 9))) <|
  .done _

def loResult {n : ℕ} : Fin (n + 10) := fresh 7 (by decide)
def lenResult {n : ℕ} : Fin (n + 10) := fresh 5 (by decide)
def foundResult {n : ℕ} : Fin (n + 10) := fresh 9 (by decide)

theorem tailCode_values {w n : ℕ} (lo len found half mid equal active less zero one : Fin n)
    (values : Fin n → BitVec w) :
    (tailCode lo len found half mid equal active less zero one).eval values loResult =
      (if (values active).getLsbD 0 then
        if (values less).getLsbD 0 then values lo else values mid + values one
       else values lo) ∧
    (tailCode lo len found half mid equal active less zero one).eval values lenResult =
      (if (values active).getLsbD 0 then
        if (values equal).getLsbD 0 then values zero else
        if (values less).getLsbD 0 then values half else values len - values half - values one
       else values len) ∧
    (tailCode lo len found half mid equal active less zero one).eval values foundResult =
      (if (values active).getLsbD 0 then
        if (values equal).getLsbD 0 then values mid + values one else values found
       else values found) := by
  simp only [tailCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval,
    loResult, lenResult, foundResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3), snoc_old (n := n) (k := 4), snoc_old (n := n) (k := 5),
    snoc_old (n := n) (k := 6), snoc_old (n := n) (k := 7), snoc_old (n := n) (k := 8),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    snoc_fresh (n := n) (k := 6), snoc_fresh (n := n) (k := 7),
    snoc_fresh (n := n) (k := 8), snoc_fresh (n := n) (k := 9),
    old_zero, Nat.reduceLT, ↓reduceDIte, and_self]

def stepCode {w n N : ℕ} (keys : Vector ℤ N) (lo len found target : Fin n) : Program w n (n + 26) :=
  (beforeCode keys lo len target).append <|
    tailCode (old lo 16) (old len 16) (old found 16)
      (fresh (n := n) (k := 16) 3 (by decide)) (fresh (n := n) (k := 16) 4 (by decide))
      (fresh (n := n) (k := 16) 6 (by decide)) (fresh (n := n) (k := 16) 7 (by decide))
      (fresh (n := n) (k := 16) 15 (by decide)) (fresh (n := n) (k := 16) 0 (by decide))
      (fresh (n := n) (k := 16) 1 (by decide))

structure Words (w : ℕ) where
  lo : BitVec w
  len : BitVec w
  found : BitVec w

def wordStep {w N : ℕ} (keys : Vector ℤ N) (target : BitVec w) (s : Words w) : Words w :=
  let half := s.len / 2
  let mid := s.lo + half
  let key := (keyTable w keys).read mid
  let active := (0 : BitVec w).ult s.len
  let equal := target == key
  let less := PESS.SignedWord.less target key
  { lo := if active then (if less then s.lo else mid + 1) else s.lo
    len := if active then (if equal then 0 else if less then half else s.len - half - 1) else s.len
    found := if active then (if equal then mid + 1 else s.found) else s.found }

def stepLo {n : ℕ} : Fin (n + 26) := loResult (n := n + 16)
def stepLen {n : ℕ} : Fin (n + 26) := lenResult (n := n + 16)
def stepFound {n : ℕ} : Fin (n + 26) := foundResult (n := n + 16)

theorem stepCode_values {w n N : ℕ} (hw : 0 < w) (keys : Vector ℤ N) (lo len found target : Fin n)
    (values : Fin n → BitVec w) :
    (stepCode keys lo len found target).eval values stepLo =
      (wordStep keys (values target) ⟨values lo, values len, values found⟩).lo ∧
    (stepCode keys lo len found target).eval values stepLen =
      (wordStep keys (values target) ⟨values lo, values len, values found⟩).len ∧
    (stepCode keys lo len found target).eval values stepFound =
      (wordStep keys (values target) ⟨values lo, values len, values found⟩).found := by
  have h := tailCode_values (old lo 16) (old len 16) (old found 16)
    (fresh (n := n) (k := 16) 3 (by decide)) (fresh (n := n) (k := 16) 4 (by decide))
    (fresh (n := n) (k := 16) 6 (by decide)) (fresh (n := n) (k := 16) 7 (by decide))
    (fresh (n := n) (k := 16) 15 (by decide)) (fresh (n := n) (k := 16) 0 (by decide))
    (fresh (n := n) (k := 16) 1 (by decide)) ((beforeCode keys lo len target).eval values)
  simp only [beforeCode_old,
    beforeCode_values keys lo len target values (⟨0, by decide⟩ : Fin 8),
    beforeCode_values keys lo len target values (⟨1, by decide⟩ : Fin 8),
    beforeCode_values keys lo len target values (⟨3, by decide⟩ : Fin 8),
    beforeCode_values keys lo len target values (⟨4, by decide⟩ : Fin 8),
    beforeCode_values keys lo len target values (⟨6, by decide⟩ : Fin 8),
    beforeCode_values keys lo len target values (⟨7, by decide⟩ : Fin 8), beforeCode_less hw] at h
  simpa only [stepCode, Program.eval_append, stepLo, stepLen, stepFound,
    wordStep, preValues, Matrix.cons_val_zero, Matrix.cons_val_succ, booleanWord_lsb hw] using h

def encode (w : ℕ) (s : PESS.FixedLookupLoop.Registers) : Words w :=
  ⟨BitVec.ofNat w s.lo, BitVec.ofNat w s.len, BitVec.ofNat w s.found⟩

theorem signed_eq {w : ℕ} (hw : 0 < w) (x y : ℤ)
    (hx : PESS.SignedWord.Fits w x) (hy : PESS.SignedWord.Fits w y) :
    (PESS.SignedWord.encode w x == PESS.SignedWord.encode w y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hh := congrArg BitVec.toInt h
    simpa only [PESS.SignedWord.decode_encode hw hx, PESS.SignedWord.decode_encode hw hy] using hh
  · intro h
    exact congrArg (PESS.SignedWord.encode w) h

theorem wordStep_correct {w N : ℕ} (hw : 1 < w) (hN : N + 1 < 2 ^ w)
    (keys : Vector ℤ N) (hkeys : ∀ i : Fin N, PESS.SignedWord.Fits w keys[i])
    (target : ℤ) (htarget : PESS.SignedWord.Fits w target) (s : PESS.FixedLookupLoop.Registers)
    (hb : s.lo + s.len ≤ N) :
    wordStep keys (PESS.SignedWord.encode w target) (encode w s) =
      encode w (PESS.FixedLookupLoop.step keys target s) := by
  have hlen : s.len < 2 ^ w := by omega
  have htwo : 2 < 2 ^ w := by
    have hh : 2 ^ 1 < 2 ^ w := Nat.pow_lt_pow_right (by decide) hw
    simpa using hh
  have hactive : ((0 : BitVec w).ult (BitVec.ofNat w s.len)) = decide (0 < s.len) := by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  by_cases hz : s.len = 0
  · simp only [wordStep, encode, hactive, hz, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, PESS.FixedLookupLoop.step]
    rfl
  have hh : s.len / 2 < s.len := Nat.div_lt_self (by omega) (by decide)
  have hm : s.lo + s.len / 2 < N := by omega
  have hmw : s.lo + s.len / 2 < 2 ^ w := by omega
  have hhalf : s.len / 2 < 2 ^ w := by omega
  have hsub : s.len - s.len / 2 < 2 ^ w := by omega
  have hone : 1 < 2 ^ w := by omega
  have hdiv : (BitVec.ofNat w s.len / (2 : BitVec w)) = BitVec.ofNat w (s.len / 2) :=
    PESS.SignedWord.ofNat_div hlen htwo
  have hmid : BitVec.ofNat w s.lo + BitVec.ofNat w (s.len / 2) =
      BitVec.ofNat w (s.lo + s.len / 2) := (BitVec.ofNat_add _ _).symm
  have hread := keyTable_read keys (s.lo + s.len / 2) hm hmw
  have heq := signed_eq (by omega : 0 < w) target keys[s.lo + s.len / 2] htarget (hkeys ⟨_, hm⟩)
  have hless := PESS.SignedWord.less_encode (by omega : 0 < w) htarget (hkeys ⟨s.lo + s.len / 2, hm⟩)
  simp only [Fin.getElem_fin] at hless
  have hdiff : BitVec.ofNat w s.len - BitVec.ofNat w (s.len / 2) - (1 : BitVec w) =
      BitVec.ofNat w (s.len - s.len / 2 - 1) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ hhalf (by omega)]
    exact BitVec.ofNat_sub_ofNat_of_le _ 1 hone (by omega)
  have hplus : BitVec.ofNat w (s.lo + s.len / 2) + (1 : BitVec w) =
      BitVec.ofNat w (s.lo + s.len / 2 + 1) := (BitVec.ofNat_add _ _).symm
  have hpos : 0 < s.len := by omega
  simp only [wordStep, encode, hdiv, hmid, hread, hactive, heq, hless,
    hdiff, hplus, hpos, decide_true, ↓reduceIte, decide_eq_true_eq,
    PESS.FixedLookupLoop.step, hz, PESS.FixedLookupLoop.entry, hm, ↓reduceDIte]
  split_ifs <;> rfl

end PESS.FixedLookupWordProgram
