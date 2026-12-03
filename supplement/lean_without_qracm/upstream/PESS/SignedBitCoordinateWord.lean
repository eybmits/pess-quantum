module

public import PESS.CompactWordArithmetic

@[expose] public section

/-! Literal word evaluation of signed bit coefficients on mixed-radix coordinates. -/

namespace PESS.SignedBitCoordinateWord

open PESS.TableWordProgram PESS.SignedWordProgram

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

def bitAccumulateCode {w n : ℕ} (bit : ℕ) (weight : ℤ) (digit accumulator : Fin n) :
    Program w n (n + 6) :=
  .step (.arithmetic (.const (BitVec.ofNat w (2 ^ bit)))) <|
  .step (.arithmetic (.divide (old digit 1) (fresh (n := n) (k := 1) 0 (by decide)))) <|
  .step (.arithmetic (.const (PESS.SignedWord.encode w weight))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 4) 1 (by decide))
    (fresh (n := n) (k := 4) 2 (by decide)) (fresh (n := n) (k := 4) 3 (by decide)))) <|
  .step (.arithmetic (.add (old accumulator 5) (fresh (n := n) (k := 5) 4 (by decide)))) <|
  .done _

def bitResult {n : ℕ} : Fin (n + 6) := fresh 5 (by decide)

theorem bitAccumulate_value {w n : ℕ} (hw : 0 < w) (bit : ℕ) (weight : ℤ)
    (digit accumulator : Fin n) (values : Fin n → BitVec w) (x : ℕ) (A : ℤ)
    (hx : x < 2 ^ w) (hb : 2 ^ bit < 2 ^ w)
    (hd : values digit = BitVec.ofNat w x) (ha : values accumulator = PESS.SignedWord.encode w A) :
    (bitAccumulateCode bit weight digit accumulator).eval values bitResult =
      PESS.SignedWord.encode w (A + if x.testBit bit then weight else 0) := by
  simp only [bitAccumulateCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, bitResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3), snoc_old (n := n) (k := 4),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    snoc_fresh (n := n) (k := 4), snoc_fresh (n := n) (k := 5),
    old_zero, Nat.reduceLT, ↓reduceDIte]
  rw [hd, ha, CompactWordArithmetic.div_ofNat x (2 ^ bit) hx hb]
  have ht : (BitVec.ofNat w (x / 2 ^ bit)).getLsbD 0 = x.testBit bit := by
    rw [BitVec.getLsbD_ofNat]
    simp only [hw, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.zero_add]
  rw [ht]
  cases x.testBit bit <;> simp [PESS.SignedWord.encode, ← BitVec.ofInt_add]

structure Term where
  place : ℕ
  radix : ℕ
  bit : ℕ
  weight : ℤ

def Term.value (term : Term) (rank : ℕ) : ℤ :=
  if (rank / term.place % term.radix).testBit term.bit then term.weight else 0

def accumulateCode {w n : ℕ} (term : Term) (rank accumulator : Fin n) : Program w n (n + 10) :=
  (CompactWordArithmetic.digitCode term.place term.radix rank).append
    (bitAccumulateCode term.bit term.weight CompactWordArithmetic.digitResult (old accumulator 4))

def result {n : ℕ} : Fin (n + 10) := bitResult (n := n + 4)

theorem accumulate_value {w n : ℕ} (hw : 0 < w) (term : Term) (rank accumulator : Fin n)
    (values : Fin n → BitVec w) (r : ℕ) (A : ℤ) (hr : r < 2 ^ w)
    (hp : term.place < 2 ^ w) (hd : term.radix < 2 ^ w) (hb : 2 ^ term.bit < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) (ha : values accumulator = PESS.SignedWord.encode w A) :
    (accumulateCode term rank accumulator).eval values result =
      PESS.SignedWord.encode w (A + term.value r) := by
  have hc := CompactWordArithmetic.digitCode_value term.place term.radix rank values r hr hp hd hv
  have hx : r / term.place % term.radix < 2 ^ w :=
    ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans_lt hr
  have hacc := (CompactWordArithmetic.digitCode (w := w) term.place term.radix rank).eval_prefix values accumulator
  have he : Fin.castLE (CompactWordArithmetic.digitCode (w := w) term.place term.radix rank).le accumulator =
      old accumulator 4 := Fin.ext rfl
  rw [he] at hacc
  simpa only [accumulateCode, Program.eval_append, result, Term.value] using
    bitAccumulate_value hw term.bit term.weight CompactWordArithmetic.digitResult (old accumulator 4)
      ((CompactWordArithmetic.digitCode term.place term.radix rank).eval values)
      (r / term.place % term.radix) A hx hb hc (hacc.trans ha)

def value (terms : List Term) (r : ℕ) : ℤ := (terms.map (fun term => term.value r)).sum

def build {w n : ℕ} (terms : List Term) (rank : Fin n) : CompactWordArithmetic.Code w n :=
  match terms with
  | [] => ⟨n + 1, .single (.arithmetic (.const 0)), Fin.last n⟩
  | term :: rest =>
      let tail := build rest rank
      ⟨tail.out + 10, tail.code.append
        (accumulateCode term (Fin.castLE tail.code.le rank) tail.result), result⟩

theorem build_value {w n : ℕ} (hw : 0 < w) (terms : List Term) (rank : Fin n)
    (values : Fin n → BitVec w) (r : ℕ) (hr : r < 2 ^ w)
    (hterms : ∀ term ∈ terms, term.place < 2 ^ w ∧ term.radix < 2 ^ w ∧ 2 ^ term.bit < 2 ^ w)
    (hv : values rank = BitVec.ofNat w r) :
    (build terms rank).code.eval values (build terms rank).result = PESS.SignedWord.encode w (value terms r) := by
  induction terms with
  | nil => simp [build, Program.single, Program.eval, Op.eval,
      PESS.WordArithmeticProgram.Op.eval, value, PESS.SignedWord.encode]
  | cons term rest ih =>
      have ht := ih (fun t ht => hterms t (List.mem_cons_of_mem term ht))
      have hi := hterms term (List.mem_cons_self)
      have hp := (build (w := w) rest rank).code.eval_prefix values rank
      have he := accumulate_value hw term (Fin.castLE (build rest rank).code.le rank)
        (build rest rank).result ((build rest rank).code.eval values) r (value rest r)
        hr hi.1 hi.2.1 hi.2.2 (hp.trans hv) ht
      simpa only [build, Program.eval_append, value, List.map_cons, List.sum_cons,
        Int.add_comm] using he

theorem build_steps {w n : ℕ} (terms : List Term) (rank : Fin n) :
    (build (w := w) terms rank).code.steps = 10 * terms.length + 1 := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
      simp only [build, Program.steps_append, ih, accumulateCode, CompactWordArithmetic.digitCode,
        bitAccumulateCode, Program.steps, List.length_cons]
      omega

theorem build_records {w n : ℕ} (terms : List Term) (rank : Fin n) :
    (build (w := w) terms rank).code.capturedRecords = 0 := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
      simp [build, Program.capturedRecords_append, ih, accumulateCode,
        CompactWordArithmetic.digitCode, bitAccumulateCode, Program.capturedRecords, Op.capturedRecords]

end PESS.SignedBitCoordinateWord
