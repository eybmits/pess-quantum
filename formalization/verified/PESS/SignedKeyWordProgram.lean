module

public import PESS.BinWordDecoder
public import PESS.FixedPredicateExecution

@[expose] public section

/-! Native arithmetic accumulation of the signed key from the decoded choice bits. -/

namespace PESS.SignedKeyWordProgram

open PESS.TableWordProgram PESS.SignedWordProgram PESS.CountingBitAdditive

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

/-- The decoder's choice bit is `true` for its zero-bit branch. -/
def contribution {w : ℕ} (weight : ℤ) (choice : BitVec w) : ℤ :=
  if choice.getLsbD 0 then 0 else weight

def accumulateCode {w n : ℕ} (weight : ℤ) (choice accumulator : Fin n) :
    PESS.TableWordProgram.Program w n (n + 4) :=
  .step (.arithmetic (.const (PESS.SignedWord.encode w weight))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (old choice 2) (fresh (n := n) (k := 2) 1 (by decide))
    (fresh (n := n) (k := 2) 0 (by decide)))) <|
  .step (.arithmetic (.add (old accumulator 3) (fresh (n := n) (k := 3) 2 (by decide)))) <|
  .done _

def accumulatorResult {n : ℕ} : Fin (n + 4) := fresh 3 (by decide)

theorem accumulate_value {w n : ℕ} (weight : ℤ) (choice accumulator : Fin n)
    (values : Fin n → BitVec w) :
    (accumulateCode weight choice accumulator).eval values accumulatorResult =
      values accumulator + PESS.SignedWord.encode w (contribution weight (values choice)) := by
  simp only [accumulateCode, PESS.TableWordProgram.Program.eval, PESS.TableWordProgram.Op.eval,
    PESS.WordArithmeticProgram.Op.eval, accumulatorResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    old_zero, Nat.reduceLT, ↓reduceDIte]
  cases h : (values choice).getLsbD 0 <;> simp [h, contribution, PESS.SignedWord.encode]

structure Code (w n : ℕ) where
  out : ℕ
  code : PESS.TableWordProgram.Program w n out
  result : Fin out

def sumValue {w n : ℕ} (values : Fin n → BitVec w) : List (ℤ × Fin n) → ℤ
  | [] => 0
  | (weight, choice) :: rest => sumValue values rest + contribution weight (values choice)

def build {w n : ℕ} : List (ℤ × Fin n) → Code w n
  | [] => ⟨n + 1, .single (.arithmetic (.const 0)), Fin.last n⟩
  | (weight, choice) :: rest =>
      let tail := build rest
      ⟨tail.out + 4, tail.code.append
        (accumulateCode weight (Fin.castLE tail.code.le choice) tail.result), accumulatorResult⟩

theorem build_value {w n : ℕ} (items : List (ℤ × Fin n)) (values : Fin n → BitVec w) :
    (build items).code.eval values (build items).result = PESS.SignedWord.encode w (sumValue values items) := by
  induction items with
  | nil => simp [build, PESS.TableWordProgram.Program.single, PESS.TableWordProgram.Program.eval,
      PESS.TableWordProgram.Op.eval, PESS.WordArithmeticProgram.Op.eval, sumValue, PESS.SignedWord.encode]
  | cons a items ih =>
      rcases a with ⟨weight, choice⟩
      simp only [build, PESS.TableWordProgram.Program.eval_append, accumulate_value,
        PESS.TableWordProgram.Program.eval_prefix, ih, sumValue]
      exact PESS.SignedWord.encode_add w _ _

theorem build_steps {w n : ℕ} (items : List (ℤ × Fin n)) :
    (build (w := w) items).code.steps = 4 * items.length + 1 := by
  induction items with
  | nil => rfl
  | cons a items ih =>
      rcases a with ⟨weight, choice⟩
      simp only [build, PESS.TableWordProgram.Program.steps_append, ih,
        accumulateCode, PESS.TableWordProgram.Program.steps, List.length_cons]
      omega

theorem build_capturedRecords {w n : ℕ} (items : List (ℤ × Fin n)) :
    (build (w := w) items).code.capturedRecords = 0 := by
  induction items with
  | nil => rfl
  | cons a items ih =>
      rcases a with ⟨weight, choice⟩
      simp [build, PESS.TableWordProgram.Program.capturedRecords_append, ih,
        accumulateCode, PESS.TableWordProgram.Program.capturedRecords, PESS.TableWordProgram.Op.capturedRecords]

theorem sumValue_placeKey {w n : ℕ} (d : List (Bool × ℤ)) (choices : List (Fin n))
    (values : Fin n → BitVec w) :
    sumValue values ((d.map Prod.snd).zip choices) =
      placeKey d (PESS.UnrankWordExecution.bits values choices) := by
  induction d generalizing choices with
  | nil => simp [sumValue, placeKey]
  | cons a d ih =>
      cases choices with
      | nil => simp [sumValue, placeKey, PESS.UnrankWordExecution.bits]
      | cons c choices =>
          simp only [List.map_cons, List.zip_cons_cons, sumValue, PESS.UnrankWordExecution.bits,
            List.map_cons, placeKey]
          rw [ih]
          cases h : (values c).getLsbD 0 <;>
            simp [contribution, h, Int.add_comm, PESS.UnrankWordExecution.bits]

theorem placeKey_append (d e : List (Bool × ℤ)) (word : List Bool) :
    placeKey (d ++ e) word = placeKey d (word.take d.length) + placeKey e (word.drop d.length) := by
  induction d generalizing word with
  | nil => simp [placeKey]
  | cons a d ih =>
      cases word with
      | nil => cases e <;> simp [placeKey]
      | cons b word =>
          simp [placeKey, ih, add_assoc]

/-- Parsing and re-encoding a complete decoded bit word preserves its signed key. -/
theorem parsed_key {p : ℕ} (program : PESS.CountingBitAdditive.Program) (word : List Bool)
    (hlen : word.length = PESS.CountingResource.programBits program) :
    listKey program ((PESS.CountingEncoding.parseBits (reduced p program) word).map PESS.CountingDigits.value) =
      placeKey program.flatten word := by
  induction program generalizing word with
  | nil => simp [listKey, placeKey]
  | cons d ds ih =>
      have hlen' : word.length = d.length + PESS.CountingResource.programBits ds := by
        simpa only [PESS.CountingResource.programBits, List.map_cons, List.sum_cons] using hlen
      have ht : (word.take d.length).length = d.length := by
        simp only [List.length_take]
        omega
      have hd : (word.drop d.length).length = PESS.CountingResource.programBits ds := by
        simp only [List.length_drop]
        omega
      have he := PESS.CountingEncoding.encodeBits_value_inverse (word.take d.length)
      rw [ht] at he
      simp only [reduced, List.map_cons, PESS.CountingEncoding.parseBits, List.length_map,
        listKey, List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.flatten_cons]
      rw [he, placeKey_append]
      exact congrArg (placeKey d (word.take d.length) + ·) (ih (word.drop d.length) hd)

end PESS.SignedKeyWordProgram
