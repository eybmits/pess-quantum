module

public import PESS.DirectBitRank
public import PESS.CompactBoundaryWord
public import PESS.CompactWordPredicate

@[expose] public section

/-! Complete direct-pair word program: explicit ranks, signed keys, lookup and recovery checks. -/

namespace PESS.DirectWordProgram

open PESS.TableWordProgram PESS.SignedWordProgram

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

structure Data (N : ℕ) where
  rightSize : ℕ
  size : ℕ
  fullTerms : List SignedBitCoordinateWord.Term
  rightTerms : List SignedBitCoordinateWord.Term
  rankItems : List CompactWordArithmetic.Item
  keys : Vector ℤ N
  boundary : Vector ℕ N
  leftRanks : Vector ℕ N
  boundaryPlace : ℕ
  boundaryRadix : ℕ
  lowSize : ℕ
  digitSize : ℕ

def queryKey {N : ℕ} (D : Data N) (r : ℕ) : ℤ :=
  SignedBitCoordinateWord.value D.fullTerms (r / D.rightSize) -
    SignedBitCoordinateWord.value D.rightTerms (r % D.rightSize)

def rightRankValue {N : ℕ} (D : Data N) (r : ℕ) : ℕ :=
  CompactWordArithmetic.sumValue D.rankItems (r % D.rightSize)

def rightDigit {N : ℕ} (D : Data N) (r : ℕ) : ℕ :=
  (r % D.rightSize) / D.boundaryPlace % D.boundaryRadix

def index {N : ℕ} (D : Data N) (r : ℕ) : Option (Fin N) :=
  (FixedLookup.lookup (fun i : Fin N => D.keys[i]) (queryKey D r)).index

def predicate {N : ℕ} (D : Data N) (r t : ℕ) : Bool :=
  ((decide (r < D.size) && decide (t = 0)) &&
    ((index D r).map (fun i => decide (D.boundary[i] + D.lowSize * rightDigit D r < D.digitSize) &&
      decide (r / D.rightSize ≠ D.leftRanks[i] + rightRankValue D r))).getD false)

def splitCode {w n : ℕ} (R : ℕ) (rank : Fin n) : Program w n (n + 3) :=
  .step (.arithmetic (.const (BitVec.ofNat w R))) <|
  .step (.arithmetic (.divide (old rank 1) (fresh (n := n) (k := 1) 0 (by decide)))) <|
  .step (.arithmetic (.remainder (old rank 2) (fresh (n := n) (k := 2) 0 (by decide)))) <|
  .done _

def fullRegister {n : ℕ} : Fin (n + 3) := fresh 1 (by decide)
def rightRegister {n : ℕ} : Fin (n + 3) := fresh 2 (by decide)

theorem splitCode_values {w n : ℕ} (R r : ℕ) (rank : Fin n) (values : Fin n → BitVec w)
    (hR : R < 2 ^ w) (hr : r < 2 ^ w) (hv : values rank = BitVec.ofNat w r) :
    (splitCode R rank).eval values fullRegister = BitVec.ofNat w (r / R) ∧
    (splitCode R rank).eval values rightRegister = BitVec.ofNat w (r % R) := by
  simp only [splitCode, Program.eval, Op.eval, WordArithmeticProgram.Op.eval, fullRegister, rightRegister,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1), snoc_fresh (n := n) (k := 2),
    old_zero, Nat.reduceLT, ↓reduceDIte]
  rw [hv, CompactWordArithmetic.div_ofNat r R hr hR, CompactWordArithmetic.mod_ofNat r R hr hR]
  exact ⟨rfl, rfl⟩

def distinctCode {w n N : ℕ} (leftRanks : Vector ℕ N) (rank rightValue found flag : Fin n) :
    Program w n (n + 5) :=
  .step (.read (RankRecoveryWordProgram.rankTable w leftRanks) found) <|
  .step (.arithmetic (.add (fresh (n := n) (k := 1) 0 (by decide)) (old rightValue 1))) <|
  .step (.arithmetic (.equal (old rank 2) (fresh (n := n) (k := 2) 1 (by decide)))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 4) 2 (by decide))
    (fresh (n := n) (k := 4) 3 (by decide)) (old flag 4))) <|
  .done _

def distinctResult {n : ℕ} : Fin (n + 5) := fresh 4 (by decide)

theorem distinctCode_value {w n N : ℕ} (hw : 0 < w) (leftRanks : Vector ℕ N)
    (rank rightValue found flag : Fin n) (values : Fin n → BitVec w) :
    ((distinctCode leftRanks rank rightValue found flag).eval values distinctResult).getLsbD 0 =
      (!(values rank == (RankRecoveryWordProgram.rankTable w leftRanks).read (values found) + values rightValue) &&
        (values flag).getLsbD 0) := by
  simp only [distinctCode, Program.eval, Op.eval, WordArithmeticProgram.Op.eval, distinctResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_old (n := n) (k := 3),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1), snoc_fresh (n := n) (k := 2),
    snoc_fresh (n := n) (k := 3), snoc_fresh (n := n) (k := 4),
    old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw]
  cases values rank == (RankRecoveryWordProgram.rankTable w leftRanks).read (values found) + values rightValue <;>
    simp [hw]

theorem distinctCode_correct {w n N : ℕ} (hw : 0 < w) (leftRanks : Vector ℕ N)
    (x A : ℕ) (hx : x < 2 ^ w) (hN : N + 1 < 2 ^ w)
    (hsum : ∀ i : Fin N, leftRanks[i] + A < 2 ^ w)
    (foundValue : Option (Fin N)) (p : Fin N → Bool)
    (rank rightValue found flag : Fin n) (values : Fin n → BitVec w)
    (hr : values rank = BitVec.ofNat w x) (ha : values rightValue = BitVec.ofNat w A)
    (hf : values found = BitVec.ofNat w (FixedLookupLoop.encodedIndex foundValue))
    (hp : (values flag).getLsbD 0 = (foundValue.map p).getD false) :
    ((distinctCode leftRanks rank rightValue found flag).eval values distinctResult).getLsbD 0 =
      (foundValue.map (fun i => p i && decide (x ≠ leftRanks[i] + A))).getD false := by
  rw [distinctCode_value hw, hr, ha, hf, hp, RankRecoveryWordProgram.rankTable_read leftRanks hN]
  cases foundValue with
  | none => simp
  | some i =>
      simp only [Option.map_some, Option.getD_some, ← BitVec.ofNat_add]
      rw [RankRecoveryWordProgram.nat_eq x (leftRanks[i] + A) hx (hsum i)]
      by_cases he : x = leftRanks[i] + A <;> simp [he, Bool.and_comm]

def rankRegister : Fin 2 := 0
def tagRegister : Fin 2 := 1

structure Stages (w N : ℕ) (D : Data N) where
  out : ℕ
  code : Program w 2 out
  full : Fin out
  right : Fin out
  found : Fin out

/-- First half of the direct predicate, through the actual logarithmic lookup. -/
def lookupStage {N : ℕ} (w : ℕ) (D : Data N) : Stages w N D :=
  let s := splitCode D.rightSize (w := w) rankRegister
  let x := SignedBitCoordinateWord.build D.fullTerms (w := w) (fullRegister (n := 2))
  let y := SignedBitCoordinateWord.build D.rightTerms (w := w) (Fin.castLE x.code.le rightRegister)
  let minus := Program.single (w := w) (.arithmetic (.subtract (Fin.castLE y.code.le x.result) y.result))
  let firstCode := (s.append x.code).append y.code |>.append minus
  let l := FixedLookupWordExecution.lookupCode w D.keys (Fin.last y.out)
  let code := firstCode.append l.code
  ⟨l.out, code, Fin.castLE l.code.le (Fin.castLE minus.le (Fin.castLE y.code.le (Fin.castLE x.code.le fullRegister))),
    Fin.castLE l.code.le (Fin.castLE minus.le (Fin.castLE y.code.le (Fin.castLE x.code.le rightRegister))), l.result⟩

structure Ranges {N : ℕ} (w : ℕ) (D : Data N) (r t : ℕ) : Prop where
  width : 1 < w
  rightSize : D.rightSize < 2 ^ w
  size : D.size < 2 ^ w
  rank : r < 2 ^ w
  tag : t < 2 ^ w
  table : N + 1 < 2 ^ w
  fullTerms : ∀ term ∈ D.fullTerms, term.place < 2 ^ w ∧ term.radix < 2 ^ w ∧ 2 ^ term.bit < 2 ^ w
  rightTerms : ∀ term ∈ D.rightTerms, term.place < 2 ^ w ∧ term.radix < 2 ^ w ∧ 2 ^ term.bit < 2 ^ w
  items : ∀ item ∈ D.rankItems, item.place < 2 ^ w ∧ item.radix < 2 ^ w
  keys : ∀ i : Fin N, SignedWord.Fits w D.keys[i]
  target : SignedWord.Fits w (queryKey D r)
  boundaryPlace : D.boundaryPlace < 2 ^ w
  boundaryRadix : D.boundaryRadix < 2 ^ w
  digitSize : D.digitSize < 2 ^ w
  boundarySum : ∀ i : Fin N, D.boundary[i] + D.lowSize * rightDigit D r < 2 ^ w
  recoveredRank : ∀ i : Fin N, D.leftRanks[i] + rightRankValue D r < 2 ^ w

theorem lookupStage_correct {N w : ℕ} (D : Data N) (r t : ℕ) (hs : Ranges w D r t) :
    let s := lookupStage w D
    let values := s.code.eval (CompactWordPredicate.inputs w r t)
    values s.full = BitVec.ofNat w (r / D.rightSize) ∧
    values s.right = BitVec.ofNat w (r % D.rightSize) ∧
    values s.found = BitVec.ofNat w (FixedLookupLoop.encodedIndex (index D r)) := by
  let initial := CompactWordPredicate.inputs w r t
  let s := splitCode D.rightSize (w := w) rankRegister
  let x := SignedBitCoordinateWord.build D.fullTerms (w := w) (fullRegister (n := 2))
  let y := SignedBitCoordinateWord.build D.rightTerms (w := w) (Fin.castLE x.code.le rightRegister)
  let minus := Program.single (w := w) (.arithmetic (.subtract (Fin.castLE y.code.le x.result) y.result))
  let firstCode := (s.append x.code).append y.code |>.append minus
  let l := FixedLookupWordExecution.lookupCode w D.keys (Fin.last y.out)
  have hv := splitCode_values D.rightSize r rankRegister initial hs.rightSize hs.rank rfl
  have hxr : r / D.rightSize < 2 ^ w := (Nat.div_le_self _ _).trans_lt hs.rank
  have hrr : r % D.rightSize < 2 ^ w := (Nat.mod_le _ _).trans_lt hs.rank
  have hx := SignedBitCoordinateWord.build_value (lt_trans (by decide) hs.width : 0 < w) D.fullTerms fullRegister
    (s.eval initial) (r / D.rightSize) hxr hs.fullTerms hv.1
  have hyr : x.code.eval (s.eval initial) (Fin.castLE x.code.le rightRegister) =
      BitVec.ofNat w (r % D.rightSize) := (x.code.eval_prefix _ _).trans hv.2
  have hy := SignedBitCoordinateWord.build_value (lt_trans (by decide) hs.width : 0 < w) D.rightTerms
    (Fin.castLE x.code.le rightRegister) (x.code.eval (s.eval initial)) (r % D.rightSize) hrr hs.rightTerms hyr
  have hxkeep := y.code.eval_prefix (x.code.eval (s.eval initial)) x.result
  have hm : firstCode.eval initial (Fin.last y.out) = SignedWord.encode w (queryKey D r) := by
    simp only [firstCode, Program.eval_append, minus, Program.single, Program.eval, Op.eval,
      WordArithmeticProgram.Op.eval, Fin.snoc_last]
    rw [hxkeep, hx, hy, SignedWord.encode_sub]
    rfl
  have hl := FixedLookupWordExecution.lookupCode_correct hs.width hs.table D.keys hs.keys
    (Fin.last y.out) (firstCode.eval initial) (queryKey D r) hs.target hm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [lookupStage, Program.eval_append, Program.eval_prefix]
    exact hv.1
  · simp only [lookupStage, Program.eval_append, Program.eval_prefix]
    exact hv.2
  · simpa only [lookupStage, firstCode, Program.eval_append, s, x, y, minus, l, initial, index] using hl

def code {N : ℕ} (w : ℕ) (D : Data N) : CompactWordArithmetic.Code w 2 :=
  let first := lookupStage w D
  let sum := CompactWordArithmetic.build D.rankItems (w := w) first.right
  let digit := CompactWordArithmetic.digitCode D.boundaryPlace D.boundaryRadix (w := w)
    (Fin.castLE sum.code.le first.right)
  let mid := sum.code.append digit
  let boundary := CompactBoundaryWord.code D.boundary D.lowSize D.digitSize (w := w)
    CompactWordArithmetic.digitResult (Fin.castLE mid.le first.found)
  let mid := mid.append boundary
  let distinct := distinctCode D.leftRanks (w := w) (Fin.castLE mid.le first.full)
    (Fin.castLE boundary.le (Fin.castLE digit.le sum.result))
    (Fin.castLE mid.le first.found) CompactBoundaryWord.result
  let body := first.code.append (mid.append distinct)
  let guard := CompactBoundaryWord.guardCode D.size none (w := w)
    (Fin.castLE body.le rankRegister) (Fin.castLE body.le tagRegister) distinctResult
  ⟨sum.out + 4 + 9 + 5 + 11, body.append guard, CompactBoundaryWord.guardResult⟩

theorem code_correct {N w : ℕ} (D : Data N) (r t : ℕ) (hs : Ranges w D r t) :
    (((code w D).code.eval (CompactWordPredicate.inputs w r t)) (code w D).result).getLsbD 0 =
      predicate D r t := by
  let initial := CompactWordPredicate.inputs w r t
  let first := lookupStage w D
  let sum := CompactWordArithmetic.build D.rankItems (w := w) first.right
  let digit := CompactWordArithmetic.digitCode D.boundaryPlace D.boundaryRadix (w := w)
    (Fin.castLE sum.code.le first.right)
  let mid₁ := sum.code.append digit
  let boundary := CompactBoundaryWord.code D.boundary D.lowSize D.digitSize (w := w)
    CompactWordArithmetic.digitResult (Fin.castLE mid₁.le first.found)
  let mid₂ := mid₁.append boundary
  let distinct := distinctCode D.leftRanks (w := w) (Fin.castLE mid₂.le first.full)
    (Fin.castLE boundary.le (Fin.castLE digit.le sum.result))
    (Fin.castLE mid₂.le first.found) CompactBoundaryWord.result
  let body := first.code.append (mid₂.append distinct)
  have hw : 0 < w := lt_trans (by decide) hs.width
  have hfirst := lookupStage_correct D r t hs
  change first.code.eval initial first.full = _ ∧ first.code.eval initial first.right = _ ∧
    first.code.eval initial first.found = _ at hfirst
  have hxr : r / D.rightSize < 2 ^ w := (Nat.div_le_self _ _).trans_lt hs.rank
  have hrr : r % D.rightSize < 2 ^ w := (Nat.mod_le _ _).trans_lt hs.rank
  have hsum := CompactWordArithmetic.build_value D.rankItems first.right (first.code.eval initial)
    (r % D.rightSize) hrr hs.items hfirst.2.1
  have hright : sum.code.eval (first.code.eval initial) (Fin.castLE sum.code.le first.right) =
      BitVec.ofNat w (r % D.rightSize) := (sum.code.eval_prefix _ _).trans hfirst.2.1
  have hdigit := CompactWordArithmetic.digitCode_value D.boundaryPlace D.boundaryRadix
    (Fin.castLE sum.code.le first.right) (sum.code.eval (first.code.eval initial))
    (r % D.rightSize) hrr hs.boundaryPlace hs.boundaryRadix hright
  have hfound : mid₁.eval (first.code.eval initial) (Fin.castLE mid₁.le first.found) =
      BitVec.ofNat w (FixedLookupLoop.encodedIndex (index D r)) :=
    (mid₁.eval_prefix _ _).trans hfirst.2.2
  have hb := CompactBoundaryWord.code_correct hw D.boundary D.lowSize D.digitSize (rightDigit D r)
    hs.table hs.digitSize hs.boundarySum (index D r) CompactWordArithmetic.digitResult
    (Fin.castLE mid₁.le first.found) (mid₁.eval (first.code.eval initial))
    (by simpa only [mid₁, Program.eval_append, rightDigit] using hdigit) hfound
  have hkeepX : mid₂.eval (first.code.eval initial) (Fin.castLE mid₂.le first.full) =
      BitVec.ofNat w (r / D.rightSize) := (mid₂.eval_prefix _ _).trans hfirst.1
  have hkeepFound : mid₂.eval (first.code.eval initial) (Fin.castLE mid₂.le first.found) =
      BitVec.ofNat w (FixedLookupLoop.encodedIndex (index D r)) :=
    (mid₂.eval_prefix _ _).trans hfirst.2.2
  have hkeepSum : mid₂.eval (first.code.eval initial)
      (Fin.castLE boundary.le (Fin.castLE digit.le sum.result)) = BitVec.ofNat w (rightRankValue D r) := by
    simp only [mid₂, mid₁, Program.eval_append, Program.eval_prefix]
    exact hsum
  have hdistinct := distinctCode_correct hw D.leftRanks (r / D.rightSize) (rightRankValue D r)
    hxr hs.table hs.recoveredRank (index D r)
    (fun i => decide (D.boundary[i] + D.lowSize * rightDigit D r < D.digitSize))
    (Fin.castLE mid₂.le first.full) (Fin.castLE boundary.le (Fin.castLE digit.le sum.result))
    (Fin.castLE mid₂.le first.found) CompactBoundaryWord.result (mid₂.eval (first.code.eval initial))
    hkeepX hkeepSum hkeepFound (by simpa only [mid₂, Program.eval_append] using hb)
  have hguard := CompactBoundaryWord.guard_correct hw D.size r t none hs.size hs.rank hs.tag
    (by simp) (Fin.castLE body.le rankRegister) (Fin.castLE body.le tagRegister) distinctResult
    (body.eval initial) (body.eval_prefix initial rankRegister) (body.eval_prefix initial tagRegister)
  have hflag : (body.eval initial distinctResult).getLsbD 0 =
      ((index D r).map (fun i => decide (D.boundary[i] + D.lowSize * rightDigit D r < D.digitSize) &&
        decide (r / D.rightSize ≠ D.leftRanks[i] + rightRankValue D r))).getD false := by
    simpa only [body, Program.eval_append] using hdistinct
  rw [hflag] at hguard
  simpa only [code, Program.eval_append, initial, first, sum, digit, mid₁, boundary, mid₂,
    distinct, body, predicate, Option.map_none, Option.getD_none, Bool.not_false, Bool.true_and] using hguard

theorem lookupStage_steps {N : ℕ} (w : ℕ) (D : Data N) :
    (lookupStage w D).code.steps =
      10 * (D.fullTerms.length + D.rightTerms.length) + 26 * (N.log2 + 1) + 9 := by
  simp only [lookupStage, Program.steps_append, splitCode, Program.steps,
    SignedBitCoordinateWord.build_steps, Program.single, FixedLookupWordExecution.lookupCode_steps]
  omega

theorem code_steps {N : ℕ} (w : ℕ) (D : Data N) :
    (code w D).code.steps =
      10 * (D.fullTerms.length + D.rightTerms.length) + 7 * D.rankItems.length +
        26 * (N.log2 + 1) + 39 := by
  simp only [code, Program.steps_append, lookupStage_steps, CompactWordArithmetic.build_steps,
    CompactWordArithmetic.digitCode, CompactBoundaryWord.code, distinctCode,
    CompactBoundaryWord.guardCode, Program.steps]
  omega

end PESS.DirectWordProgram
