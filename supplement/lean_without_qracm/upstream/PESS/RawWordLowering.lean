module

public import PESS.RawProgram
public import PESS.SignedWordProgram
public import PESS.WordArithmeticNative

@[expose] public section

/-!
# Signed integer source programs lowered to finite native arithmetic

The source program has independent unbounded integer semantics. Lowering
allocates explicit temporary registers and uses only unsigned word
instructions. Signed comparison and floor division have explicit range
contracts; all other arithmetic preserves the two's-complement encoding.
-/

namespace PESS.RawWordLowering

open WordArithmeticProgram SignedWordProgram

set_option maxHeartbeats 3000000

/-- Precisely the premises required by operations that observe signed values. -/
def OpSafe {n : ℕ} (w : ℕ) (op : RawProgram.Op n) (values : Fin n → ℤ) : Prop :=
  match op with
  | .divide i j | .remainder i j =>
    SignedWord.Fits w (values i) ∧ 0 < values j ∧ values j < (2 : ℤ) ^ w
  | .less i j => SignedWord.Fits w (values i) ∧ SignedWord.Fits w (values j)
  | _ => True

/-- The contract follows the actual execution trace, including intermediate values. -/
def SafeTrace {n m : ℕ} (w : ℕ) : RawProgram.Program n m → (Fin n → ℤ) → Prop
  | .done _, _ => True
  | .step op rest, values => OpSafe w op values ∧ SafeTrace w rest (RawProgram.extend values (op.eval values))

structure Block (w n : ℕ) where
  out : ℕ
  code : Program w n out
  result : Fin out

def Block.single {w n : ℕ} (op : Op w n) : Block w n := ⟨n + 1, .single op, Fin.last n⟩

def remainderCode {w n : ℕ} (x d : Fin n) : Program w n (n + 13) :=
  (floorCode x d).append <|
    .step (.multiply (fresh (n := n) (k := 11) 10 (by decide)) (old d 11)) <|
    .step (.subtract (old x 12) (fresh (n := n) (k := 12) 11 (by decide))) <|
    .done _

theorem remainderCode_value {w n : ℕ} (hw : 0 < w) (x d : Fin n) (values : Fin n → BitVec w) :
    (remainderCode x d).eval values (Fin.last (n + 12)) =
      values x - SignedWord.floorDivide (values x) (values d) * values d := by
  rw [remainderCode, Program.eval_append]
  simp only [Program.eval, Op.eval, Fin.snoc_last]
  have hx := (floorCode (w := w) x d).eval_prefix values x
  have hd := (floorCode (w := w) x d).eval_prefix values d
  have hf := floorCode_value hw x d values
  simp only [snoc_old (n := n) (k := 11), snoc_fresh (n := n) (k := 11),
    Nat.lt_irrefl, ↓reduceDIte]
  change (floorCode x d).eval values (Fin.castLE (floorCode (w := w) x d).le x) -
    (floorCode x d).eval values (Fin.last (n + 10)) *
    (floorCode x d).eval values (Fin.castLE (floorCode (w := w) x d).le d) = _
  rw [hx, hd, hf]

@[simp] theorem remainderCode_steps {w n : ℕ} (x d : Fin n) :
    (remainderCode (w := w) x d).steps = 13 := by
  simp [remainderCode, Program.steps_append, Program.steps]

def lowerOp {w n m : ℕ} (op : RawProgram.Op n) (registers : Fin n → Fin m) : Block w m :=
  match op with
  | .const z => .single (.const (SignedWord.encode w z))
  | .copy i => .single (.copy (registers i))
  | .add i j => .single (.add (registers i) (registers j))
  | .subtract i j => .single (.subtract (registers i) (registers j))
  | .multiply i j => .single (.multiply (registers i) (registers j))
  | .divide i j => ⟨m + 11, floorCode (registers i) (registers j), Fin.last (m + 10)⟩
  | .remainder i j => ⟨m + 13, remainderCode (registers i) (registers j), Fin.last (m + 12)⟩
  | .less i j => ⟨m + 8, lessCode (registers i) (registers j), Fin.last (m + 7)⟩
  | .select c i j => .single (.select (registers c) (registers i) (registers j))

theorem lowerOp_steps {w n m : ℕ} (op : RawProgram.Op n) (registers : Fin n → Fin m) :
    (lowerOp (w := w) op registers).code.steps ≤ 13 := by
  cases op <;> simp [lowerOp, Block.single, Program.single, Program.steps]

theorem encode_parity {w : ℕ} (hw : 0 < w) (z : ℤ) :
    (SignedWord.encode w z).getLsbD 0 = decide (z % 2 = 1) := by
  have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ w := dvd_pow_self 2 (Nat.ne_of_gt hw)
  have hmod : (z % (2 : ℤ) ^ w).toNat % 2 = (z % 2).toNat := by
    calc
      _ = ((z % (2 : ℤ) ^ w) % 2).toNat := by
        simpa using
          (Int.toNat_emod (Int.emod_nonneg z (by positivity : (2 : ℤ) ^ w ≠ 0))
            (by norm_num : (0 : ℤ) ≤ 2)).symm
      _ = _ := congrArg Int.toNat (Int.emod_emod_of_dvd z hpow)
  simp only [SignedWord.encode, BitVec.getLsbD, BitVec.toNat_ofInt, Nat.testBit_zero]
  norm_num only [Int.natCast_pow] at ⊢
  rw [hmod]
  have hz0 : 0 ≤ z % 2 := Int.emod_nonneg _ (by norm_num)
  have he : (z % 2).toNat = 1 ↔ z % 2 = 1 := by omega
  simp only [he]

theorem floorDivide_integer {w : ℕ} (hw : 0 < w) (x d : ℤ)
    (hx : SignedWord.Fits w x) (hd : 0 < d) (hdw : d < (2 : ℤ) ^ w) :
    SignedWord.floorDivide (SignedWord.encode w x) (SignedWord.encode w d) =
      SignedWord.encode w (x / d) := by
  have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hd)
  have hb : d.toNat < (2 : ℕ) ^ w := by exact_mod_cast (hdn ▸ hdw)
  have hp : 0 < d.toNat := by omega
  have h := SignedWord.floorDivide_encode hw hx d.toNat hp hb
  simpa only [show BitVec.ofNat w d.toNat = SignedWord.encode w d from by
    rw [← hdn]; rfl, hdn] using h

theorem lowerOp_correct {w n m : ℕ} (hw : 0 < w) (op : RawProgram.Op n)
    (registers : Fin n → Fin m) (integers : Fin n → ℤ) (words : Fin m → BitVec w)
    (hvalues : ∀ i, words (registers i) = SignedWord.encode w (integers i))
    (hsafe : OpSafe w op integers) :
    (lowerOp op registers).code.eval words (lowerOp op registers).result =
      SignedWord.encode w (op.eval integers) := by
  cases op with
  | const z => simp [lowerOp, Block.single, RawProgram.Op.eval, Op.eval]
  | copy i => simpa [lowerOp, Block.single, RawProgram.Op.eval, Op.eval] using hvalues i
  | add i j => simpa [lowerOp, Block.single, RawProgram.Op.eval, Op.eval, hvalues] using SignedWord.encode_add w (integers i) (integers j)
  | subtract i j => simpa [lowerOp, Block.single, RawProgram.Op.eval, Op.eval, hvalues] using SignedWord.encode_sub w (integers i) (integers j)
  | multiply i j => simpa [lowerOp, Block.single, RawProgram.Op.eval, Op.eval, hvalues] using SignedWord.encode_mul w (integers i) (integers j)
  | divide i j =>
    change (floorCode (registers i) (registers j)).eval words (Fin.last (m + 10)) = _
    rw [floorCode_value hw, hvalues, hvalues]
    exact floorDivide_integer hw _ _ hsafe.1 hsafe.2.1 hsafe.2.2
  | remainder i j =>
    change (remainderCode (registers i) (registers j)).eval words (Fin.last (m + 12)) = _
    rw [remainderCode_value hw, hvalues, hvalues,
      floorDivide_integer hw _ _ hsafe.1 hsafe.2.1 hsafe.2.2,
      SignedWord.encode_mul, SignedWord.encode_sub]
    congr 1
    simpa only [RawProgram.Op.eval, Int.mul_comm] using (Int.emod_def (integers i) (integers j)).symm
  | less i j =>
    change (lessCode (registers i) (registers j)).eval words (Fin.last (m + 7)) = _
    rw [lessCode_value hw, hvalues, hvalues, SignedWord.less_encode hw hsafe.1 hsafe.2]
    by_cases hij : integers i < integers j <;> simp [RawProgram.Op.eval, booleanWord, hij, SignedWord.encode]
  | select c i j =>
    simp only [lowerOp, Block.single, Program.eval_single_last, Op.eval, hvalues, encode_parity hw]
    by_cases hc : integers c % 2 = 1 <;> simp [RawProgram.Op.eval, hc]

/-- The register map names the actual allocated word containing each source value. -/
structure Lowered (w start resultCount : ℕ) where
  out : ℕ
  code : Program w start out
  registers : Fin resultCount → Fin out

def nextRegisters {w n m : ℕ} (b : Block w m) (registers : Fin n → Fin m) :
    Fin (n + 1) → Fin b.out :=
  Fin.snoc (fun i => Fin.castLE b.code.le (registers i)) b.result

/-- Actual compilation keeps intermediate results as registers rather than
duplicating their computations in an expression tree. -/
def lower {w n k : ℕ} (p : RawProgram.Program n k) {m : ℕ}
    (registers : Fin n → Fin m) : Lowered w m k :=
  match p with
  | .done _ => ⟨m, .done m, registers⟩
  | .step op rest =>
    let b := lowerOp (w := w) op registers
    let tail := lower rest (nextRegisters b registers)
    ⟨tail.out, b.code.append tail.code, tail.registers⟩

theorem nextRegisters_correct {w n m : ℕ} (hw : 0 < w) (op : RawProgram.Op n)
    (registers : Fin n → Fin m) (integers : Fin n → ℤ) (words : Fin m → BitVec w)
    (hvalues : ∀ i, words (registers i) = SignedWord.encode w (integers i))
    (hsafe : OpSafe w op integers) (i : Fin (n + 1)) :
    (lowerOp op registers).code.eval words (nextRegisters (lowerOp op registers) registers i) =
      SignedWord.encode w (RawProgram.extend integers (op.eval integers) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [nextRegisters, Fin.snoc_last, RawProgram.extend_last]
    exact lowerOp_correct hw op registers integers words hvalues hsafe
  · simp only [nextRegisters, Fin.snoc_castSucc, RawProgram.extend_old]
    rw [Program.eval_prefix, hvalues]

/-- Every register of the original program is represented by its exact encoded
integer value in the literal compiled word program. -/
theorem lower_correct {w n k : ℕ} (hw : 0 < w) (p : RawProgram.Program n k) {m : ℕ}
    (registers : Fin n → Fin m) (integers : Fin n → ℤ) (words : Fin m → BitVec w)
    (hvalues : ∀ i, words (registers i) = SignedWord.encode w (integers i))
    (hsafe : SafeTrace w p integers) (i : Fin k) :
    (lower p registers).code.eval words ((lower p registers).registers i) =
      SignedWord.encode w (p.eval integers i) := by
  induction p generalizing m with
  | done n => exact hvalues i
  | step op rest ih =>
    simp only [lower, Program.eval_append]
    exact ih (nextRegisters (lowerOp op registers) registers)
      (RawProgram.extend integers (op.eval integers)) ((lowerOp op registers).code.eval words)
      (nextRegisters_correct hw op registers integers words hvalues hsafe.1) hsafe.2 i

theorem lower_steps {w n k : ℕ} (p : RawProgram.Program n k) {m : ℕ}
    (registers : Fin n → Fin m) : (lower (w := w) p registers).code.steps ≤ 13 * p.steps := by
  induction p generalizing m with
  | done n => simp [lower, Program.steps, RawProgram.Program.steps]
  | step op rest ih =>
    simp only [lower, Program.steps_append, RawProgram.Program.steps]
    have h := ih (nextRegisters (lowerOp (w := w) op registers) registers)
    have hb := lowerOp_steps (w := w) op registers
    omega

/-- The source program's positive-divisor obligation is separate from its widths. -/
def PositiveDivisors {n k : ℕ} : RawProgram.Program n k → (Fin n → ℤ) → Prop
  | .done _, _ => True
  | .step op rest, values =>
    (match op with | .divide _ j | .remainder _ j => 0 < values j | _ => True) ∧
      PositiveDivisors rest (RawProgram.extend values (op.eval values))

theorem safe_of_final_fits {w n k : ℕ} (hw : 0 < w) (p : RawProgram.Program n k)
    (values : Fin n → ℤ) (hfits : ∀ i, SignedWord.Fits w (p.eval values i))
    (hpositive : PositiveDivisors p values) : SafeTrace w p values := by
  induction p with
  | done n => trivial
  | step op rest ih =>
    have hinput : ∀ i, SignedWord.Fits w (values i) := by
      intro i
      have h := hfits (Fin.castLE (RawProgram.Program.step op rest).le i)
      rwa [RawProgram.Program.eval_prefix] at h
    have hp : (2 : ℤ) ^ (w - 1) ≤ (2 : ℤ) ^ w :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨?_, ih _ hfits hpositive.2⟩
    cases op <;> simp only [OpSafe]
    · exact ⟨hinput _, hpositive.1, (hinput _).2.trans_le hp⟩
    · exact ⟨hinput _, hpositive.1, (hinput _).2.trans_le hp⟩
    · exact ⟨hinput _, hinput _⟩

end PESS.RawWordLowering
