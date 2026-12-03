module

public import PESS.FixedLookupWordProgram

@[expose] public section

/-! Complete fixed-round compiled dictionary lookup with exact index semantics. -/

namespace PESS.FixedLookupWordExecution

open PESS.TableWordProgram PESS.SignedWordProgram PESS.FixedLookupWordProgram

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

theorem stepCode_correct {w n N : ℕ} (hw : 1 < w) (hN : N + 1 < 2 ^ w)
    (keys : Vector ℤ N) (hkeys : ∀ i : Fin N, PESS.SignedWord.Fits w keys[i])
    (targetValue : ℤ) (ht : PESS.SignedWord.Fits w targetValue) (s : PESS.FixedLookupLoop.Registers)
    (hb : s.lo + s.len ≤ N) (lo len found target : Fin n) (values : Fin n → BitVec w)
    (hlo : values lo = BitVec.ofNat w s.lo) (hlen : values len = BitVec.ofNat w s.len)
    (hfound : values found = BitVec.ofNat w s.found)
    (htarget : values target = PESS.SignedWord.encode w targetValue) :
    (stepCode keys lo len found target).eval values stepLo = BitVec.ofNat w (PESS.FixedLookupLoop.step keys targetValue s).lo ∧
    (stepCode keys lo len found target).eval values stepLen = BitVec.ofNat w (PESS.FixedLookupLoop.step keys targetValue s).len ∧
    (stepCode keys lo len found target).eval values stepFound = BitVec.ofNat w (PESS.FixedLookupLoop.step keys targetValue s).found := by
  have h := stepCode_values (by omega : 0 < w) keys lo len found target values
  rw [hlo, hlen, hfound, htarget] at h
  have hs := wordStep_correct hw hN keys hkeys targetValue ht s hb
  change wordStep keys (PESS.SignedWord.encode w targetValue)
    ⟨BitVec.ofNat w s.lo, BitVec.ofNat w s.len, BitVec.ofNat w s.found⟩ = _ at hs
  rw [hs] at h
  exact h

structure Code (w n : ℕ) where
  out : ℕ
  code : Program w n out
  lo : Fin out
  len : Fin out
  found : Fin out

def build {w n N : ℕ} (keys : Vector ℤ N) (k : ℕ) (lo len found target : Fin n) : Code w n :=
  match k with
  | 0 => ⟨n, .done n, lo, len, found⟩
  | k + 1 =>
      let tail := build keys k (stepLo (n := n)) (stepLen (n := n)) (stepFound (n := n)) (old target 26)
      ⟨tail.out, (stepCode keys lo len found target).append tail.code, tail.lo, tail.len, tail.found⟩

theorem stepCode_steps {w n N : ℕ} (keys : Vector ℤ N) (lo len found target : Fin n) :
    (stepCode (w := w) keys lo len found target).steps = 26 := rfl

theorem build_steps {w n N : ℕ} (keys : Vector ℤ N) (k : ℕ) (lo len found target : Fin n) :
    (build (w := w) keys k lo len found target).code.steps = 26 * k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [build, Program.steps_append, stepCode_steps, ih]; omega

theorem build_correct {w n N : ℕ} (hw : 1 < w) (hN : N + 1 < 2 ^ w)
    (keys : Vector ℤ N) (hkeys : ∀ i : Fin N, PESS.SignedWord.Fits w keys[i])
    (targetValue : ℤ) (ht : PESS.SignedWord.Fits w targetValue)
    (k : ℕ) (s : PESS.FixedLookupLoop.Registers) (hb : s.lo + s.len ≤ N)
    (lo len found target : Fin n) (values : Fin n → BitVec w)
    (hlo : values lo = BitVec.ofNat w s.lo) (hlen : values len = BitVec.ofNat w s.len)
    (hfound : values found = BitVec.ofNat w s.found)
    (htarget : values target = PESS.SignedWord.encode w targetValue) :
    let d := build keys k lo len found target
    d.code.eval values d.lo = BitVec.ofNat w (PESS.FixedLookupLoop.run keys targetValue k s).lo ∧
    d.code.eval values d.len = BitVec.ofNat w (PESS.FixedLookupLoop.run keys targetValue k s).len ∧
    d.code.eval values d.found = BitVec.ofNat w (PESS.FixedLookupLoop.run keys targetValue k s).found := by
  induction k generalizing n s with
  | zero => simp [build, Program.eval, PESS.FixedLookupLoop.run, hlo, hlen, hfound]
  | succ k ih =>
      have hd := stepCode_correct hw hN keys hkeys targetValue ht s hb lo len found target values hlo hlen hfound htarget
      have hp : (stepCode keys lo len found target).eval values (old target 26) =
          PESS.SignedWord.encode w targetValue :=
        ((stepCode keys lo len found target).eval_prefix values target).trans htarget
      have hh := ih (PESS.FixedLookupLoop.step keys targetValue s)
        (PESS.FixedLookupLoop.step_bound keys targetValue s hb)
        stepLo stepLen stepFound (old target 26) ((stepCode keys lo len found target).eval values)
        hd.1 hd.2.1 hd.2.2 hp
      simpa only [build, Program.eval_append, PESS.FixedLookupLoop.run] using hh

def initialCode (w n N : ℕ) : Program w n (n + 3) :=
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.const (BitVec.ofNat w N))) <|
  .step (.arithmetic (.const 0)) <|
  .done _

structure LookupCode (w n : ℕ) where
  out : ℕ
  code : Program w n out
  result : Fin out

def lookupCode (w : ℕ) {n N : ℕ} (keys : Vector ℤ N) (target : Fin n) : LookupCode w n :=
  let d := build keys (N.log2 + 1) (fresh (n := n) (k := 3) 0 (by decide))
    (fresh (n := n) (k := 3) 1 (by decide)) (fresh (n := n) (k := 3) 2 (by decide)) (old target 3)
  ⟨d.out, (initialCode w n N).append d.code, d.found⟩

/-- Literal initialized lookup program, with no predicate-efficiency premise. -/
theorem lookupCode_correct {w n N : ℕ} (hw : 1 < w) (hN : N + 1 < 2 ^ w)
    (keys : Vector ℤ N) (hkeys : ∀ i : Fin N, PESS.SignedWord.Fits w keys[i])
    (target : Fin n) (values : Fin n → BitVec w) (targetValue : ℤ)
    (ht : PESS.SignedWord.Fits w targetValue)
    (htarget : values target = PESS.SignedWord.encode w targetValue) :
    (lookupCode w keys target).code.eval values (lookupCode w keys target).result =
      BitVec.ofNat w (PESS.FixedLookupLoop.encodedIndex
        (PESS.FixedLookup.lookup (fun i : Fin N => keys[i]) targetValue).index) := by
  have hinit (i : Fin n) : (initialCode w n N).eval values (old i 3) = values i :=
    (initialCode w n N).eval_prefix values i
  have h := build_correct hw hN keys hkeys targetValue ht (N.log2 + 1) ⟨0, N, 0⟩ (by simp)
    (fresh (n := n) (k := 3) 0 (by decide)) (fresh (n := n) (k := 3) 1 (by decide))
    (fresh (n := n) (k := 3) 2 (by decide)) (old target 3) ((initialCode w n N).eval values)
    (by simp [initialCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval,
      fresh, Fin.snoc, Fin.lastCases, Fin.castLT])
    (by simp [initialCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval,
      fresh, Fin.snoc, Fin.lastCases, Fin.castLT])
    (by simp [initialCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval,
      fresh, Fin.snoc, Fin.lastCases, Fin.castLT])
    (by rw [hinit, htarget])
  dsimp only at h
  simpa only [lookupCode, Program.eval_append, PESS.FixedLookupLoop.run_lookup] using h.2.2

theorem lookupCode_steps {w n N : ℕ} (keys : Vector ℤ N) (target : Fin n) :
    (lookupCode w keys target).code.steps = 26 * (N.log2 + 1) + 3 := by
  simp only [lookupCode, Program.steps_append, build_steps, initialCode, Program.steps]
  omega

end PESS.FixedLookupWordExecution
