module

public import PESS.TableWordQuantum

@[expose] public section

namespace PESS.TableWordQuantum

open TableWordProgram QuantumAmplification QuantumCleanCircuit QuantumAngleWorkspace QuantumAngleCircuit

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

variable {w n m r : ℕ} {J : Type*}

/-- Zero-extend the independent input into all allocated SSA registers. -/
def initialRegs (h : n ≤ m) (values : Fin n → BitVec w) : Fin m → BitVec w :=
  fun i => if hi : i.val < n then values ⟨i.val, hi⟩ else 0

theorem initialRegs_self (values : Fin n → BitVec w) : initialRegs le_rfl values = values := by
  funext i
  simp only [initialRegs, i.isLt, ↓reduceDIte]

theorem initialRegs_prefix (h : n + 1 ≤ m) (values : Fin n → BitVec w) :
    prefixRegs h (initialRegs (by omega) values) = values := by
  funext i
  simp only [prefixRegs, initialRegs, i.isLt, ↓reduceDIte]

theorem initialRegs_target (h : n + 1 ≤ m) (values : Fin n → BitVec w) :
    initialRegs (by omega : n ≤ m) values (target h) = 0 := by
  simp only [initialRegs, target, Nat.lt_irrefl, ↓reduceDIte]

theorem initialRegs_step (b : PlacedBlock w m) (values : Fin b.inputs → BitVec w) :
    updateRegs b (initialRegs (by have := b.fits; omega) values) =
      initialRegs b.fits (Fin.snoc values (b.block.eval values)) := by
  have hp := initialRegs_prefix b.fits values
  have hz := initialRegs_target b.fits values
  have hzero (z : BitVec w) : (0 : BitVec w) ^^^ z = z := by simp
  funext i
  by_cases hi : i.val < b.inputs
  · have hn : i ≠ target b.fits := by intro h; have := congrArg Fin.val h; change i.val = b.inputs at this; omega
    have hs : i.val < b.inputs + 1 := by omega
    simp only [updateRegs, Function.update_of_ne hn, initialRegs, hi, hs, ↓reduceDIte]
    exact (Fin.snoc_castSucc (α := fun _ => BitVec w) (b.block.eval values) values ⟨i.val, hi⟩).symm
  · by_cases he : i.val = b.inputs
    · have hit : i = target b.fits := Fin.ext he
      rw [hit, update_target, hp, hz, hzero]
      simp only [initialRegs, target, Nat.lt_succ_self, ↓reduceDIte]
      exact (Fin.snoc_last (α := fun _ => BitVec w) _ _).symm
    · have hn : i ≠ target b.fits := fun h => he (congrArg Fin.val h)
      have hs : ¬i.val < b.inputs + 1 := by omega
      simp only [updateRegs, Function.update_of_ne hn, initialRegs, hi, hs, ↓reduceDIte]

/-- The actual compiler's blocks at their fixed SSA positions. -/
def forward : {n m : ℕ} → Program w n m → List (PlacedBlock w m)
  | _, _, .done _ => []
  | n, _, .step op rest => ⟨n, rest.le, compileOp op⟩ :: forward rest

def executeBasis : List (PlacedBlock w m) → Frame w m r J → Frame w m r J
  | [], x => x
  | b :: bs, x => executeBasis bs (blockBasis b x)

theorem executeBasis_append (a b : List (PlacedBlock w m)) (x : Frame w m r J) :
    executeBasis (a ++ b) x = executeBasis b (executeBasis a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem executeBasis_reverse (bs : List (PlacedBlock w m)) (x : Frame w m r J) :
    executeBasis bs.reverse (executeBasis bs x) = x := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, executeBasis_append]
    change blockBasis b (executeBasis bs.reverse (executeBasis bs (blockBasis b x))) = x
    rw [ih]
    exact blockBasis_involutive b x

def executionEquiv (bs : List (PlacedBlock w m)) : Frame w m r J ≃ Frame w m r J where
  toFun := executeBasis bs
  invFun := executeBasis bs.reverse
  left_inv := executeBasis_reverse bs
  right_inv := by intro x; simpa only [List.reverse_reverse] using executeBasis_reverse bs.reverse x

theorem executionEquiv_reverse (bs : List (PlacedBlock w m)) :
    executionEquiv (r := r) (J := J) bs.reverse = (executionEquiv bs).symm := by
  apply Equiv.ext
  intro x
  rfl

theorem forward_correct (p : Program w n m) (values : Fin n → BitVec w) (tag : Word r × J) :
    executeBasis (forward p) (initialRegs p.le values, tag) = (p.eval values, tag) := by
  induction p with
  | done n => simp only [forward, executeBasis, Program.eval, initialRegs_self]
  | @step n m op rest ih =>
    simp only [forward, executeBasis, blockBasis]
    rw [initialRegs_step, compileOp_correct]
    exact ih _

variable [NeZero w] [Fintype J]

noncomputable def runBlocks : List (PlacedBlock w m) → State (Frame w m r J) → State (Frame w m r J)
  | [], v => v
  | b :: bs, v => runBlocks bs (runBlock b v)

theorem runBlocks_correct (bs : List (PlacedBlock w m)) (v : State (Frame w m r J)) :
    runBlocks bs v = permutationState (executionEquiv bs) v := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    rw [runBlocks, runBlock_correct, ih]
    funext x
    simp only [permutationState, executionEquiv, blockEquiv, Equiv.coe_fn_symm_mk,
      List.reverse_cons, executeBasis_append, executeBasis]
    rfl

theorem runBlocks_inverse (bs : List (PlacedBlock w m)) (v : State (Frame w m r J)) :
    runBlocks bs.reverse (runBlocks bs v) = v := by
  rw [runBlocks_correct, runBlocks_correct, executionEquiv_reverse, permutationState_inverse]

theorem runBlocks_inverse_right (bs : List (PlacedBlock w m)) (v : State (Frame w m r J)) :
    runBlocks bs (runBlocks bs.reverse v) = v := by
  simpa only [List.reverse_reverse] using runBlocks_inverse bs.reverse v

/-- Copy is itself an emitted native program, using the existing selected-bit
compiler; there is no free classical output operation. -/
noncomputable def copyAction (outputs : Fin r → Fin m × Fin w) (v : State (Frame w m r J)) :=
  fun x => WordArithmeticQuantum.NativeMatrix.withSpectator
    (WordArithmeticQuantum.code (WordArithmeticProgram.Program.done m) outputs)
    (embedState (WordArithmeticQuantum.embed (WordArithmeticProgram.Program.done m) outputs) v)
    (WordArithmeticQuantum.embed (WordArithmeticProgram.Program.done m) outputs x)

def copyEquiv (outputs : Fin r → Fin m × Fin w) : Frame w m r J ≃ Frame w m r J :=
  WordArithmeticQuantum.logicalEquiv (WordArithmeticProgram.Program.done m) outputs

theorem copyAction_correct (outputs : Fin r → Fin m × Fin w) (v : State (Frame w m r J)) :
    copyAction outputs v = permutationState (copyEquiv outputs) v := by
  funext x
  unfold copyAction
  rw [WordArithmeticQuantum.matrix_executes]
  exact embedState_apply _ (WordArithmeticQuantum.embed_injective _ _) _ x

theorem copyAction_inverse (outputs : Fin r → Fin m × Fin w) (v : State (Frame w m r J)) :
    copyAction outputs (copyAction outputs v) = v := by
  rw [copyAction_correct, copyAction_correct]
  funext x
  exact congrArg v (WordArithmeticQuantum.basis_involutive (WordArithmeticProgram.Program.done m) outputs x)

/-- Literal hybrid instructions retain only native words, captured table reads,
and the native selected-output copy. -/
inductive Instruction (w m r : ℕ) where
  | block (b : PlacedBlock w m)
  | copy (outputs : Fin r → Fin m × Fin w)

noncomputable def runInstruction (op : Instruction w m r) (v : State (Frame w m r J)) :=
  match op with
  | .block b => runBlock b v
  | .copy outputs => copyAction outputs v

noncomputable def execute : List (Instruction w m r) → State (Frame w m r J) → State (Frame w m r J)
  | [], v => v
  | op :: rest, v => execute rest (runInstruction op v)

theorem execute_append (xs ys : List (Instruction w m r)) (v : State (Frame w m r J)) :
    execute (xs ++ ys) v = execute ys (execute xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons op rest ih => exact ih _

theorem execute_blocks (bs : List (PlacedBlock w m)) (v : State (Frame w m r J)) :
    execute (bs.map Instruction.block) v = runBlocks bs v := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih => exact ih _

def code (p : Program w n m) (outputs : Fin r → Fin m × Fin w) : List (Instruction w m r) :=
  (forward p).map Instruction.block ++ [.copy outputs] ++ (forward p).reverse.map Instruction.block

noncomputable def compute (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w m r J)) : State (Frame w m r J) := execute (code p outputs) v

theorem compute_blocks (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w m r J)) :
    compute p outputs v = runBlocks (forward p).reverse (copyAction outputs (runBlocks (forward p) v)) := by
  simp only [compute, code, execute_append, execute_blocks, execute, runInstruction]

theorem compute_inverse (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w m r J)) : compute p outputs (compute p outputs v) = v := by
  simp only [compute_blocks, runBlocks_inverse_right, copyAction_inverse, runBlocks_inverse]

def computeEquiv (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    Frame w m r J ≃ Frame w m r J :=
  (executionEquiv (forward p)).trans ((copyEquiv outputs).trans (executionEquiv (forward p)).symm)

theorem computeEquiv_symm (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    (computeEquiv (J := J) p outputs).symm = computeEquiv p outputs := by
  apply Equiv.ext
  intro x
  rfl

theorem permutationState_trans {A : Type*} (e f : A ≃ A) (v : State A) :
    permutationState (e.trans f) v = permutationState f (permutationState e v) := rfl

theorem compute_correct (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w m r J)) : compute p outputs v = permutationState (computeEquiv p outputs) v := by
  simp only [compute_blocks, runBlocks_correct, copyAction_correct, executionEquiv_reverse,
    computeEquiv, permutationState_trans]

def resultWord (p : Program w n m) (outputs : Fin r → Fin m × Fin w) (values : Fin n → BitVec w) : Word r :=
  fromBits r fun k => (p.eval values (outputs k).1).getLsbD (outputs k).2.val

def resultBasis (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (x : Frame w n r J) : Frame w n r J :=
  (x.1, wordXor x.2.1 (resultWord p outputs x.1), x.2.2)

def resultEquiv (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    Frame w n r J ≃ Frame w n r J where
  toFun := resultBasis p outputs
  invFun := resultBasis p outputs
  left_inv := by intro x; exact Prod.ext rfl (Prod.ext (wordXor_cancel _ _) rfl)
  right_inv := by intro x; exact Prod.ext rfl (Prod.ext (wordXor_cancel _ _) rfl)

/-- All source SSA words are explicit clean ancillas. -/
def embed (p : Program w n m) (x : Frame w n r J) : Frame w m r J :=
  (initialRegs p.le x.1, x.2)

theorem embed_injective (p : Program w n m) : Function.Injective (embed (r := r) (J := J) p) := by
  intro x y h
  have hp := congrArg Prod.fst h
  have ho : x.2 = y.2 := congrArg (fun z : Frame w m r J => z.2) h
  apply Prod.ext ?_ ho
  funext i
  have he := congrFun hp (Fin.castLE p.le i)
  simpa only [embed, initialRegs, Fin.coe_castLE, i.isLt, ↓reduceDIte] using he

theorem compute_basis (p : Program w n m) (outputs : Fin r → Fin m × Fin w) (x : Frame w n r J) :
    computeEquiv p outputs (embed p x) = embed p (resultBasis p outputs x) := by
  change executeBasis (forward p).reverse
    (WordArithmeticQuantum.basis (WordArithmeticProgram.Program.done m) outputs
      (executeBasis (forward p) (initialRegs p.le x.1, x.2))) = _
  rw [forward_correct]
  change executeBasis (forward p).reverse
    (p.eval x.1, (wordXor x.2.1 (resultWord p outputs x.1), x.2.2)) = _
  have h := executeBasis_reverse (forward p)
    (initialRegs p.le x.1, (wordXor x.2.1 (resultWord p outputs x.1), x.2.2))
  rw [forward_correct] at h
  exact h

/-- The emitted hybrid sequence computes selected result bits coherently,
XORs them into an arbitrary output word, and restores all input/SSA work.
Native arithmetic work is restored by each proved block implementation. -/
theorem executes (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w n r J)) :
    compute p outputs (embedState (embed p) v) =
      embedState (embed p) (permutationState (resultEquiv p outputs) v) := by
  rw [compute_correct]
  exact refinement _ (resultEquiv p outputs) (embed p) (compute_basis p outputs) v

noncomputable def logicalAction (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w n r J)) : State (Frame w n r J) :=
  fun x => compute p outputs (embedState (embed p) v) (embed p x)

theorem logicalAction_correct (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w n r J)) :
    logicalAction p outputs v = permutationState (resultEquiv p outputs) v := by
  funext x
  unfold logicalAction
  rw [executes]
  exact embedState_apply _ (embed_injective p) _ x

theorem logicalAction_inverse (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (Frame w n r J)) : logicalAction p outputs (logicalAction p outputs v) = v := by
  rw [logicalAction_correct, logicalAction_correct]
  funext x
  change v (resultBasis p outputs (resultBasis p outputs x)) = v x
  simp only [resultBasis, wordXor_cancel]

end PESS.TableWordQuantum
