module

public import PESS.TableWordQuantumCompute

@[expose] public section

namespace PESS.TableWordQuantum

open TableWordProgram QuantumAlg

set_option maxHeartbeats 1500000

variable {w n m r : ℕ} [NeZero w]

/-- Native events are projected from each actual emitted QuantumAlg circuit. -/
noncomputable def Instruction.nativeEvents : Instruction w m r → ℕ
  | .block b => b.block.nativeEvents
  | .copy outputs => (WordArithmeticNative.native (WordArithmeticProgram.Program.done m) outputs).eventCost.card

def Instruction.tableReads : Instruction w m r → ℕ
  | .block b => b.block.tableReads
  | .copy _ => 0

def captured (b : TableWordProgram.Block w n) : ℕ :=
  match b with | .native _ => 0 | .fixedRead t _ => t.size

def Instruction.capturedRecords : Instruction w m r → ℕ
  | .block b => captured b.block
  | .copy _ => 0

noncomputable def nativeEvents (p : Program w n m) (outputs : Fin r → Fin m × Fin w) : ℕ :=
  ((code p outputs).map Instruction.nativeEvents).sum

def tableReads (p : Program w n m) (outputs : Fin r → Fin m × Fin w) : ℕ :=
  ((code p outputs).map Instruction.tableReads).sum

def retainedRecords (p : Program w n m) (outputs : Fin r → Fin m × Fin w) : ℕ :=
  ((code p outputs).map Instruction.capturedRecords).sum

theorem forward_nativeEvents (p : Program w n m) :
    ((forward p).map (fun b => b.block.nativeEvents)).sum = (compile p).nativeEvents := by
  induction p with
  | done _ => rfl
  | step op rest ih =>
    simp only [forward, List.map_cons, List.sum_cons, compile, Compiled.nativeEvents, ih]

theorem forward_tableReads (p : Program w n m) :
    ((forward p).map (fun b => b.block.tableReads)).sum = (compile p).tableReads := by
  induction p with
  | done _ => rfl
  | step op rest ih =>
    simp only [forward, List.map_cons, List.sum_cons, compile, Compiled.tableReads, ih]

theorem forward_captured (p : Program w n m) :
    ((forward p).map (fun b => captured b.block)).sum = p.capturedRecords := by
  induction p with
  | done _ => rfl
  | step op rest ih =>
    simp only [captured] at ih
    cases op <;> simp only [forward, List.map_cons, List.sum_cons, compileOp, captured,
      Program.capturedRecords, Op.capturedRecords, ih]

theorem nativeEvents_eq (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    nativeEvents p outputs = 2 * (compile p).nativeEvents +
      (WordArithmeticNative.native (WordArithmeticProgram.Program.done m) outputs).eventCost.card := by
  simp only [nativeEvents, code, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Instruction.nativeEvents, List.map_reverse, List.sum_reverse, forward_nativeEvents]
  omega

theorem tableReads_eq (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    tableReads p outputs = 2 * (compile p).tableReads := by
  simp only [tableReads, code, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Instruction.tableReads, List.map_reverse, List.sum_reverse, forward_tableReads]
  omega

theorem retainedRecords_eq (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    retainedRecords p outputs = 2 * p.capturedRecords := by
  simp only [retainedRecords, code, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Instruction.capturedRecords, List.map_reverse, List.sum_reverse, forward_captured]
  omega

theorem nativeEvents_bound (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    nativeEvents p outputs ≤
      2 * (12 * (m * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) * p.steps +
      12 * (m * w + 1) + 2 * r := by
  have hf := compile_nativeEvents p
  have hc := WordArithmeticNative.native_event_bound (WordArithmeticProgram.Program.done m) outputs
  simp only [WordArithmeticProgram.Program.steps, Nat.mul_zero, Nat.add_zero] at hc
  rw [nativeEvents_eq]
  nlinarith

theorem tableReads_bound (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    tableReads p outputs ≤ 2 * p.steps := by
  rw [tableReads_eq]
  exact Nat.mul_le_mul_left 2 (compile_tableReads p)

/-- Private clean arithmetic frames are explicitly allocated. This upper bound
allows separate work for every forward block; reversing reuses that work. -/
def nativeBits : TableWordProgram.Block w n → ℕ
  | .native p => WordArithmeticQuantum.physicalBits p w
  | .fixedRead _ _ => 0

def activeBits (p : Program w n m) (outputs : Fin r → Fin m × Fin w) : ℕ :=
  m * w + r + ((forward p).map (fun b => nativeBits b.block)).sum +
    WordArithmeticQuantum.physicalBits (WordArithmeticProgram.Program.done m : WordArithmeticProgram.Program w m m) r

theorem compileOp_nativeBits (op : Op w n) (hm : n ≤ m) :
    nativeBits (compileOp op) ≤ 4 * m * w + 3 + 129 * (w + 1) ^ 2 + w := by
  cases op with
  | arithmetic op =>
    have h := WordArithmeticProgram.compiled_size (WordArithmeticProgram.Program.single op)
    have hc := WordArithmeticProgram.Op.cost_bound op
    have hn := Nat.mul_le_mul_right w hm
    change (WordArithmeticProgram.compiled (WordArithmeticProgram.Program.single op)).aig.decls.size ≤ n * w + 1 + op.cost at h
    change n * w + 3 * (WordArithmeticProgram.compiled (WordArithmeticProgram.Program.single op)).aig.decls.size + w ≤ _
    nlinarith only [h, hc, hn]
  | read t a => simp only [compileOp, nativeBits]; omega

theorem forward_nativeBits (p : Program w n m) :
    ((forward p).map (fun b => nativeBits b.block)).sum ≤
      (4 * m * w + 3 + 129 * (w + 1) ^ 2 + w) * p.steps := by
  induction p with
  | done _ => simp [forward, Program.steps]
  | @step n m op rest ih =>
    have ho := compileOp_nativeBits op (show n ≤ m by have := rest.le; omega)
    simp only [forward, List.map_cons, List.sum_cons, Program.steps]
    nlinarith

theorem activeBits_bound (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    activeBits p outputs ≤ m * w + r +
      (4 * m * w + 3 + 129 * (w + 1) ^ 2 + w) * p.steps + 4 * m * w + 3 + r := by
  have hf := forward_nativeBits p
  have hc := WordArithmeticProgram.compiled_size (WordArithmeticProgram.Program.done m : WordArithmeticProgram.Program w m m)
  simp only [WordArithmeticProgram.Program.cost, Nat.add_zero] at hc
  unfold activeBits WordArithmeticQuantum.physicalBits
  nlinarith only [hf, hc]

private theorem majorants (m w : ℕ) :
    let T := (m + 1) * (w + 1) ^ 2
    m * w ≤ T ∧ w ≤ T ∧ (w + 1) ^ 2 ≤ T ∧ 1 ≤ T := by
  have hq : w ≤ (w + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ (w + 1) ^ 2 := by nlinarith
  have hT := Nat.mul_le_mul_left ((w + 1) ^ 2) (Nat.le_add_left 1 m)
  dsimp
  have hsq : (w + 1) ^ 2 ≤ (m + 1) * (w + 1) ^ 2 := by nlinarith
  exact ⟨(Nat.mul_le_mul (Nat.le_succ m) hq), hq.trans hsq, hsq, hp.trans hsq⟩

/-- A simple polynomial bound on the actual arithmetic-event counter. Fixed
coherent reads are separately counted under the stated memory model. -/
theorem nativeEvents_polynomial (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    nativeEvents p outputs ≤ 2000 * (m + 1) * (w + 1) ^ 2 * (p.steps + 1) + 2 * r := by
  let T := (m + 1) * (w + 1) ^ 2
  have h := majorants m w
  change m * w ≤ T ∧ w ≤ T ∧ (w + 1) ^ 2 ≤ T ∧ 1 ≤ T at h
  have hs : 12 * (m * w + 1 + 43 * (w + 1) ^ 2) + 2 * w ≤ 542 * T := by omega
  have hb : 12 * (m * w + 1) ≤ 24 * T := by omega
  have hf := nativeEvents_bound p outputs
  have hm := Nat.mul_le_mul_right p.steps (Nat.mul_le_mul_left 2 hs)
  have hm' := Nat.mul_le_mul_right p.steps
    (show 2 * (542 * T) ≤ 2000 * T by omega)
  have hb' : 24 * T ≤ 2000 * T := by omega
  calc
    nativeEvents p outputs ≤ 2 * (542 * T) * p.steps + 24 * T + 2 * r := by omega
    _ ≤ 2000 * T * p.steps + 2000 * T + 2 * r := by omega
    _ = _ := by dsimp [T]; ring

/-- All non-memory active bits, including explicit SSA storage, have a uniform
polynomial bound. The external spectator is accounted for by its caller. -/
theorem activeBits_polynomial (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    activeBits p outputs ≤ 200 * (m + 1) * (w + 1) ^ 2 * (p.steps + 1) + 2 * r := by
  let T := (m + 1) * (w + 1) ^ 2
  have h := majorants m w
  change m * w ≤ T ∧ w ≤ T ∧ (w + 1) ^ 2 ≤ T ∧ 1 ≤ T at h
  have hs : 4 * m * w + 3 + 129 * (w + 1) ^ 2 + w ≤ 137 * T := by
    nlinarith only [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hb : 5 * m * w + 3 ≤ 8 * T := by nlinarith only [h.1, h.2.2.2]
  have hf := activeBits_bound p outputs
  have hm := Nat.mul_le_mul_right p.steps hs
  have hm' := Nat.mul_le_mul_right p.steps (show 137 * T ≤ 200 * T by omega)
  have hb' : 8 * T ≤ 200 * T := by omega
  calc
    activeBits p outputs ≤ 137 * T * p.steps + 8 * T + 2 * r := by
      nlinarith only [hf, hm, hb]
    _ ≤ 200 * T * p.steps + 200 * T + 2 * r := by omega
    _ = _ := by dsimp [T]; ring

end PESS.TableWordQuantum
