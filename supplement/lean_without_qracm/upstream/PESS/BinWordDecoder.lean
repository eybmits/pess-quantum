module

public import PESS.UnrankWordFinished
public import PESS.CountingRankerCost
public import PESS.DenseAlgorithmRankExecution

@[expose] public section

/-!
# Concrete finite-width programs for every captured numerical bin

The width is chosen from the encoded bit length and the logarithm of the
finite state count. All range obligations are discharged for every padded
rank, including ranks outside the actual bin. No safe-trace premise or
arbitrary-function complexity premise is an assumption of the endpoint.
-/

namespace PESS.BinWordDecoder

open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.UnrankWordProgram PESS.TableWordProgram

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

variable {p : ℕ} [NeZero p]

def width (bin : PreparedBin p) : ℕ := bitLength bin.digits + (2 * p).log2 + 3

theorem width_pos (bin : PreparedBin p) : 0 < width bin := by unfold width; omega

instance width_neZero (bin : PreparedBin p) : NeZero (width bin) := ⟨(width_pos bin).ne'⟩

theorem states_fit (bin : PreparedBin p) : 2 * p < 2 ^ width bin :=
  (Nat.lt_log2_self (n := 2 * p)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

def stateRegister : Fin 2 := ⟨0, by decide⟩
def rankRegister : Fin 2 := ⟨1, by decide⟩

def code (bin : PreparedBin p) : PESS.UnrankWordFinished.Finished (width bin) 2 :=
  PESS.UnrankWordFinished.build terminal ((boxSteps bin.digits).zip bin.rows) stateRegister rankRegister

def inputs (bin : PreparedBin p) (z : ℕ) : Fin 2 → BitVec (width bin) :=
  fun i => if i.val = 0 then stateWord (width bin) (some bin.start) else BitVec.ofNat (width bin) z

def bits (bin : PreparedBin p) (z : ℕ) : Option (List Bool) :=
  PESS.UnrankWordFinished.decode (code bin) (inputs bin z)

def numbers (bin : PreparedBin p) (z : ℕ) : Option (List ℕ) :=
  (bits bin z).map (fun word => (parseBits bin.digits word).map PESS.CountingDigits.value)

variable {digits : List (List (Place p))} {r : ZMod p} (C : Certified digits r)

theorem prepared_length : C.table.rows.length = (boxSteps C.table.digits).length := by
  rw [C.table_eq]
  simp [prepareBin, PESS.CountingAutomaton.compile_rows]

theorem prepared_rows_fit (row : PESS.CountingAutomaton.Row (2 * p)) (hr : row ∈ C.table.rows)
    (s : Fin (2 * p)) : row[s] < 2 ^ width C.table := by
  have hb : row[s] ≤ 2 ^ bitLength C.table.digits := by
    rw [C.table_eq] at hr ⊢
    exact prepared_counts_bound digits r row hr s
  exact hb.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))

theorem prepared_size_bound : C.table.size ≤ 2 ^ bitLength C.table.digits := by
  rw [C.table_eq, prepared_size_eq, ← boxSteps_length]
  exact PESS.CountingAutomaton.count_le_pow _ _ _

/-- Every binary rank accepted as input by the actual dense search fits this
word width, whether its bin-membership check will succeed or fail. -/
theorem rank_fits (z : C.ranked.Rank) : z.val < 2 ^ width C.table := by
  have hb := PESS.DenseAlgorithmRankExecution.dimensionBits_le C.table.size
    (bitLength C.table.digits) (prepared_size_bound C)
  have hd : PESS.QuantumPaddedExecution.sourceDimension C.table.size ≤
      2 ^ (bitLength C.table.digits + 1) := by
    rw [PESS.DenseAlgorithmRankExecution.dimension_eq]
    exact Nat.pow_le_pow_right (by decide) hb
  exact z.isLt.trans_le (hd.trans (Nat.pow_le_pow_right (by decide) (by unfold width; omega)))

theorem bits_eq (z : C.ranked.Rank) :
    bits C.table z.val = PESS.CountingAutomaton.unrankFrom terminal (boxSteps C.table.digits)
      C.table.rows C.table.start z.val := by
  exact PESS.UnrankWordFinished.build_refines (width_pos C.table) (states_fit C.table)
    terminal (boxSteps C.table.digits) C.table.rows (prepared_length C) (prepared_rows_fit C)
    stateRegister rankRegister (inputs C.table z.val) C.table.start z.val (rank_fits C z) rfl rfl

/-- The native/table-read source program returns exactly the numerical
decoder used by the dense solver for every one of its actual padded ranks. -/
theorem numbers_eq (z : C.ranked.Rank) : numbers C.table z.val = decodePrepared C.table z.val := by
  simp only [numbers, bits_eq C z, decodePrepared]

theorem cells_length : ((boxSteps C.table.digits).zip C.table.rows).length = bitLength C.table.digits := by
  simp only [List.length_zip, prepared_length C, Nat.min_self, boxSteps_length]

theorem code_steps : (code C.table).code.steps = 7 * bitLength C.table.digits + 4 := by
  simp only [code, PESS.UnrankWordFinished.build_steps, cells_length C]

theorem code_capturedRecords :
    (code C.table).code.capturedRecords = (3 * bitLength C.table.digits + 1) * (2 * p + 1) := by
  simp only [code, PESS.UnrankWordFinished.build_capturedRecords, cells_length C]

/-- Counts concern the actual emitted native arithmetic blocks; coherent
reads of the explicitly captured records are the stated memory primitive. -/
theorem code_nativeEvents :
    (PESS.TableWordProgram.compile (code C.table).code).nativeEvents ≤
      (12 * ((2 + 7 * bitLength C.table.digits + 4) * width C.table +
        1 + 43 * (width C.table + 1) ^ 2) + 2 * width C.table) *
          (7 * bitLength C.table.digits + 4) := by
  simpa only [code, cells_length C] using
    PESS.UnrankWordFinished.build_nativeEvents terminal
      ((boxSteps C.table.digits).zip C.table.rows) stateRegister rankRegister

def codeAt (w : ℕ) (bin : PreparedBin p) : PESS.UnrankWordFinished.Finished w 2 :=
  PESS.UnrankWordFinished.build terminal ((boxSteps bin.digits).zip bin.rows) stateRegister rankRegister

def inputsAt (w : ℕ) (bin : PreparedBin p) (z : ℕ) : Fin 2 → BitVec w :=
  fun i => if i.val = 0 then stateWord w (some bin.start) else BitVec.ofNat w z

def bitsAt (w : ℕ) (bin : PreparedBin p) (z : ℕ) : Option (List Bool) :=
  PESS.UnrankWordFinished.decode (codeAt w bin) (inputsAt w bin z)

def numbersAt (w : ℕ) (bin : PreparedBin p) (z : ℕ) : Option (List ℕ) :=
  (bitsAt w bin z).map (fun word => (parseBits bin.digits word).map PESS.CountingDigits.value)

theorem bitsAt_eq (w : ℕ) (hw : width C.table ≤ w) (z : C.ranked.Rank) :
    bitsAt w C.table z.val = PESS.CountingAutomaton.unrankFrom terminal (boxSteps C.table.digits)
      C.table.rows C.table.start z.val := by
  have hp : 2 ^ width C.table ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  exact PESS.UnrankWordFinished.build_refines ((width_pos C.table).trans_le hw)
    ((states_fit C.table).trans_le hp) terminal (boxSteps C.table.digits) C.table.rows
    (prepared_length C) (fun row hr v => (prepared_rows_fit C row hr v).trans_le hp)
    stateRegister rankRegister (inputsAt w C.table z.val) C.table.start z.val
    ((rank_fits C z).trans_le hp) rfl rfl

theorem numbersAt_eq (w : ℕ) (hw : width C.table ≤ w) (z : C.ranked.Rank) :
    numbersAt w C.table z.val = decodePrepared C.table z.val := by
  simp only [numbersAt, bitsAt_eq C w hw z, decodePrepared]

theorem bitsAt_length (w : ℕ) (z : ℕ) (word : List Bool)
    (h : bitsAt w C.table z = some word) : word.length = bitLength C.table.digits := by
  unfold bitsAt PESS.UnrankWordFinished.decode at h
  dsimp only at h
  split_ifs at h with hf
  · have he := Option.some.inj h
    rw [← he]
    simp only [PESS.UnrankWordExecution.bits, List.length_map, codeAt,
      PESS.UnrankWordFinished.build_choices_length, cells_length C]

end PESS.BinWordDecoder
