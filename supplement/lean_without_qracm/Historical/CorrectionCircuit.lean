import Historical.DictionaryAddress
import PESS.BinWordDecoder
import PESS.TableWordQuantumResources

/-! The binary program for the signed correction DP. The same captured rows
serve every residue and support. Only the start-state input changes. -/
namespace PESS.CorrectionCircuit
open CorrectionRank CorrectionAccess CountingEncoding CountingDigits
open BinWordDecoder TableWordQuantum QuantumAmplification QuantumCleanCircuit
open QuantumAngleWorkspace QuantumAngleCircuit

variable (ws os : List ℕ) (p : ℕ) [NeZero (modulus ws p)]

def certified (d : ℕ) (t : ℤ) : CountingBox.Certified (digits ws os p)
    ((target ws d t : ℤ) : ZMod (modulus ws p)) :=
  ⟨bin ws os p d t, select_eq _ _⟩

/-- The program and captured tables are independent of the key being queried. -/
theorem shared (d d' : ℕ) (t t' : ℤ) :
    code (bin ws os p d t) = code (bin ws os p d' t') := rfl

theorem numerals (d : ℕ) (t : ℤ) (i : ℕ) (hi : i < 2^width (bin ws os p d t)) :
    numbers (bin ws os p d t) i = decodePrepared (bin ws os p d t) i := by
  let C := certified ws os p d t
  let b := C.table
  have bitLaw : bits b i = CountingAutomaton.unrankFrom terminal
      (boxSteps b.digits) b.rows b.start i :=
    UnrankWordFinished.build_refines (width_pos b) (states_fit b) terminal (boxSteps b.digits)
      b.rows (prepared_length C) (prepared_rows_fit C) stateRegister rankRegister
      (inputs b i) b.start i hi rfl rfl
  change numbers b i = decodePrepared b i
  simp only [numbers, bitLaw, decodePrepared]

omit [NeZero (modulus ws p)] in
theorem length_digits : bitLength (digits ws os p) = 2*ws.length+os.length := by
  unfold digits
  rw [CountingRankerCost.reduced_bitLength]
  simp [CountingResource.programBits,program,signedDigit,binaryDigit,List.map_map,Function.comp_def]
  omega

variable (d : ℕ) (t : ℤ)
local notation "B" => bin ws os p d t
local notation "D" => code B

/-- On arbitrary spectator-entangled inputs the work registers are restored.
The output bits can be the flag and the digit-choice wires of the decoder. -/
theorem read_bits {r : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (out : Fin r → Fin (D).out × Fin (width B))
    (v : State (Frame (width B) 2 r J)) :
    compute (D).code out (embedState (embed (D).code) v) =
      embedState (embed (D).code) (permutationState (resultEquiv (D).code out) v) :=
  executes _ _ _

theorem query_cost {r : ℕ} (out : Fin r → Fin (D).out × Fin (width B)) :
    let H := 2*ws.length+os.length
    tableReads (D).code out ≤ 2*(7*H+4) ∧
    retainedRecords (D).code out = 2*((3*H+1)*(2*modulus ws p+1)) ∧
    nativeEvents (D).code out ≤ 2000*((D).out+1)*(width B+1)^2*(7*H+5)+2*r ∧
    activeBits (D).code out ≤ 200*((D).out+1)*(width B+1)^2*(7*H+5)+2*r := by
  have hb : bitLength (B).digits = 2*ws.length+os.length := length_digits ws os p
  let C := certified ws os p d t
  have hs : (D).code.steps = 7*(2*ws.length+os.length)+4 := (code_steps C).trans (by rw [← hb]; rfl)
  have hr : (D).code.capturedRecords = _ := code_capturedRecords C
  dsimp only
  refine ⟨(tableReads_bound (D).code out).trans (by rw [hs]), ?_,?_,?_⟩
  · rw [retainedRecords_eq,hr]
    change 2*((3*bitLength (B).digits+1)*(2*modulus ws p+1)) = _
    rw [hb]
  · simpa only [hs, Nat.add_assoc] using nativeEvents_polynomial (D).code out
  · simpa only [hs, Nat.add_assoc] using activeBits_polynomial (D).code out
end PESS.CorrectionCircuit
