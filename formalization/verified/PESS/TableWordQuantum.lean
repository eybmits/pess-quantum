module

public import PESS.TableWordProgram
public import PESS.WordArithmeticQuantum

@[expose] public section

/-!
# Coherent execution of captured-table word programs

Each emitted block is either an actual native arithmetic word or the stated
fixed-table XOR-read primitive. Their clean quantum actions compose on a
shared SSA register file, with arbitrary entangled spectators. The complete
construction computes, copies selected output bits, and reverses every block.
-/

namespace PESS.TableWordQuantum

open TableWordProgram QuantumAmplification QuantumCleanCircuit QuantumAngleWorkspace
open QuantumAngleCircuit

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

abbrev Frame (w m r : ℕ) (J : Type*) := (Fin m → BitVec w) × (Word r × J)

structure PlacedBlock (w m : ℕ) where
  inputs : ℕ
  fits : inputs + 1 ≤ m
  block : TableWordProgram.Block w inputs

variable {w n m r : ℕ} {J : Type*}

def target (h : n + 1 ≤ m) : Fin m := ⟨n, by omega⟩
def prefixRegs (h : n + 1 ≤ m) (v : Fin m → BitVec w) : Fin n → BitVec w :=
  fun i => v ⟨i.val, by have := i.isLt; omega⟩
/-- The unselected SSA coordinates are explicit spectators. Empty positions
in this fixed-size view are zero padding, never copies of quantum inputs. -/
def tail (n : ℕ) (v : Fin m → BitVec w) : Fin m → BitVec w :=
  fun i => if n < i.val then v i else 0

def updateRegs (b : PlacedBlock w m) (v : Fin m → BitVec w) : Fin m → BitVec w :=
  Function.update v (target b.fits)
    (v (target b.fits) ^^^ b.block.eval (prefixRegs b.fits v))

theorem prefix_update (b : PlacedBlock w m) (v : Fin m → BitVec w) :
    prefixRegs b.fits (updateRegs b v) = prefixRegs b.fits v := by
  funext i
  apply Function.update_of_ne
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  change i.val = b.inputs at hv
  omega

theorem tail_update (b : PlacedBlock w m) (v : Fin m → BitVec w) :
    tail b.inputs (updateRegs b v) = tail b.inputs v := by
  funext i
  unfold tail
  split_ifs with h
  · apply Function.update_of_ne
    intro he
    have hv := congrArg Fin.val he
    change i.val = b.inputs at hv
    omega
  · rfl

theorem update_target (b : PlacedBlock w m) (v : Fin m → BitVec w) :
    updateRegs b v (target b.fits) = v (target b.fits) ^^^ b.block.eval (prefixRegs b.fits v) :=
  Function.update_self _ _ _

theorem updateRegs_involutive (b : PlacedBlock w m) : Function.Involutive (updateRegs b) := by
  intro v
  change Function.update (updateRegs b v) (target b.fits)
    (updateRegs b v (target b.fits) ^^^ b.block.eval (prefixRegs b.fits (updateRegs b v))) = v
  rw [prefix_update, update_target]
  funext i
  by_cases h : i = target b.fits
  · subst i
    simp only [Function.update_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp only [Function.update_of_ne h, updateRegs]

def blockBasis (b : PlacedBlock w m) (x : Frame w m r J) : Frame w m r J :=
  (updateRegs b x.1, x.2)

theorem blockBasis_involutive (b : PlacedBlock w m) :
    Function.Involutive (blockBasis (r := r) (J := J) b) := by
  intro x
  exact Prod.ext (updateRegs_involutive b x.1) rfl

def blockEquiv (b : PlacedBlock w m) : Frame w m r J ≃ Frame w m r J where
  toFun := blockBasis b
  invFun := blockBasis b
  left_inv := blockBasis_involutive b
  right_inv := blockBasis_involutive b

/-- The data seen by one arithmetic block: prefixRegs, target, and untouched tail. -/
def coordinates (h : n + 1 ≤ m) (x : Frame w m r J) :
    (Fin n → BitVec w) × (Word w × Frame w m r J) :=
  (prefixRegs h x.1, ((x.1 (target h)).toFin, (tail n x.1, x.2)))

theorem coordinates_injective (h : n + 1 ≤ m) :
    Function.Injective (coordinates (w := w) (r := r) (J := J) h) := by
  intro x y he
  have hp : prefixRegs h x.1 = prefixRegs h y.1 := congrArg Prod.fst he
  have ht : (x.1 (target h)).toFin = (y.1 (target h)).toFin := congrArg (fun z => z.2.1) he
  have hl : tail n x.1 = tail n y.1 := congrArg (fun z => z.2.2.1) he
  have ho : x.2 = y.2 := congrArg (fun z => z.2.2.2) he
  apply Prod.ext ?_ ho
  funext i
  by_cases hi : i.val < n
  · exact congrFun hp ⟨i.val, hi⟩
  · by_cases heq : i.val = n
    · have hit : i = target h := Fin.ext heq
      rw [hit]
      exact congrArg BitVec.ofFin ht
    · have hg : n < i.val := by omega
      simpa only [tail, hg, ↓reduceIte] using congrFun hl i

theorem fromBits_word (v : BitVec w) :
    fromBits w (fun i => v.getLsbD i.val) = v.toFin := by
  apply BooleanCompiler.state_ext
  intro i
  rw [fromBits_read]
  rfl

theorem full_output (p : WordArithmeticProgram.Program w n (n + 1)) (v : Fin n → BitVec w) :
    WordArithmeticQuantum.outputWord p TableWordProgram.outputWord v =
      (p.eval v (Fin.last n)).toFin := by
  simpa only [WordArithmeticQuantum.outputWord, TableWordProgram.outputWord] using
    fromBits_word (p.eval v (Fin.last n))

theorem wordXor_toFin (a b : BitVec w) : wordXor a.toFin b.toFin = (a ^^^ b).toFin := by
  apply Fin.ext
  change a.toNat ^^^ b.toNat = (a ^^^ b).toNat
  simp only [BitVec.toNat_xor]

variable [NeZero w]

def nativeEmbed (h : n + 1 ≤ m) (p : WordArithmeticProgram.Program w n (n + 1))
    (x : Frame w m r J) :
    BooleanCompiler.State (WordArithmeticQuantum.physicalBits p w) × Frame w m r J :=
  WordArithmeticQuantum.embed p TableWordProgram.outputWord (coordinates h x)

theorem nativeEmbed_injective (h : n + 1 ≤ m)
    (p : WordArithmeticProgram.Program w n (n + 1)) :
    Function.Injective (nativeEmbed (r := r) (J := J) h p) :=
  (WordArithmeticQuantum.embed_injective p TableWordProgram.outputWord).comp (coordinates_injective h)

theorem native_coordinates (h : n + 1 ≤ m) (p : WordArithmeticProgram.Program w n (n + 1))
    (x : Frame w m r J) :
    WordArithmeticQuantum.basis p TableWordProgram.outputWord (coordinates h x) =
      coordinates h (blockBasis ⟨n, h, .native p⟩ x) := by
  have hp := prefix_update (⟨n, h, .native p⟩ : PlacedBlock w m) x.1
  have ht := tail_update (⟨n, h, .native p⟩ : PlacedBlock w m) x.1
  have hv := update_target (⟨n, h, .native p⟩ : PlacedBlock w m) x.1
  simp only [coordinates, WordArithmeticQuantum.basis, blockBasis, hp, ht, hv,
    full_output, wordXor_toFin, Block.eval]

theorem native_basis_action (h : n + 1 ≤ m) (p : WordArithmeticProgram.Program w n (n + 1))
    (x : Frame w m r J) :
    ((classicalEquiv (WordArithmeticQuantum.code p TableWordProgram.outputWord)).prodCongr
      (Equiv.refl (Frame w m r J))) (nativeEmbed h p x) =
      nativeEmbed h p (blockBasis ⟨n, h, .native p⟩ x) := by
  have hb := WordArithmeticQuantum.basis_action p TableWordProgram.outputWord (coordinates h x)
  rw [native_coordinates h p x] at hb
  exact hb

variable [Fintype J]

/-- This is the actual matrix of the emitted arithmetic word, restricted to
its explicit clean input subspace; all unselected SSA registers are spectators. -/
noncomputable def nativeAction (h : n + 1 ≤ m)
    (p : WordArithmeticProgram.Program w n (n + 1)) (v : State (Frame w m r J)) :
    State (Frame w m r J) := fun x =>
  WordArithmeticQuantum.NativeMatrix.withSpectator (WordArithmeticQuantum.code p TableWordProgram.outputWord)
    (embedState (nativeEmbed h p) v) (nativeEmbed h p x)

theorem nativeAction_correct (h : n + 1 ≤ m)
    (p : WordArithmeticProgram.Program w n (n + 1)) (v : State (Frame w m r J)) :
    nativeAction h p v = permutationState (blockEquiv ⟨n, h, .native p⟩) v := by
  have he := refinement
    ((classicalEquiv (WordArithmeticQuantum.code p TableWordProgram.outputWord)).prodCongr
      (Equiv.refl (Frame w m r J)))
    (blockEquiv (r := r) (J := J) ⟨n, h, .native p⟩)
    (nativeEmbed h p) (native_basis_action h p) v
  funext x
  unfold nativeAction
  rw [WordArithmeticQuantum.NativeMatrix.withSpectator_eq]
  rw [he]
  exact embedState_apply _ (nativeEmbed_injective h p) _ x

/-- Reads retain a captured finite vector. This action is exactly that memory
primitive at the selected address and fresh result register. -/
noncomputable def runBlock (b : PlacedBlock w m) (v : State (Frame w m r J)) :
    State (Frame w m r J) :=
  match b with
  | ⟨n, h, .native p⟩ => nativeAction h p v
  | ⟨n, h, .fixedRead t a⟩ => permutationState (blockEquiv ⟨n, h, .fixedRead t a⟩) v

theorem runBlock_correct (b : PlacedBlock w m) (v : State (Frame w m r J)) :
    runBlock b v = permutationState (blockEquiv b) v := by
  rcases b with ⟨n, h, b⟩
  cases b with
  | native p => exact nativeAction_correct h p v
  | fixedRead t a => rfl

theorem runBlock_inverse (b : PlacedBlock w m) (v : State (Frame w m r J)) :
    runBlock b (runBlock b v) = v := by
  rw [runBlock_correct, runBlock_correct]
  funext x
  exact congrArg v (blockBasis_involutive b x)

/-- No arbitrary-function read is introduced by the hybrid interpreter. -/
theorem read_block_fixedMemory (h : n + 1 ≤ m) (t : Table w) (a : Fin n)
    (x : Frame w m r J) :
    bitRegister (prefixRegs h (blockBasis ⟨n, h, .fixedRead t a⟩ x).1 a,
      (blockBasis ⟨n, h, .fixedRead t a⟩ x).1 (target h)) =
    FixedMemory.readBasis (bitTable t) (bitRegister (prefixRegs h x.1 a, x.1 (target h))) := by
  have hp := prefix_update (⟨n, h, .fixedRead t a⟩ : PlacedBlock w m) x.1
  have ht := update_target (⟨n, h, .fixedRead t a⟩ : PlacedBlock w m) x.1
  change bitRegister (_, _) = _
  have he : (Block.fixedRead t a).eval (prefixRegs h x.1) = t.read (prefixRegs h x.1 a) :=
    congrArg Prod.snd (read_into_zero t (prefixRegs h x.1 a))
  simp only [blockBasis, hp, ht, he]
  exact read_refines_fixedMemory t (prefixRegs h x.1 a, x.1 (target h))

end PESS.TableWordQuantum
