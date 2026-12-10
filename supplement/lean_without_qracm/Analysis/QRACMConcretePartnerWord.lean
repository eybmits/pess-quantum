import Analysis.QRACMDrawPartner
import Analysis.QRACMConcreteTable
import PESS.BinWordPredicateResources
import PESS.TableWordQuantumResources
import PESS.TableWordPhase

/-! The captured partner dictionary takes a decoded original index and its
exact key. Its checked lookup executes over a fixed sorted word table. -/
namespace PESS.QRACMConcretePartnerWord

open QRACMConcreteTable SortedDictionary DenseAlgorithmBin QRACMDraw
open TableWordProgram TableWordQuantum QuantumAmplification QuantumCleanCircuit
open QuantumAngleWorkspace QuantumAngleCircuit

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

noncomputable section

variable (ws os : List ℕ)

abbrev pivotBits := ws.length+os.length
abbrev valueBits := (ws.sum+os.sum).size

def width : ℕ := max (pivotBits ws os+2) (valueBits ws os+2)

private theorem width_large : 1<width ws os := by
  have bound : pivotBits ws os+2≤width ws os := le_max_left ..
  omega

variable (sample : Finset (Input ws os))

abbrev table := prepareSample (key ws os) sample

def keys : Vector ℤ (table ws os sample).data.size :=
  Vector.ofFn (tableKey (key ws os) (table ws os sample))

def indices : Vector ℕ (table ws os sample).data.size :=
  Vector.ofFn fun i => (table ws os sample).data[i].val

private theorem size_eq : (table ws os sample).data.size=sample.card := by
  simp [table,prepareSample,prepare_size]

private theorem population_fit : Population ws os+1 < 2^width ws os := by
  have b := Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_left (pivotBits ws os+2) (valueBits ws os+2))
  have p : 0<Population ws os := by unfold Population; positivity
  change (2:ℕ)^(pivotBits ws os+2)≤2^width ws os at b
  rw [pow_add] at b
  change Population ws os*4≤_ at b
  omega

private theorem key_fit (x : Input ws os) : SignedWord.Fits (width ws os) (key ws os x) := by
  have b : valueBits ws os≤width ws os-1 := by
    have hb : valueBits ws os+2≤width ws os := le_max_right ..
    omega
  have k : keyNat ws os x < 2^(width ws os-1) :=
    ((key_bound ws os x).trans_lt (Nat.lt_size_self _)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) b)
  constructor
  · have hn : (0:ℤ)≤key ws os x := by unfold key; positivity
    have hp : (0:ℤ)≤(2:ℤ)^(width ws os-1) := by positivity
    omega
  · change (keyNat ws os x:ℤ)<(2:ℤ)^(width ws os-1)
    exact_mod_cast k

private theorem num_fit (x : Input ws os) : x.val < 2^width ws os :=
  x.isLt.trans (Nat.lt_of_succ_lt (population_fit ws os))

private theorem table_fit : (table ws os sample).data.size+1<2^width ws os := by
  rw [size_eq]
  have h := Finset.card_le_univ sample
  simp only [Fintype.card_fin] at h
  exact (Nat.add_le_add_right h 1).trans_lt (population_fit ws os)

def codeAt {w n : ℕ} (rank target : Fin n) : SignedKeyWordProgram.Code w n :=
  let seek := FixedLookupWordExecution.lookupCode w (keys ws os sample) target
  let finish := RankRecoveryWordProgram.code (indices ws os sample) (Population ws os)
    (Fin.castLE seek.code.le rank) seek.result
  ⟨seek.out+10,seek.code.append finish,RankRecoveryWordProgram.result⟩

def code {n : ℕ} (rank target : Fin n) : SignedKeyWordProgram.Code (width ws os) n :=
  codeAt ws os sample rank target

/-- Load the already prepared sample rather than reconstructing it in the
continuation. Only the two table vectors are materialized here. -/
def codeAtPrepared {w n : ℕ} (prepared : Prepared (Input ws os)) (rank target : Fin n) :
    SignedKeyWordProgram.Code w n :=
  let seek := FixedLookupWordExecution.lookupCode w
    (Vector.ofFn (tableKey (key ws os) prepared)) target
  let indices := Vector.ofFn (fun j : Fin prepared.data.size => prepared.data[j].val)
  let finish := RankRecoveryWordProgram.code indices (Population ws os)
    (Fin.castLE seek.code.le rank) seek.result
  ⟨seek.out+10,seek.code.append finish,RankRecoveryWordProgram.result⟩

theorem codeAtPrepared_eq {w n : ℕ} (rank target : Fin n) :
    codeAtPrepared (w:=w) ws os (table ws os sample) rank target=codeAt (w:=w) ws os sample rank target := rfl

/-- Word width covers a sentinel index for a failed decode. The flag is
therefore implicit in the index, and a failed decode always clears the mark. -/
def indexInput (x : Option (Input ws os)) : ℕ := (x.map Fin.val).getD (Population ws os)

def keyInput (x : Option (Input ws os)) : ℤ := (x.map (key ws os)).getD 0

def recover (x : Option (Input ws os)) : Option (Input ws os × Input ws os) :=
  x.bind (recoverPrepared (key ws os) Finset.univ (table ws os sample))

private theorem index_marker (x : Option (Input ws os)) :
    let N := (table ws os sample).data.size
    let i := (FixedLookup.lookup (fun j : Fin N => (keys ws os sample)[j]) (keyInput ws os x)).index
    (decide (indexInput ws os x<Population ws os) &&
      (i.map (fun j => decide (indexInput ws os x≠(indices ws os sample)[j]))).getD false) =
    (recover ws os sample x).isSome := by
  have hk : (fun i : Fin (table ws os sample).data.size => (keys ws os sample)[i]) =
      tableKey (key ws os) (table ws os sample) := by
    funext j
    simp [keys]
  dsimp only
  rw [hk]
  cases x with
  | none => simp [indexInput,recover]
  | some x =>
    simp only [indexInput,Option.map_some,Option.getD_some,x.isLt,decide_true,Bool.true_and,
      recover,Option.bind_some,recoverPrepared,Finset.mem_univ,↓reduceIte,keyInput,lookup]
    generalize (FixedLookup.lookup (tableKey (key ws os) (table ws os sample)) (key ws os x)).index = found
    cases found with
    | none => rfl
    | some j =>
      simp only [indices,Fin.getElem_fin,Vector.getElem_ofFn,Option.map_some,Option.getD_some,Option.bind_some]
      by_cases h : x=(table ws os sample).data[j.val]
      · simp [h]
      · have hv : x.val≠(table ws os sample).data[j.val].val := fun he => h (Fin.ext he)
        simp [h,hv]

/-- Every expected result agrees with the exact continuation, including an
invalid input word and the requirement that the stored index differ. -/
theorem codeAt_output {w n : ℕ} (wide : width ws os≤w) (rank target : Fin n)
    (values : Fin n → BitVec w) (x : Option (Input ws os))
    (hr : values rank=BitVec.ofNat w (indexInput ws os x))
    (hk : values target=SignedWord.encode w (keyInput ws os x)) :
    ((codeAt ws os sample rank target).code.eval values
      (codeAt ws os sample rank target).result).getLsbD 0 =
      (recover ws os sample x).isSome := by
  let N := (table ws os sample).data.size
  have hwidth : 1<w := (width_large ws os).trans_le wide
  have exp := Nat.pow_le_pow_right (by decide : 0<2) wide
  have pop : Population ws os+1<2^w := (population_fit ws os).trans_le exp
  have nt : (table ws os sample).data.size+1<2^w := (table_fit ws os sample).trans_le exp
  let seek := FixedLookupWordExecution.lookupCode w (keys ws os sample) target
  let i := (FixedLookup.lookup (fun j : Fin N => (keys ws os sample)[j]) (keyInput ws os x)).index
  have validKey : SignedWord.Fits w (keyInput ws os x) := by
    cases x with
    | none =>
      change SignedWord.Fits w 0
      constructor
      · exact neg_nonpos.mpr (by positivity)
      · positivity
    | some x => exact BinWordPredicate.fits_mono wide (key_fit ws os x)
  have validRank : indexInput ws os x<2^w := by
    cases x with
    | none => exact Nat.lt_of_succ_lt pop
    | some x => exact (num_fit ws os x).trans_le exp
  have capturedKeys (j : Fin N) : SignedWord.Fits w (keys ws os sample)[j] := by
    simpa only [keys,Fin.getElem_fin,Vector.getElem_ofFn,tableKey] using
      BinWordPredicate.fits_mono wide (key_fit ws os (table ws os sample).data[j.val])
  have ranks (j : Fin N) : (indices ws os sample)[j]<2^w := by
    simpa only [indices,Fin.getElem_fin,Vector.getElem_ofFn] using
      (num_fit ws os (table ws os sample).data[j.val]).trans_le exp
  have lookup := FixedLookupWordExecution.lookupCode_correct
    hwidth nt (keys ws os sample) capturedKeys target values
    (keyInput ws os x) validKey hk
  have preserved : seek.code.eval values (Fin.castLE seek.code.le rank)=
      BitVec.ofNat w (indexInput ws os x) := (seek.code.eval_prefix values rank).trans hr
  have finish := RankRecoveryWordProgram.code_correct (Nat.zero_lt_of_lt hwidth)
    (indices ws os sample) nt ranks (Population ws os)
    (indexInput ws os x) (Nat.lt_of_succ_lt pop) validRank i
    (Fin.castLE seek.code.le rank) seek.result (seek.code.eval values) preserved lookup
  rw [← index_marker ws os sample x]
  simpa only [codeAt,Program.eval_append,seek] using finish

theorem code_output {n : ℕ} (rank target : Fin n) (values : Fin n → BitVec (width ws os))
    (x : Option (Input ws os))
    (hr : values rank=BitVec.ofNat (width ws os) (indexInput ws os x))
    (hk : values target=SignedWord.encode (width ws os) (keyInput ws os x)) :
    ((code ws os sample rank target).code.eval values (code ws os sample rank target).result).getLsbD 0 =
      (recover ws os sample x).isSome := codeAt_output ws os sample le_rfl rank target values x hr hk

theorem codeAt_steps {w n : ℕ} (rank target : Fin n) :
    (codeAt (w:=w) ws os sample rank target).code.steps=26*(sample.card.log2+1)+13 := by
  simp only [codeAt,Program.steps_append,FixedLookupWordExecution.lookupCode_steps,size_eq,
    RankRecoveryWordProgram.code,Program.steps]

theorem codeAt_records {w n : ℕ} (rank target : Fin n) :
    (codeAt (w:=w) ws os sample rank target).code.capturedRecords=sample.card*(sample.card.log2+2)+1 := by
  simp only [codeAt,Program.capturedRecords_append,BinWordPredicateResources.lookup_records,
    RankRecoveryWordProgram.code,Program.capturedRecords,Op.capturedRecords,
    RankRecoveryWordProgram.rankTable,size_eq]
  ring

theorem code_steps {n : ℕ} (rank target : Fin n) :
    (code ws os sample rank target).code.steps=26*(sample.card.log2+1)+13 :=
  codeAt_steps ws os sample rank target

theorem code_records {n : ℕ} (rank target : Fin n) :
    (code ws os sample rank target).code.capturedRecords=sample.card*(sample.card.log2+2)+1 :=
  codeAt_records ws os sample rank target

attribute [local irreducible] code

instance widthNeZero : NeZero (width ws os) := ⟨(by have := width_large ws os; omega)⟩

def markBit {n : ℕ} (rank target : Fin n) :
    Fin 1 → Fin (code ws os sample rank target).out × Fin (width ws os) :=
  fun _ => ((code ws os sample rank target).result,⟨0,by have := width_large ws os; omega⟩)

/-- The captured lookup is clean on arbitrary spectator-entangled inputs. -/
theorem execute {n : ℕ} (rank target : Fin n) {J : Type*} [Fintype J] [DecidableEq J]
    (v : State (Frame (width ws os) n 1 J)) :
    compute (code ws os sample rank target).code (markBit ws os sample rank target)
      (embedState (embed (code ws os sample rank target).code) v) =
    embedState (embed (code ws os sample rank target).code)
      (permutationState (resultEquiv (code ws os sample rank target).code
        (markBit ws os sample rank target)) v) :=
  executes _ _ _

/-- Each coherent continuation reads logarithmically many records. Storage
charges even repeated references to the immutable table. -/
theorem resource_bounds {n : ℕ} (rank target : Fin n) :
    let D := code ws os sample rank target
    let H := 26*(sample.card.log2+1)+13
    let w := width ws os
    let bit := markBit ws os sample rank target
    tableReads D.code bit ≤ 2*H ∧
    retainedRecords D.code bit = 2*(sample.card*(sample.card.log2+2)+1) ∧
    nativeEvents D.code bit ≤ 2000*(n+H+1)*(w+1)^2*(H+1)+2 ∧
    activeBits D.code bit ≤ 200*(n+H+1)*(w+1)^2*(H+1)+2 := by
  let D := code ws os sample rank target
  let bit := markBit ws os sample rank target
  have hs : D.code.steps=26*(sample.card.log2+1)+13 := code_steps ws os sample rank target
  have hr : D.out=n+(26*(sample.card.log2+1)+13) :=
    D.code.registers_eq.trans (congrArg (n+·) hs)
  have hc : D.code.capturedRecords=sample.card*(sample.card.log2+2)+1 :=
    code_records ws os sample rank target
  refine ⟨(tableReads_bound D.code bit).trans (Nat.mul_le_mul_left 2 hs.le),
    (retainedRecords_eq D.code bit).trans (congrArg (2*·) hc), ?_,?_⟩
  · calc
      _ ≤ 2000*(D.out+1)*(width ws os+1)^2*(D.code.steps+1)+2*1 :=
        nativeEvents_polynomial D.code bit
      _ = _ := by rw [hs,hr]
  · calc
      _ ≤ 200*(D.out+1)*(width ws os+1)^2*(D.code.steps+1)+2*1 :=
        activeBits_polynomial D.code bit
      _ = _ := by rw [hs,hr]


/-- Append the immutable lookup to registers carrying the decoded index and
key, so the clean phase covers the whole decoder followed by one lookup. -/
def append {n m : ℕ} (decoder : Program (width ws os) n m) (rank target : Fin m) :
    SignedKeyWordProgram.Code (width ws os) n :=
  let seek := code ws os sample rank target
  ⟨seek.out, decoder.append seek.code, seek.result⟩

theorem append_phase {A : Type} {J : Type*} [Fintype A] [Fintype J] {n m : ℕ}
    (decoder : Program (width ws os) n m) (rank target : Fin m)
    (source : A → Frame (width ws os) n 1 J) (inj : Function.Injective source)
    (zero : ∀ a, (source a).2.1=0) (read : A → Option (Input ws os))
    (hr : ∀ a, decoder.eval (source a).1 rank=BitVec.ofNat (width ws os) (indexInput ws os (read a)))
    (hk : ∀ a, decoder.eval (source a).1 target=SignedWord.encode (width ws os) (keyInput ws os (read a)))
    (v : State A) :
    let D := append ws os sample decoder rank target
    let selected : Fin D.out × Fin (width ws os) := (D.result,⟨0,by have := width_large ws os; omega⟩)
    let e := TableWordPhase.source D.code source
    TableWordPhase.phase D.code selected (embedState e v) =
      embedState e (phaseFlip (fun a => (partnerRecover (key ws os) read sample a).isSome) v) := by
  dsimp only
  rw [TableWordPhase.phase_executes _ _ _ inj zero]
  congr 2
  funext a
  simpa only [TableWordPhase.marker,append,Program.eval_append,recover,partnerRecover] using
    code_output ws os sample rank target (decoder.eval (source a).1) (read a) (hr a) (hk a)

end
end PESS.QRACMConcretePartnerWord
