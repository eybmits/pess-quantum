import Analysis.QRACMConcreteCorrectionStart
import Historical.IntegerRunResourcesTrial

/-! Address arithmetic followed by the shared correction traversal. A
single captured guard row enforces the same truncation used by either
dictionary reader. -/
namespace PESS.QRACMConcreteCorrectionReader

open CorrectionAccess CorrectionRank CountingAutomaton CountingDigits CountingEncoding
open TableWordProgram SignedWordProgram UnrankWordProgram
open UnrankWordFinished

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable (ws os : List ℕ) (p : ℕ) [NeZero (modulus ws p)]

def headGuard (w cap : ℕ) : Table w where
  size := 2*modulus ws p+1
  entries := Vector.ofFn fun i : Fin (2*modulus ws p+1) =>
    if h : i.val=0 then 0 else
      BitVec.ofNat w (if (rows (digits ws os p)).1.1[i.val-1]'(by have := i.isLt; omega)≤cap then 1 else 0)

private theorem guard_value {w cap : ℕ} (d : ℕ) (v : ℤ)
    (bound : 2*modulus ws p<2^w) :
    ((headGuard ws os p w cap).read
      (stateWord w (some (bin ws os p d v).start))).getLsbD 0 =
      decide ((bin ws os p d v).size≤cap) := by
  let b := bin ws os p d v
  have ha := b.start.isLt
  have hfit : b.start.val+1<2^w := by omega
  have inTable : b.start.val+1 < (headGuard ws os p w cap).size := by
    change _ < 2*modulus ws p+1
    omega
  change ((headGuard ws os p w cap).read (BitVec.ofNat w (b.start.val+1))).getLsbD 0 = decide (b.size≤cap)
  have readable : (BitVec.ofNat w (b.start.val+1)).toNat<(headGuard ws os p w cap).size := by
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hfit] using inTable
  rw [Table.read_entry _ _ readable]
  simp only [headGuard,Vector.getElem_ofFn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hfit,
    Nat.add_one_ne_zero,↓reduceDIte,Nat.add_sub_cancel]
  have hs : (rows (digits ws os p)).1.1[b.start.val] = b.size := rfl
  rw [hs]
  have wp : 0<w := by
    have mpos : 0<modulus ws p := Nat.pos_of_ne_zero (NeZero.ne _)
    by_contra! h
    obtain rfl : w=0 := by omega
    simp only [pow_zero] at bound
    omega
  by_cases h : b.size≤cap <;> simp [h,wp]

def gate {w n : ℕ} (cap : ℕ) (state flag : Fin n) : Program w n (n+3) :=
  .step (.read (headGuard ws os p w cap) state) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=2) 0 (by decide)) (old flag 2)
    (fresh (n:=n) (k:=2) 1 (by decide)))) <|
  .done _

private def gateOut {n : ℕ} : Fin (n+3) := fresh 2 (by decide)

private theorem gate_eval {w n : ℕ} (cap : ℕ) (state flag : Fin n) (values : Fin n → BitVec w) :
    (gate ws os p cap state flag).eval values gateOut =
      if ((headGuard ws os p w cap).read (values state)).getLsbD 0 then values flag else 0 := by
  simp only [gate,gateOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_fresh (n:=n) (k:=0),
    snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    old_zero,Nat.reduceLT,↓reduceDIte]

def unrank {w n : ℕ} (rank : Fin n) (d : ℕ) :
    Finished w (n+9) :=
  let b := bin ws os p d 0
  UnrankWordFinished.build terminal ((boxSteps b.digits).zip b.rows)
    QRACMConcreteCorrectionStart.out (old rank 9)

def reader {w n : ℕ} (v j rank : Fin n) (d cap : ℕ) : Finished w n :=
  let initCode := QRACMConcreteCorrectionStart.code ws.length d p v j
  let u := unrank (w:=w) ws os p rank d
  let f := gate ws os p cap (Fin.castLE u.code.le QRACMConcreteCorrectionStart.out) u.flag
  ⟨u.out+3,(initCode.append u.code).append f,gateOut,u.choices.map (Fin.castLE f.le)⟩

private theorem cells_eq (d : ℕ) (s : ℤ) :
    ((boxSteps (bin ws os p d 0).digits).zip (bin ws os p d 0).rows) =
    ((boxSteps (bin ws os p d s).digits).zip (bin ws os p d s).rows) := rfl

/-- All decoded outputs agree with the truncated correction stage of the
classical reader, with the target and rank supplied as quantum-word inputs. -/
theorem reader_eq {w n : ℕ} (vr jr rank : Fin n) (d cap v j i : ℕ)
    (values : Fin n → BitVec w) (hd : d≤ws.length) (hj : j<p)
    (wide : BinWordDecoder.width (bin ws os p d ((v:ℤ)-(j:ℤ)))≤w)
    (hv : v<2^w) (hi : i<2^w)
    (hvr : values vr=BitVec.ofNat w v) (hjr : values jr=BitVec.ofNat w j)
    (hrank : values rank=BitVec.ofNat w i) :
    (UnrankWordFinished.decode (reader ws os p vr jr rank d cap) values).map
      (fun bits => (parseBits (digits ws os p) bits).map CountingDigits.value) =
      let b := bin ws os p d ((v:ℤ)-(j:ℤ))
      if b.size≤cap then decodePrepared b i else none := by
  let s := (v:ℤ)-(j:ℤ)
  let b := bin ws os p d s
  let u := unrank (w:=w) ws os p rank d
  let initCode := QRACMConcreteCorrectionStart.code (w:=w) ws.length d p vr jr
  let r := initCode.eval values
  have nwidth : 0<w := (BinWordDecoder.width_pos b).trans_le wide
  have states : 2*modulus ws p<2^w :=
    (BinWordDecoder.states_fit b).trans_le (Nat.pow_le_pow_right (by decide) wide)
  have hw : 2*p<2^w := by
    have bound : p≤modulus ws p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (Nat.mul_le_mul_left 2 bound).trans_lt states
  have hstart : r QRACMConcreteCorrectionStart.out=stateWord w (some b.start) :=
    QRACMConcreteCorrectionStart.code_correct ws os p d v j vr jr values hd hv hj hw hvr hjr
  have hindex : r (old rank 9)=BitVec.ofNat w i := (initCode.eval_prefix values rank).trans hrank
  let C := CorrectionCircuit.certified ws os p d s
  have hdecode : UnrankWordFinished.decode u r =
      CountingAutomaton.unrankFrom terminal (boxSteps b.digits) b.rows b.start i := by
    dsimp only [u,unrank]
    rw [cells_eq ws os p d s]
    exact UnrankWordFinished.build_refines nwidth states terminal (boxSteps b.digits) b.rows
      (BinWordDecoder.prepared_length C)
      (fun row hm v => (BinWordDecoder.prepared_rows_fit C row hm v).trans_le
        (Nat.pow_le_pow_right (by decide) wide))
      QRACMConcreteCorrectionStart.out (old rank 9) r b.start i hi hstart hindex
  have check : ((headGuard ws os p w cap).read (stateWord w (some b.start))).getLsbD 0 =
      decide (b.size≤cap) := guard_value ws os p (w:=w) (cap:=cap) d s states
  change _ = if b.size≤cap then decodePrepared b i else none
  let state := Fin.castLE u.code.le (QRACMConcreteCorrectionStart.out)
  have g : (u.code.eval r) state=stateWord w (some b.start) :=
    (u.code.eval_prefix r QRACMConcreteCorrectionStart.out).trans hstart
  simp only [UnrankWordFinished.decode,reader,Program.eval_append]
  change ((if ((gate ws os p cap state u.flag).eval (u.code.eval r) gateOut).getLsbD 0
      then some (UnrankWordExecution.bits ((gate ws os p cap state u.flag).eval (u.code.eval r))
        (u.choices.map (Fin.castLE (gate (w:=w) ws os p cap state u.flag).le))) else none).map
        (fun bits => (parseBits (digits ws os p) bits).map CountingDigits.value))=_
  rw [gate_eval,g,check]
  by_cases hc : b.size≤cap
  · simp only [hc,decide_true,↓reduceIte,UnrankWordFinished.bits_prefix]
    change (UnrankWordFinished.decode u r).map _=_
    rw [hdecode]
    rfl
  · simp [hc]


private theorem cells_length (d : ℕ) :
    ((boxSteps (bin ws os p d 0).digits).zip (bin ws os p d 0).rows).length =
      2*ws.length+os.length := by
  let C := CorrectionCircuit.certified ws os p d 0
  exact (BinWordDecoder.cells_length C).trans (IntegerRunResources.digit_lengths ws os p).1

theorem reader_steps {w n : ℕ} (v j rank : Fin n) (d cap : ℕ) :
    (reader (w:=w) ws os p v j rank d cap).code.steps=7*(2*ws.length+os.length)+16 := by
  simp only [reader,Program.steps_append,QRACMConcreteCorrectionStart.code_steps,unrank,
    UnrankWordFinished.build_steps,gate,Program.steps,cells_length]
  omega

theorem reader_records {w n : ℕ} (v j rank : Fin n) (d cap : ℕ) :
    (reader (w:=w) ws os p v j rank d cap).code.capturedRecords=
      (3*(2*ws.length+os.length)+2)*(2*modulus ws p+1) := by
  simp only [reader,Program.capturedRecords_append,QRACMConcreteCorrectionStart.code_records,
    unrank,UnrankWordFinished.build_capturedRecords,gate,Program.capturedRecords,Op.capturedRecords,
    headGuard,cells_length]
  ring

open TableWordQuantum QuantumAmplification QuantumCleanCircuit QuantumAngleWorkspace QuantumAngleCircuit

attribute [local irreducible] reader

/-- The arithmetic and shared-row decoder executes cleanly, and any subset
of its flag and choice wires can be copied to the output workspace. -/
theorem execute {w n r : ℕ} [NeZero w] {J : Type*} [Fintype J] [DecidableEq J]
    (v j rank : Fin n) (d cap : ℕ)
    (out : Fin r → Fin (reader (w:=w) ws os p v j rank d cap).out × Fin w)
    (input : State (Frame w n r J)) :
    let D := reader (w:=w) ws os p v j rank d cap
    compute D.code out (embedState (embed D.code) input) =
      embedState (embed D.code) (permutationState (resultEquiv D.code out) input) :=
  executes _ _ _

/-- This counter charges the reads and the captured rows of both passes of
the clean correction circuit. -/
theorem read_cost {w n r : ℕ} [NeZero w] (v j rank : Fin n) (d cap : ℕ)
    (out : Fin r → Fin (reader (w:=w) ws os p v j rank d cap).out × Fin w) :
    let D := reader (w:=w) ws os p v j rank d cap
    let H := 7*(2*ws.length+os.length)+16
    tableReads D.code out ≤ 2*H ∧
    retainedRecords D.code out = 2*((3*(2*ws.length+os.length)+2)*(2*modulus ws p+1)) ∧
    nativeEvents D.code out ≤ 2000*(n+H+1)*(w+1)^2*(H+1)+2*r ∧
    activeBits D.code out ≤ 200*(n+H+1)*(w+1)^2*(H+1)+2*r := by
  let D := reader (w:=w) ws os p v j rank d cap
  have hs : D.code.steps=7*(2*ws.length+os.length)+16 := reader_steps ws os p v j rank d cap
  have hr : D.out=n+(7*(2*ws.length+os.length)+16) :=
    D.code.registers_eq.trans (congrArg (n+·) hs)
  refine ⟨(tableReads_bound D.code out).trans (Nat.mul_le_mul_left 2 hs.le),
    (retainedRecords_eq D.code out).trans (congrArg (2*·) (reader_records ws os p v j rank d cap)),
    ?_,?_⟩
  · calc
      _ ≤ 2000*(D.out+1)*(w+1)^2*(D.code.steps+1)+2*r := nativeEvents_polynomial D.code out
      _ = _ := by rw [hs,hr]
  · calc
      _ ≤ 200*(D.out+1)*(w+1)^2*(D.code.steps+1)+2*r := activeBits_polynomial D.code out
      _ = _ := by rw [hs,hr]

end PESS.QRACMConcreteCorrectionReader
