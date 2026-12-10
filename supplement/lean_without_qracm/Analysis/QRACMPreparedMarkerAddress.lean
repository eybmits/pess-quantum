import Analysis.QRACMConcreteCorrectionReader
import Historical.WindowCappedPivot

/-! Lift a modular query and load the chosen pivot label from the captured tape. -/
namespace PESS.QRACMPrepared

open TableWordProgram SignedWordProgram CorrectionAccess CorrectionRank CountingEncoding CountingDigits
open PivotAccess WindowCappedPivot

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

private def halfAddressLabel (w : ℕ) {t p : ℕ} (zs : Fin t → Fin p) : Table w where
  size := t
  entries := Vector.ofFn fun i : Fin t => BitVec.ofNat w (zs i).val

/-- Read one captured label and form the integer lift of the input residue. -/
def halfAddressCode {w n t p : ℕ} (q : ℕ) (zs : Fin t → Fin p) (r lift row : Fin n) :
    Program w n (n+4) :=
  .step (.arithmetic (.const (BitVec.ofNat w q))) <|
  .step (.arithmetic (.multiply (old lift 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.add (old r 2) (fresh (n:=n) (k:=2) 1 (by decide)))) <|
  .step (.read (halfAddressLabel w zs) (old row 3)) <|
  .done _

def halfLiftOut {n : ℕ} : Fin (n+4) := fresh 2 (by decide)
def halfLabelOut {n : ℕ} : Fin (n+4) := fresh 3 (by decide)

/-- Every legal modular lift and tape row is computed exactly before the
correction traversal, by three arithmetic blocks and one coherent read. -/
theorem halfAddressCode_correct {w n t p : ℕ} (q : ℕ) (zs : Fin t → Fin p)
    (r lift row : Fin n) (values : Fin n → BitVec w) (i : Fin t) (v k : ℕ)
    (hi : i.val < 2^w) (hr : values r = BitVec.ofNat w v) (hlift : values lift = BitVec.ofNat w k)
    (hrow : values row = BitVec.ofNat w i.val) :
    let F := (halfAddressCode q zs r lift row).eval values
    F halfLiftOut = BitVec.ofNat w (v+q*k) ∧ F halfLabelOut = BitVec.ofNat w (zs i).val := by
  have hir : (BitVec.ofNat w i.val).toNat < (halfAddressLabel w zs).size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    exact i.isLt
  have H := Table.read_entry (halfAddressLabel w zs) (BitVec.ofNat w i.val) hir
  simp only [halfAddressLabel, Vector.getElem_ofFn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at H
  dsimp only
  simp only [halfAddressCode, halfLiftOut, halfLabelOut, Program.eval, Op.eval,
    WordArithmeticProgram.Op.eval, snoc_old (n:=n) (k:=0), snoc_old (n:=n) (k:=1),
    snoc_old (n:=n) (k:=2),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=2),snoc_fresh (n:=n) (k:=3),old_zero,Nat.reduceLT,↓reduceDIte,hr,hlift,hrow]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm k q]
  exact ⟨rfl,H⟩

variable {q : ℕ} [NeZero q]

theorem halfPrime_ne (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    NeZero (modulus ws z.1.val) :=
  ⟨Nat.mul_ne_zero (Nat.succ_ne_zero _) (SmallSchedule.pr ws d z.1.val z.1.property).ne_zero⟩

theorem halfEmptyPrime_ne (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    NeZero (modulus [] z.1.val) :=
  ⟨Nat.mul_ne_zero (by decide) (SmallSchedule.pr ws d z.1.val z.1.property).ne_zero⟩

/-- Reuse the correction operator with the actual half's word layout and
module, before reading its ordinary pivot rows. -/
def halfCorrection {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) : UnrankWordFinished.Finished w n :=
  let _ := halfPrime_ne ws d z
  let a := halfAddressCode (w:=w) q z.2 r lift row
  let c := QRACMConcreteCorrectionReader.reader (w:=w) ws [] z.1.val halfLiftOut halfLabelOut
    (old rank 4) d (correctionCap d 0 (SmallSchedule.w ws d))
  ⟨c.out,a.append c.code,c.flag,c.choices⟩

/-- Same correction as the half decoder at every input and retained label,
including rejected correction classes and out-of-range rank results. -/
theorem halfCorrection_eq {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w) (v : ZMod q) (ix : Address ws d q)
    (hd : d≤ws.length) (hWidth : ws.sum+q < 2^w)
    (hRow : ix.2.1.val < 2^w) (hRank : ix.2.2.val < 2^w)
    (hDecoder : letI := halfPrime_ne ws d z
      BinWordDecoder.width (bin ws [] z.1.val d
        ((v.val+q*ix.1.val:ℕ)-(z.2 ix.2.1).val:ℤ)) ≤ w)
    (hr : values r = BitVec.ofNat w v.val) (hlift : values lift = BitVec.ofNat w ix.1.val)
    (hrow : values row = BitVec.ofNat w ix.2.1.val) (hrank : values rank = BitVec.ofNat w ix.2.2.val) :
    letI := halfPrime_ne ws d z
    let b := bin ws [] z.1.val d ((v.val+q*ix.1.val:ℕ)-(z.2 ix.2.1).val:ℤ)
    (UnrankWordFinished.decode (halfCorrection (q:=q) ws d z r lift row rank) values).map
      (fun bits => (parseBits (digits ws [] z.1.val) bits).map CountingDigits.value) =
      if b.size ≤ correctionCap d 0 (SmallSchedule.w ws d) then decodePrepared b ix.2.2.val else none := by
  let _ := halfPrime_ne ws d z
  let F := halfAddressCode (w:=w) q z.2 r lift row
  have hL : ix.1.val ≤ ws.sum/q := by have := ix.1.isLt; omega
  have hh : q*ix.1.val ≤ ws.sum :=
    (Nat.mul_le_mul_left q hL).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ws.sum q)
  have hs : v.val + q*ix.1.val < 2^w := by have := v.val_lt; omega
  have ha := halfAddressCode_correct q z.2 r lift row values ix.2.1 v.val ix.1.val
    hRow hr hlift hrow
  have ht := (F.eval_prefix values rank).trans hrank
  have ht' : F.eval values (old rank 4) = BitVec.ofNat w ix.2.2.val := ht
  have H := QRACMConcreteCorrectionReader.reader_eq ws [] z.1.val halfLiftOut halfLabelOut (old rank 4)
    d (correctionCap d 0 (SmallSchedule.w ws d)) (v.val+q*ix.1.val) (z.2 ix.2.1).val ix.2.2.val
    (F.eval values) hd (z.2 ix.2.1).isLt hDecoder hs hRank ha.1 ha.2 ht'
  simpa only [halfCorrection, UnrankWordFinished.decode, Program.eval_append, F] using H

omit [NeZero q] in
/-- The extra word-level work for the half address is constant, and the
correction traversal is linear in the actual half length. -/
theorem halfCorrection_steps {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) :
    (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).code.steps = 14*ws.length+20 := by
  let _ := halfPrime_ne ws d z
  simp only [halfCorrection, Program.steps_append, QRACMConcreteCorrectionReader.reader_steps,
    halfAddressCode, Program.steps, List.length_nil, Nat.add_zero]
  omega

def halfCorrectionTarget {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) : Fin (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).out :=
  let _ := halfPrime_ne ws d z
  let c := QRACMConcreteCorrectionReader.reader (w:=w) ws [] z.1.val halfLiftOut halfLabelOut
    (old rank 4) d (correctionCap d 0 (SmallSchedule.w ws d))
  Fin.castLE c.code.le halfLiftOut

omit [NeZero q] in
theorem halfCorrectionTarget_correct {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w) (i : Fin (4000*SmallSchedule.w ws d))
    (v k : ℕ) (hi : i.val < 2^w) (hr : values r = BitVec.ofNat w v)
    (hlift : values lift = BitVec.ofNat w k) (hrow : values row = BitVec.ofNat w i.val) :
    let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
    c.code.eval values (halfCorrectionTarget (q:=q) ws d z r lift row rank) =
      BitVec.ofNat w (v+q*k) := by
  let _ := halfPrime_ne ws d z
  let c := QRACMConcreteCorrectionReader.reader (w:=w) ws [] z.1.val halfLiftOut halfLabelOut
    (old rank 4) d (correctionCap d 0 (SmallSchedule.w ws d))
  exact (c.code.eval_prefix ((halfAddressCode q z.2 r lift row).eval values) halfLiftOut).trans
    (halfAddressCode_correct q z.2 r lift row values i v k hi hr hlift hrow).1

omit [NeZero q] in
theorem halfCorrection_choices_length {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) :
    (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).choices.length = 2*ws.length := by
  let _ := halfPrime_ne ws d z
  have hl := (BinWordDecoder.cells_length (CorrectionCircuit.certified ws [] z.1.val d 0)).trans
      (IntegerRunResources.digit_lengths ws [] z.1.val).1
  simpa only [halfCorrection, QRACMConcreteCorrectionReader.reader,
    QRACMConcreteCorrectionReader.unrank, List.length_map, UnrankWordFinished.build_choices_length,
    CorrectionCircuit.certified, List.length_nil, Nat.add_zero] using hl

omit [NeZero q] in
theorem halfCorrection_records {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) :
    (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).code.capturedRecords =
      4000*SmallSchedule.w ws d + (6*ws.length+2)*(2*modulus ws z.1.val+1) := by
  let _ := halfPrime_ne ws d z
  simp only [halfCorrection, Program.capturedRecords_append, QRACMConcreteCorrectionReader.reader_records,
    halfAddressCode, halfAddressLabel, Program.capturedRecords, Op.capturedRecords,
    List.length_nil, Nat.add_zero, Nat.zero_add]
  ring

open TableWordQuantum QuantumAmplification QuantumCleanCircuit

omit [NeZero q] in
/-- Ledger for the actual clean register computation. It covers the
chosen label read and modular lift as well as correction traversal. -/
theorem halfCorrection_read_cost {w n t : ℕ} [NeZero w] (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n)
    (out : Fin t → Fin (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).out × Fin w) :
    let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
    let H := 14*ws.length+20
    tableReads c.code out ≤ 2*H ∧
      retainedRecords c.code out =
        2*(4000*SmallSchedule.w ws d + (6*ws.length+2)*(2*modulus ws z.1.val+1)) ∧
      nativeEvents c.code out ≤ 2000*(n+H+1)*(w+1)^2*(H+1)+2*t ∧
      activeBits c.code out ≤ 200*(n+H+1)*(w+1)^2*(H+1)+2*t := by
  intro c H
  have hs : c.code.steps = H := halfCorrection_steps ws d z r lift row rank
  have ho : c.out = n+H := c.code.registers_eq.trans (congrArg (n+·) hs)
  refine ⟨(tableReads_bound c.code out).trans (Nat.mul_le_mul_left 2 hs.le),
    (retainedRecords_eq c.code out).trans (congrArg (2*·) (halfCorrection_records ws d z r lift row rank)),
    ?_,?_⟩
  · calc
      _ ≤ 2000*(c.out+1)*(w+1)^2*(c.code.steps+1)+2*t := nativeEvents_polynomial c.code out
      _ = _ := by rw [hs,ho]
  · calc
      _ ≤ 200*(c.out+1)*(w+1)^2*(c.code.steps+1)+2*t := activeBits_polynomial c.code out
      _ = _ := by rw [hs,ho]

end
end PESS.QRACMPrepared
