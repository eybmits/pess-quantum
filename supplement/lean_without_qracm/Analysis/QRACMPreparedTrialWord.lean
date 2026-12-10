import Analysis.QRACMPreparedTapedSearch

/-! Read a physically decoded half-word and select the first accepted
coherent trial with native word multiplexers. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedPivot WindowCappedTables WindowCappedHalves
open WindowCappedCoverage PaperWindowValidated DenseAlgorithmTape SearchExecution SearchReindex
open QuantumAlg AIGNative

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]

private theorem digits_mod (n v : ℕ) : PaddedDense.digits n (v % 2^n) = PaddedDense.digits n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    have hb : (v % (2^n*2)) % 2 = v%2 := Nat.mod_mod_of_dvd v (dvd_mul_left _ _)
    have hd : (v % (2^n*2))/2 = (v/2) % 2^n := by
      rw [Nat.mul_comm (2^n) 2, Nat.mod_mul_right_div_self]
    simp only [PaddedDense.digits,hb,hd,ih]

/-- The guarded original mask is in the actual native word register. Only
its original mask bits are read into the shared padded name. -/
def halfMarkerName (b : ℕ) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) : Option (BitVec b) :=
  let D := halfMarkerCode (w:=halfMarkerWidth ws d q z) (q:=q) ws d z (0:Fin 4) 1 2 3
  let values := D.code.eval (halfMarkerInputs ws d z v ix)
  if (values D.ok).getLsbD 0 then some (BitVec.ofNat b ((values D.word).toNat % 2^ws.length)) else none

theorem halfMarkerName_correct (b : ℕ) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) (hd : d≤ws.length) :
    halfMarkerName b ws d z v ix = (raw ws d q z v ix).map (wordName b) := by
  rw [←halfMarkerInputs_decode ws d z v ix hd]
  unfold halfMarkerName halfMarkerDecode
  dsimp only
  split
  · simp only [Option.map_some,wordName,Option.some.injEq]
    congr 1
    rw [← digits_mod, PaddedDense.code_digits _ _ (Nat.mod_lt _ (by positivity))]
  · rfl

variable (left right : List ℕ) (dl dr t : ℕ)

def readTapeAddress (b : ℕ) (seeds : Tape (Seeds left right dl dr) t)
    (z : TapedMarkDomain (q:=q) left right dl dr t) : Option (BitVec b) :=
  match z.2.2 with
  | .inl a => if z.1.1 then none else halfMarkerName b left dl (select seeds z.2.1).1 z.1.2 a
  | .inr a => if z.1.1 then halfMarkerName b right dr (select seeds z.2.1).2 z.1.2 a else none

omit [NeZero q] in
private theorem checkNoneTrial {A : Type} {b : ℕ} (f : A → ZMod q)
    (name : A → BitVec b) (r : ZMod q) : check f name r none = none := rfl

/-- No additional residue oracle is needed once the decoded lift passed its
ordinary-sum validation. -/
theorem readTapeAddress_correct (b : ℕ) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (z : TapedMarkDomain (q:=q) left right dl dr t) :
    readTapeAddress left right dl dr t b seeds z = tapedCheck left right dl dr t seeds (wordName b) (wordName b) z := by
  rcases z with ⟨⟨j,r⟩,i,a⟩
  cases j <;> cases a with
  | inl a =>
    simp [readTapeAddress,tapedCheck,validated,readAt,lread,rread,checkNoneTrial,halfMarkerName_correct,
      hl,halfMarker_checked]
  | inr a =>
    simp [readTapeAddress,tapedCheck,validated,readAt,lread,rread,checkNoneTrial,halfMarkerName_correct,
      hr,halfMarker_checked]


section Selector
open WordArithmeticProgram PaperWindowTickets

/-- The gate program consumes one candidate and one guard per trial. -/
structure FirstTrialWord (w n : ℕ) where
  out : ℕ
  code : Program w n out
  result : Fin out

def firstTrialWord {w n : ℕ} : List (Fin n × Fin n) → FirstTrialWord w n
  | [] => ⟨n+1,Program.single (.const 0),Fin.last n⟩
  | (f,v)::rest =>
    let later := firstTrialWord rest
    let select := Op.select (Fin.castLE later.code.le f) (Fin.castLE later.code.le v) later.result
    ⟨later.out+1,later.code.append (Program.single select),Fin.last later.out⟩

theorem firstTrialWord_correct {w n : ℕ} (entries : List (Fin n × Fin n)) (values : Fin n → BitVec w) :
    let C := firstTrialWord entries
    C.code.eval values C.result = firstWord (entries.map (fun p =>
      if (values p.1).getLsbD 0 then some (values p.2) else none)) := by
  induction entries with
  | nil => simp [firstTrialWord,firstWord,Op.eval]
  | cons p tail ih =>
    rcases p with ⟨f,v⟩
    simp only [firstTrialWord,Program.eval_append,Program.eval_single_last,Op.eval,Program.eval_prefix,List.map_cons]
    rw [ih]
    cases (values f).getLsbD 0 <;> simp [firstWord]

theorem firstTrialWord_cost {w n : ℕ} (entries : List (Fin n × Fin n)) :
    (firstTrialWord (w:=w) entries).code.cost = entries.length * (3*w) := by
  induction entries with
  | nil => simp [firstTrialWord,Program.single,Program.cost,Op.cost]
  | cons p tail ih =>
    rcases p with ⟨f,v⟩
    simp only [firstTrialWord,Program.cost_append,Program.single,Program.cost,Op.cost,Nat.add_zero,ih,List.length_cons]
    ring

def firstTrialWordBits {w n : ℕ} (entries : List (Fin n × Fin n))
    (j : Fin w) : Fin (firstTrialWord (w:=w) entries).out × Fin w :=
  ((firstTrialWord entries).result,j)

def nativeFirstTrialWord {w n : ℕ} [NeZero w] (entries : List (Fin n × Fin n)) :=
  WordArithmeticNative.native (firstTrialWord (w:=w) entries).code (firstTrialWordBits entries)

theorem nativeFirstTrialWord_events {w n : ℕ} [NeZero w] (entries : List (Fin n × Fin n)) :
    (nativeFirstTrialWord (w:=w) entries).eventCost.card ≤ 12*(n*w+1+entries.length*(3*w)) + 2*w := by
  let C := firstTrialWord (w:=w) entries
  have h := AIGNative.circuit_event_bound (compiled C.code).aig
    (WordArithmeticNative.refs C.code (firstTrialWordBits entries))
  have cap := compiled_size C.code
  have cost := firstTrialWord_cost (w:=w) entries
  change C.code.cost = entries.length*(3*w) at cost
  rw [cost] at cap
  exact h.trans (by omega)

theorem nativeFirstTrialWord_output {w n : ℕ} [NeZero w]
    (entries : List (Fin n × Fin n)) (values : Fin n → BitVec w) (j : Fin w) :
    let C := firstTrialWord (w:=w) entries
    Std.Sat.AIG.denote (assignment values) ⟨(compiled C.code).aig,
      WordArithmeticNative.refs C.code (firstTrialWordBits entries) j⟩ =
      (firstWord (entries.map (fun p => if (values p.1).getLsbD 0 then some (values p.2) else none))).getLsbD j.val := by
  dsimp only
  rw [WordArithmeticNative.output_denote]
  simp only [firstTrialWordBits,firstTrialWord_correct]


/-- Padded candidates with the nonzero search tags are never copied. -/
def readTapeTrial (rank : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t)))
    (b : ℕ) (seeds : Tape (Seeds left right dl dr) t) (h : Half q)
    (j : TicketSpace (TapeAddress (q:=q) left right dl dr t)) : Option (BitVec b) :=
  if valid : j.2.1.val < Fintype.card (TapeAddress (q:=q) left right dl dr t) then
    if j.2.2=0 then readTapeAddress left right dl dr t b seeds (h, rank.symm ⟨j.2.1.val,valid⟩) else none
  else none

theorem readTapeTrial_correct [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (b : ℕ) (seeds : Tape (Seeds left right dl dr) t) (h : Half q)
    (hl : dl≤left.length) (hr : dr≤right.length) (j : TicketSpace (TapeAddress (q:=q) left right dl dr t)) :
    readTapeTrial left right dl dr t (Fintype.equivFin _) b seeds h j =
      readOne (fun a => tapedCheck left right dl dr t seeds (wordName b) (wordName b) (h,a)) j := by
  unfold readTapeTrial readOne accepted searchMark decode addressMark
  by_cases hv : j.2.1.val < Fintype.card (TapeAddress (q:=q) left right dl dr t)
  · rw [dite_eq_left hv,ite_eq_left hv,dite_eq_left hv]
    by_cases htag : j.2.2=0
    · rw [ite_eq_left htag,readTapeAddress_correct left right dl dr t b seeds hl hr]
      let o := tapedCheck left right dl dr t seeds (wordName b) (wordName b)
        (h,(Fintype.equivFin (TapeAddress (q:=q) left right dl dr t)).symm ⟨j.2.1.val,hv⟩)
      change o = if o.isSome && decide (j.2.2=0) then o else none
      cases o <;> simp [htag]
    · simp [htag]
  · rw [dite_eq_right hv,ite_eq_right hv]
    simp

def trialRefs (c : ℕ) : List (Fin (c+c) × Fin (c+c)) :=
  List.ofFn (fun j : Fin c => (j.castAdd c,j.natAdd c))

def trialNames {c b : ℕ} (options : Fin c → Option (BitVec b)) : Fin (c+c) → BitVec b :=
  Fin.addCases (fun j => booleanWord b (options j).isSome) (fun j => (options j).getD 0)

theorem firstTrialWord_names {c b : ℕ} [NeZero b] (options : Fin c → Option (BitVec b)) :
    let C := firstTrialWord (w:=b) (trialRefs c)
    C.code.eval (trialNames options) C.result = firstWord (List.ofFn options) := by
  dsimp only
  rw [firstTrialWord_correct]
  unfold trialRefs
  rw [List.map_ofFn]
  apply congrArg firstWord
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,trialNames,Fin.addCases_left,Fin.addCases_right]
  cases options j <;> simp [booleanWord,NeZero.pos b]

/-- The selected word to XOR into the original mask is computed by the
literal native selector on the checked outputs of the retained tables. -/
theorem firstTrialWord_recovers [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (b c : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t) (h : Half q)
    (hl : dl≤left.length) (hr : dr≤right.length) (js : Fin c → TicketSpace (TapeAddress (q:=q) left right dl dr t)) :
    let C := firstTrialWord (w:=b) (trialRefs c)
    C.code.eval (trialNames (fun j => readTapeTrial left right dl dr t (Fintype.equivFin _) b seeds h (js j))) C.result =
      readTrials (fun a => tapedCheck left right dl dr t seeds (wordName b) (wordName b) (h,a)) c js := by
  dsimp only
  rw [firstTrialWord_names]
  unfold readTrials
  apply congrArg firstWord
  apply congrArg List.ofFn
  funext j
  exact readTapeTrial_correct left right dl dr t b seeds h hl hr (js j)

end Selector

end
end PESS.QRACMPrepared
