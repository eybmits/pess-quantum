import Historical.NativeRead
import PESS.CompactSearchExecution

/-! Exact substitution of ordinary native circuits for captured table reads
through the actual compact marker's compute, phase and uncompute lists, and
through its fixed-iteration search. The comparison is on arbitrary complex
amplitudes and retains all unselected word registers as spectators. -/
namespace PESS.PaperMarkerRead

open TableWordProgram TableWordQuantum QuantumAmplification QuantumCleanCircuit
open QuantumAngleWorkspace QuantumAngleCircuit PaperNativeRead
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

variable {w n m r : ℕ} [NeZero w] {J : Type*}

def addrWire (h : n+1 ≤ m) (a : Fin n) : Fin m := ⟨a.val,by have := a.isLt; omega⟩

private theorem addr_ne_target (h : n+1 ≤ m) (a : Fin n) : addrWire h a ≠ target h := by
  intro he
  have hw := congrArg Fin.val he
  change a.val = n at hw
  omega

/-- The physically participating wires are one address and one destination.
Their former positions in the spectator are fixed padding, not extra copies. -/
def coords (h : n+1 ≤ m) (a : Fin n) (x : Frame w m r J) :
    (Fin 1 → BitVec w) × (Word w × Frame w m r J) :=
  (fun _ => x.1 (addrWire h a), (x.1 (target h)).toFin,
    (fun k => if k = addrWire h a ∨ k = target h then 0 else x.1 k), x.2)

omit [NeZero w] in
theorem coords_inj (h : n+1 ≤ m) (a : Fin n) : Function.Injective (coords (w:=w) (r:=r) (J:=J) h a) := by
  intro x y he
  have haddr := congrArg (fun z : (Fin 1 → BitVec w) × (Word w × Frame w m r J) => z.1 0) he
  have hdst := congrArg (fun z : (Fin 1 → BitVec w) × (Word w × Frame w m r J) => z.2.1) he
  have hleft := congrArg (fun z : (Fin 1 → BitVec w) × (Word w × Frame w m r J) => z.2.2.1) he
  have hrest := congrArg (fun z : (Fin 1 → BitVec w) × (Word w × Frame w m r J) => z.2.2.2) he
  change x.2 = y.2 at hrest
  apply Prod.ext ?_ hrest
  funext k
  by_cases ha : k = addrWire h a
  · subst k; exact haddr
  by_cases ht : k = target h
  · subst k; exact congrArg BitVec.ofFin hdst
  · simpa [coords,ha,ht] using congrFun hleft k

private theorem read_output (t : Table w) (a : BitVec w) :
    WordArithmeticQuantum.outputWord (compiledTable t).code (PaperNativeRead.outputs t)
      (fun _ : Fin 1 => a) = (t.read a).toFin := by
  unfold WordArithmeticQuantum.outputWord PaperNativeRead.outputs
  simp only [table_value t a]
  exact fromBits_word _

theorem read_coords (h : n+1 ≤ m) (a : Fin n) (t : Table w) (x : Frame w m r J) :
    WordArithmeticQuantum.basis (compiledTable t).code (PaperNativeRead.outputs t) (coords h a x) =
      coords h a (blockBasis ⟨n,h,.fixedRead t a⟩ x) := by
  let b : PlacedBlock w m := ⟨n,h,.fixedRead t a⟩
  have ha : updateRegs b x.1 (addrWire h a) = x.1 (addrWire h a) :=
    Function.update_of_ne (addr_ne_target h a) _ _
  have ht : updateRegs b x.1 (target h) = x.1 (target h) ^^^ t.read (x.1 (addrWire h a)) := by
    simpa only [b, Block.eval, read_into_zero,prefixRegs,addrWire] using update_target b x.1
  have hs : (fun k => if k = addrWire h a ∨ k = target h then 0 else x.1 k) =
      (fun k => if k = addrWire h a ∨ k = target h then 0 else updateRegs b x.1 k) := by
    funext k
    by_cases he : k = addrWire h a ∨ k = target h
    · simp [he]
    · have hnt : k ≠ target h := fun heq => he (.inr heq)
      simp only [he,ite_false]
      exact (Function.update_of_ne hnt _ _).symm
  apply Prod.ext
  · funext k; exact ha.symm
  · apply Prod.ext
    · change wordXor (x.1 (target h)).toFin
          (WordArithmeticQuantum.outputWord (compiledTable t).code (PaperNativeRead.outputs t)
            (fun _ => x.1 (addrWire h a))) = (updateRegs b x.1 (target h)).toFin
      rw [read_output,wordXor_toFin,ht]
    · exact Prod.ext hs rfl

def readEmbed (h : n+1 ≤ m) (a : Fin n) (t : Table w) (x : Frame w m r J) :=
  WordArithmeticQuantum.embed (compiledTable t).code (PaperNativeRead.outputs t) (coords h a x)

theorem readEmbed_inj (h : n+1 ≤ m) (a : Fin n) (t : Table w) :
    Function.Injective (readEmbed (r:=r) (J:=J) h a t) :=
  (WordArithmeticQuantum.embed_injective _ _).comp (coords_inj h a)

variable [Fintype J]

/-- This is the ordinary native gate list emitted for the captured table;
the matrix is tensored with identity on the other registers. -/
noncomputable def readAction (h : n+1 ≤ m) (a : Fin n) (t : Table w)
    (v : State (Frame w m r J)) : State (Frame w m r J) := fun x =>
  WordArithmeticQuantum.NativeMatrix.withSpectator
    (WordArithmeticQuantum.code (compiledTable t).code (PaperNativeRead.outputs t))
    (embedState (readEmbed h a t) v) (readEmbed h a t x)

/-- Full equality on the embedded clean subspace, including zero amplitudes
outside its image. Thus restriction in readAction discards no amplitude. -/
theorem read_executes (h : n+1 ≤ m) (a : Fin n) (t : Table w) (v : State (Frame w m r J)) :
    WordArithmeticQuantum.NativeMatrix.withSpectator
      (WordArithmeticQuantum.code (compiledTable t).code (PaperNativeRead.outputs t))
      (embedState (readEmbed h a t) v) =
        embedState (readEmbed h a t) (permutationState (blockEquiv ⟨n,h,.fixedRead t a⟩) v) := by
  rw [WordArithmeticQuantum.NativeMatrix.withSpectator_eq]
  apply refinement _ (blockEquiv ⟨n,h,.fixedRead t a⟩) (readEmbed h a t) _ v
  intro x
  have hb := WordArithmeticQuantum.basis_action (compiledTable t).code (PaperNativeRead.outputs t) (coords h a x)
  rw [read_coords h a t x] at hb
  exact hb

theorem readAction_eq (h : n+1 ≤ m) (a : Fin n) (t : Table w) (v : State (Frame w m r J)) :
    readAction h a t v = runBlock ⟨n,h,.fixedRead t a⟩ v := by
  funext x
  unfold readAction
  rw [read_executes]
  exact embedState_apply _ (readEmbed_inj h a t) _ x

noncomputable def run (op : Instruction w m r) (v : State (Frame w m r J)) : State (Frame w m r J) :=
  match op with
  | .block ⟨_,h,.native p⟩ => nativeAction h p v
  | .block ⟨_,h,.fixedRead t a⟩ => readAction h a t v
  | .copy out => copyAction out v

theorem run_eq (op : Instruction w m r) (v : State (Frame w m r J)) :
    run op v = runInstruction op v := by
  cases op with
  | copy _ => rfl
  | block b =>
    rcases b with ⟨_,h,b⟩
    cases b with
    | native => rfl
    | fixedRead t a => exact readAction_eq h a t v

noncomputable def execute : List (Instruction w m r) → State (Frame w m r J) → State (Frame w m r J)
  | [], v => v
  | op::rest, v => execute rest (run op v)

theorem execute_eq (ops : List (Instruction w m r)) (v : State (Frame w m r J)) :
    execute ops v = TableWordQuantum.execute ops v := by
  induction ops generalizing v with
  | nil => rfl
  | cons op rest ih => simp only [execute,TableWordQuantum.execute,ih,run_eq]

noncomputable def compute (p : Program w n m) (out : Fin r → Fin m × Fin w) (v : State (Frame w m r J)) :=
  execute (TableWordQuantum.code p out) v

theorem compute_eq (p : Program w n m) (out : Fin r → Fin m × Fin w) (v : State (Frame w m r J)) :
    compute p out v = TableWordQuantum.compute p out v := execute_eq _ _

noncomputable def phase (p : Program w n m) (sel : Fin m × Fin w) (v : State (Frame w m 1 J)) :=
  compute p (TableWordPhase.outputs sel) (TableWordPhase.flagRun (compute p (TableWordPhase.outputs sel) v))

theorem phase_eq (p : Program w n m) (sel : Fin m × Fin w) (v : State (Frame w m 1 J)) :
    phase p sel v = TableWordPhase.phase p sel v := by simp only [phase,compute_eq,TableWordPhase.phase]

noncomputable def taggedPhase (p : Program w n m) (sel : Fin m × Fin w)
    (v : State (Frame w m 1 (Fin 4 × J))) :=
  compute p (TableWordPhase.outputs sel) (TableWordPhase.taggedRun (compute p (TableWordPhase.outputs sel) v))

theorem taggedPhase_eq (p : Program w n m) (sel : Fin m × Fin w) (v : State (Frame w m 1 (Fin 4 × J))) :
    taggedPhase p sel v = TableWordPhase.taggedPhase p sel v := by
  simp only [taggedPhase,compute_eq,TableWordPhase.taggedPhase]

section Compact

open CarryCore CompactBoxSplit CompactWordPredicate SearchExecution
variable {s q : ℕ} [NeZero q] (d : Fin s → ℕ) (a : Fin s → ZMod q) (i : Fin s) (h : ℕ)
variable [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (tgt : ZMod q)

noncomputable def compactPhase (excluded : Option (Right d i h)) (v : State (SearchBasis (Right d i h))) :
    State (SearchBasis (Right d i h)) :=
  let p := (CompactWordPredicate.code d a i h table tgt (CompactWordSearch.excludedRanks d i h excluded)).code
  let sel := CompactHybridPhase.selected d a i h table tgt excluded
  let src := TableWordPhase.source p (CompactHybridPhase.frame (q:=q) d i h table)
  fun x => phase p sel (embedState src v) (src x)

omit [Nonempty (Right d i h)] in
theorem compact_eq (excluded : Option (Right d i h)) (v : State (SearchBasis (Right d i h))) :
    compactPhase d a i h table tgt excluded v = CompactHybridPhase.phase d a i h table tgt excluded v := by
  funext x
  unfold compactPhase CompactHybridPhase.phase TableWordPhase.logicalPhase
  rw [phase_eq]

theorem compact_search_run (hd : ∀ j, 1 ≤ d j) (hh : 0 < h) (excluded : Option (Right d i h)) (ticket : ℕ) :
    TableWordSearch.runWith (compactPhase d a i h table tgt excluded) ticket =
    QuantumAmplification.run uniformSource (SearchReindex.markWith (CompactRightRank.rank d i h)
      (CompactWordSearch.domainPredicate d a i h hh table tgt excluded)) ticket := by
  apply TableWordSearch.runWith_eq
  intro v
  rw [compact_eq,CompactHybridPhase.phase_correct d a i h table tgt hd hh excluded]

end Compact
end PESS.PaperMarkerRead

namespace PESS.PaperMarkerRead

open TableWordProgram TableWordQuantum QuantumAmplification QuantumCleanCircuit PaperNativeRead

variable {w n m r : ℕ} [NeZero w]

/-- Concrete extra native events contributed by read substitutions. -/
noncomputable def extra : Instruction w m r → ℕ
  | .block ⟨_,_,.fixedRead t _⟩ =>
    (WordArithmeticNative.native (compiledTable t).code (PaperNativeRead.outputs t)).eventCost.card
  | _ => 0

def baseCost (w : ℕ) := 12*(w+1+43*(w+1)^2)+2*w
def recordCost (w : ℕ) := 2064*(w+1)^2

theorem extra_le (op : Instruction w m r) :
    extra op ≤ baseCost w * op.tableReads + recordCost w * op.capturedRecords := by
  cases op with
  | copy out => simp [extra]
  | block b =>
    rcases b with ⟨n,h,b⟩
    cases b with
    | native p => simp [extra]
    | fixedRead t a =>
      change _ ≤ baseCost w * 1 + recordCost w * t.size
      apply (PaperNativeRead.gate_count t).trans
      unfold baseCost recordCost
      exact le_of_eq (by ring)

theorem extra_sum (ops : List (Instruction w m r)) :
    (ops.map extra).sum ≤ baseCost w*(ops.map Instruction.tableReads).sum +
      recordCost w*(ops.map Instruction.capturedRecords).sum := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    have hh := extra_le op
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

/-- Ordinary native events of both walks through the SSA instruction list and
the intervening Z. Arithmetic/copy and phase events use the archived counters. -/
noncomputable def phaseEvents (p : Program w n m) (sel : Fin m × Fin w) :=
  TableWordPhaseResources.nativeEvents p sel +
    2*((TableWordQuantum.code p (TableWordPhase.outputs sel)).map extra).sum

theorem phaseEvents_le (p : Program w n m) (sel : Fin m × Fin w) :
    phaseEvents p sel ≤ TableWordPhaseResources.nativeEvents p sel +
      baseCost w * TableWordPhaseResources.tableReads p sel +
      4*recordCost w*p.capturedRecords := by
  have h := extra_sum (TableWordQuantum.code p (TableWordPhase.outputs sel))
  change _ ≤ baseCost w * TableWordQuantum.tableReads p _ +
    recordCost w * TableWordQuantum.retainedRecords p _ at h
  rw [TableWordQuantum.retainedRecords_eq] at h
  unfold phaseEvents TableWordPhaseResources.tableReads
  rw [Nat.mul_add]
  nlinarith only [h]

section Law
open DenseBin DenseAlgorithmLaw HybridExecution CarryCore CompactBoxSplit
open CompactWordPredicate SearchExecution QuantumCompactSampler

variable {s q : ℕ} [NeZero q] (d : Fin s → ℕ) (a : Fin s → ZMod q) (i : Fin s) (h : ℕ)
variable [Nonempty (Right d i h)] (hd : ∀j,1 ≤ d j) (hh : 0<h)
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (tgt : ZMod q)

include hd in
theorem logicalMarker (excluded : Option (Right d i h)) (v : State (SearchBasis (Right d i h))) :
    compactPhase d a i h table tgt excluded v =
      phaseFlip (SearchReindex.markWith (CompactRightRank.rank d i h)
        (CompactWordSearch.domainPredicate d a i h hh table tgt excluded)) v := by
  rw [compact_eq, CompactHybridPhase.phase_correct d a i h table tgt hd hh excluded]

/-- The validation predicate is the archived classical post-measurement test. -/
noncomputable def lawAt (excluded : Option (Right d i h)) (j : ℕ) :
    Law (Option (Right d i h)) :=
  TableWordSearch.searchLaw (compactPhase d a i h table tgt excluded)
    (CompactRightRank.rank d i h) (CompactWordSearch.domainPredicate d a i h hh table tgt excluded)
    (logicalMarker d a i h hd hh table tgt excluded) j

theorem lawAt_eq (excluded : Option (Right d i h)) (j : ℕ) :
    lawAt d a i h hd hh table tgt excluded j =
      CompactSearchExecution.lawAt d a hd i h hh table tgt excluded j := by
  rw [lawAt, TableWordSearch.searchLaw_eq,CompactSearchExecution.lawAt_eq]

noncomputable def ticketSearch (excluded : Option (Right d i h)) : Law (Option (Right d i h)) :=
  bindLaw (CompactSearchExecution.ticketLaw (Right d i h)) (fun j =>
    lawAt d a i h hd hh table tgt excluded j.val)

theorem ticketSearch_eq (excluded : Option (Right d i h)) :
    ticketSearch d a i h hd hh table tgt excluded =
      (CompactSearchExecution.search d a hd i h hh table tgt excluded).output := by
  rw [ticketSearch,CompactSearchExecution.search,Execution.mixed_output]
  simp only [Execution.atom_output,lawAt_eq]

/-- A second measurement is made only after the first one succeeds, and
its marker excludes exactly the first measured witness. -/
noncomputable def pairLaw : Law (Option (Right d i h × Right d i h)) :=
  bindLaw (ticketSearch d a i h hd hh table tgt none) (fun o =>
    match o with
    | none => pureLaw none
    | some x => mapLaw (ticketSearch d a i h hd hh table tgt (some x)) (Option.map (fun y => (x,y))))

theorem pairLaw_eq : pairLaw d a i h hd hh table tgt =
    (CompactSearchExecution.pair d a hd i h hh table tgt).output := by
  rw [pairLaw,CompactSearchExecution.pair,Execution.bind_output,ticketSearch_eq]
  congr 1
  funext o
  cases o <;> simp only [CompactSearchExecution.afterFirst,Execution.atom_output,Execution.mapped_output,ticketSearch_eq]

/-- Entire law after both native-marker searches and the captured table's
classical readback and witness validation. -/
noncomputable def targetLaw : Law (Option (DigitBox d × DigitBox d)) :=
  mapLaw (pairLaw d a i h hd hh table tgt) (fun o =>
    o.bind (fun xy => capturedRecoverPair (split d a i h hh) ModularBoxSchedule.code table tgt xy.1 xy.2))

theorem targetLaw_eq : targetLaw d a i h hd hh table tgt =
    capturedTargetLaw (split d a i h hh) ModularBoxSchedule.code table tgt := by
  rw [targetLaw,pairLaw_eq,CompactSearchExecution.pair_output]
  rfl

end Law
end PESS.PaperMarkerRead

namespace PESS.PaperMarkerRead

open TableWordProgram TableWordQuantum PaperNativeRead
open CarryCore CompactBoxSplit CompactWordPredicateResources

/-- Exact physical width of the local matrix used in readAction, bounded
by the same polynomial envelope as its native-event charge. -/
theorem readBits_bound {w : ℕ} [NeZero w] (t : Table w) :
    WordArithmeticQuantum.physicalBits (compiledTable t).code w ≤
      baseCost w + recordCost w*t.size := by
  have hl := steps_bound (t.entries.toList.take (2^w)) 0
  have ht : (t.entries.toList.take (2^w)).length ≤ t.size := by simp
  have hs : (compiledTable t).code.steps ≤ 1+4*t.size :=
    hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ht) 1)
  have ha := WordArithmeticProgram.compiled_size (compiledTable t).code
  have hc := (compiledTable t).code.cost_bound
  have hm := Nat.mul_le_mul_left (43*(w+1)^2) hs
  unfold WordArithmeticQuantum.physicalBits baseCost recordCost
  simp only [one_mul] at *
  nlinarith only [ha,hc,hm]

private theorem small_records {s q : ℕ} [NeZero q] (d : Fin s → ℕ)
    (a : Fin s → ZMod q) (i : Fin s) (h : ℕ) [Nonempty (Right d i h)]
    (tab : SortedDictionary.Prepared (LowDigits d i h)) (tgt : ZMod q)
    (excluded : Option (Right d i h)) (ht : tab.data.size ≤ 1) :
    (CompactWordPredicate.code d a i h tab tgt (CompactWordSearch.excludedRanks d i h excluded)).code.capturedRecords ≤ 3 := by
  rw [CompactWordPredicateResources.code_records]
  have he := CoreResourceExecution.log2_le_of_le_power tab.data.size 0 (by simpa using ht)
  rw [show tab.data.size.log2 = 0 by omega]
  omega

/-- For the budget-one table each compact marker has only polynomial native
gate cost after replacement. Query size and width are the actual source
parameters, and the bound includes every read in both compute sequences. -/
theorem small_marker_events {s q : ℕ} [NeZero q] (d : Fin s → ℕ)
    (a : Fin s → ZMod q) (i : Fin s) (h : ℕ) [Nonempty (Right d i h)]
    (tab : SortedDictionary.Prepared (LowDigits d i h)) (tgt : ZMod q)
    (excluded : Option (Right d i h)) (ht : tab.data.size ≤ 1) :
    let p := (CompactWordPredicate.code d a i h tab tgt (CompactWordSearch.excludedRanks d i h excluded)).code
    let sel := CompactHybridPhase.selected d a i h tab tgt excluded
    let B := querySize (q:=q) d i h tab
    let w := CompactWordWidth.width (q:=q) d i h tab.data.size
    phaseEvents p sel ≤ 524288*B^3 + baseCost w*(104*B) + 12*recordCost w := by
  dsimp only
  let p := (CompactWordPredicate.code d a i h tab tgt (CompactWordSearch.excludedRanks d i h excluded)).code
  let sel := CompactHybridPhase.selected d a i h tab tgt excluded
  let w := CompactWordWidth.width (q:=q) d i h tab.data.size
  have hcost := phaseEvents_le p sel
  have hN := CompactHybridResources.nativeEvents_bound d a i h tab tgt excluded
  have hR := CompactHybridResources.tableReads_bound d a i h tab tgt excluded
  change TableWordPhaseResources.nativeEvents p sel ≤ _ at hN
  change TableWordPhaseResources.tableReads p sel ≤ _ at hR
  have hRec := small_records d a i h tab tgt excluded ht
  change p.capturedRecords ≤ 3 at hRec
  have hMul := Nat.mul_le_mul_left (baseCost w) hR
  have hMul' := Nat.mul_le_mul_left (4*recordCost w) hRec
  exact hcost.trans (by nlinarith only [hN,hMul,hMul'])

end PESS.PaperMarkerRead
