import Historical.IntegerMeasuredFairJoint
import Historical.IntegerFairExecutor
import Historical.IntegerMeasuredFairTickets
import Historical.IntegerShortWork
import Historical.IntegerQuantumRun

/-! One joint native/ordinary execution of the low branch. Capped rank tapes
are charged even on timeout. The actual native sampler supplies the residue,
and ordinary recovery is reached on a successful fair-label result. -/
namespace PESS.IntegerMeasuredFairExecution
open HybridExecution IntegerFairExecutor IntegerFairProgram IntegerMeasuredFairJoint
open IntegerMeasuredFair IntegerMeasuredJoint IntegerMeasuredSchedule IntegerHeadlineBudget
open IntegerHeadlineThreshold IntegerRunResources DenseBin DenseAlgorithmLaw QuantumUniformSolver
open DenseAlgorithmTape ProbabilisticControl PaperSimpleSampler PivotAccess ModularBranchLaw
open PESSProof.Historical.ModularCost
open Polynomial PaperNoReadSchedule DenseAlgorithmRejection
open scoped BigOperators
set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000
set_option maxRecDepth 4500

noncomputable section
open Classical
variable (ws os : List ℕ) (q : ℕ) [NeZero q]
abbrev F := Witness (ws++os)
abbrev a := residueWeights (q:=q) (ws++os)
def recoveryCap (n : ℕ) := (2*factor n+24*(n+1)+16)*2^budgetBits n

def sieveFactor {R : Type*} [CommSemiring R] (n : R) :=
  (40*(n+1)+10)*((2^810:ℕ):R)*(n+1)^2+5

def depthFactor {R : Type*} [CommSemiring R] (n : R) :=
  1+4000*(1000*(1+3*((2*n+3)+1)*(2*n+3)))

def fixedFactor {R : Type*} [CommSemiring R] (n : R) :=
  2*factor n+24*(n+1)+16+2*sieveFactor n+4*(depthFactor n+1)^2

/-- A closed ticket budget. Computing this number needs only the input
length, trial depth and rejection deadline. -/
def bitsPer := depth ws (d ws)*(rejectionCap (calls ws (d ws))*(ws.length+3))

private theorem label_bits (hd : d ws≤ws.length) (o : Option (ZMod q)) :
    bitCap (calls ws (d ws)) (labelProgram ws q (d ws) hd o)≤bitsPer ws :=
  bit_bound _ _ _ (label_fits ws q (d ws) hd o)

/-- The measured validation and witness recovery receive the actual ticket.
The ordinary cost counts work in that interpretation. -/
abbrev Interpret := H ws q → Option (F ws os) × ℕ

def post (o : Option (H ws q)) (interpret : Interpret ws os q := candidate ws os q) :
    Execution (Option (F ws os)) :=
  let out := match o with
    | none => (none,0)
    | some h => interpret h
  ordinary (pureLaw out.1) out.2

theorem post_output (o : Option (H ws q)) :
    (post ws os q o).output =
      pureLaw (ModularBranchLaw.check (ws++os) q (o.bind (project ws os q (d ws)))) := by
  cases o with
  | none => exact ordinary_output ..
  | some h => simp only [post,ordinary_output,Option.bind_some,candidate_value]

/-- Prepare the prime array and reserve ordinary address, comparison, and
label-vector operations before every capped draw, including a timeout. -/
def ticketExec (hd : d ws≤ws.length) (o : Option (ZMod q)) :=
  let calls := calls ws (d ws)
  let ops := 2*(PrimeHashCost.sieveWithCost (ws.length.choose (d ws)).size).2+
      12*bitsPer ws+4*(depth ws (d ws)+1)^2
  (execute calls (IntegerMeasuredFairTickets.indexed ws q (d ws) hd o)).prepend [] {classicalOps := ops}

private theorem ticket_spec (hd : d ws≤ws.length) (o : Option (ZMod q)) :
    ticketExec ws q hd o =
      (execute (calls ws (d ws)) (labelProgram ws q (d ws) hd o)).prepend []
        {classicalOps := 2*(PrimeHashCost.sieveWithCost (ws.length.choose (d ws)).size).2+
          12*bitsPer ws+4*(depth ws (d ws)+1)^2} := by
  simp only [ticketExec,IntegerMeasuredFairTickets.indexed_eq]

/-- The setup is available before a ticket result, even when the ticket
times out. Array indexing of a successful rank is justified by
`IntegerPrimeRanks.read`. -/
theorem ticket_setup (hd : d ws≤ws.length) (o : Option (ZMod q))
    (h : (ticketExec ws q hd o).History) :
    (IntegerPrimeRanks.prepare (ws.length.choose (d ws))).2 ≤
      ((ticketExec ws q hd o).usage h).classicalOps := by
  apply (IntegerPrimeRanks.within_sieve _).trans
  change 2*_≤(2*_+_+_)+_
  omega

theorem ticket_controls (hd : d ws≤ws.length) (o : Option (ZMod q))
    (h : (ticketExec ws q hd o).History) :
    (IntegerPrimeRanks.prepare (ws.length.choose (d ws))).2+
      IntegerMeasuredFairTickets.controlCap (calls ws (d ws)) (IntegerMeasuredFairTickets.indexed ws q (d ws) hd o)+
      IntegerTicketArray.fields (labels ws (d ws)) ≤ ((ticketExec ws q hd o).usage h).classicalOps := by
  have setup := IntegerPrimeRanks.within_sieve (ws.length.choose (d ws))
  have c := IntegerMeasuredFairTickets.control_bound (calls ws (d ws)) (labelProgram ws q (d ws) hd o)
  rw [IntegerMeasuredFairTickets.indexed_eq,IntegerTicketArray.build_work]
  change _≤(2*_+12*_+4*(depth ws (d ws)+1)^2)+_
  have dd : labels ws (d ws)≤depth ws (d ws) := by simp [depth]
  have b := label_bits ws q hd o
  nlinarith only [c,setup,b,dd,sq_nonneg (depth ws (d ws))]

def attemptExec (hd : d ws≤ws.length) (B : ℕ) (hb : 0<B)
    (interpret : Interpret ws os q := candidate ws os q) : Execution (Option (F ws os)) :=
  let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2) (a ws os q) B hb
  E.bind fun o => (ticketExec ws q hd o).bind (fun z => post ws os q z interpret)

theorem attempt_output (hd : d ws≤ws.length) (B : ℕ) (hb : 0<B) :
    (attemptExec ws os q hd B hb).output = attempt ws os q (d ws) B hd hb := by
  simp only [attemptExec,Execution.bind_output,ticket_spec,Execution.prepend_output,IntegerFairExecutor.output,post_output,
    IntegerMeasuredFair.attempt,ModularBranchLaw.push,mapLaw,native,a]

def nativeCap (B : ℕ) :=
  NativeSamplerCost.attemptCap (fun _ : Fin (ws++os).length => 2) (a ws os q) B

def armExec (hd : d ws≤ws.length) (B : ℕ) (interpret : Interpret ws os q := candidate ws os q) :
    Execution (Option (F ws os)) :=
  if hb : 0<B then (attemptExec ws os q hd B hb interpret).repeated 64 else ordinary failLaw 0

theorem arm_output (hd : d ws≤ws.length) (B : ℕ) :
    (armExec ws os q hd B).output = IntegerMeasuredFair.arm ws os q (d ws) hd B := by
  unfold armExec IntegerMeasuredFair.arm
  split
  · rw [Execution.repeated_output,attempt_output]
  · exact ordinary_output ..

def schedule (hd : d ws≤ws.length) :
    List ℕ → (interpret : Interpret ws os q := candidate ws os q) → Execution (Option (F ws os))
  | [], _ => ordinary failLaw 0
  | b::bs, interpret => (armExec ws os q hd b interpret).followed (schedule hd bs interpret)

theorem schedule_output (hd : d ws≤ws.length) (bs : List ℕ) :
    (schedule ws os q hd bs).output =
      AlgorithmComposition.schedule (bs.map (IntegerMeasuredFair.arm ws os q (d ws) hd)) := by
  induction bs with
  | nil => exact ordinary_output ..
  | cons b bs ih => simp [schedule,AlgorithmComposition.schedule,Execution.followed_output,arm_output,ih]

private def shortAnswer (z : List PESSProof.Dictionary.Sign) :=
  (finish ws os q (liftEarly os (PESSProof.Dictionary.pos z,PESSProof.Dictionary.neg z))).1

private theorem short_pure (hd : d ws≤ws.length) (bound : ℕ) (z : List PESSProof.Dictionary.Sign)
    (hit : PESSProof.Dictionary.balancedTest ws (d ws)=some z) :
    pureLaw (shortAnswer ws os q z)=ModularBranchLaw.low ws os q (d ws) hd bound := by
  apply law_eq_of_expect
  intro f
  simp only [shortAnswer,finish,pairCheck_value,ModularBranchLaw.low,ModularBranchLaw.push,
    SmallOriginal.run,hit,DenseAlgorithmLaw.map_expect,pure_expect,SmallOriginal.result,
    Option.bind_some,Option.map_some]

/-- Search once using the bounded trie joins. A hit is decoded from this
cached sign vector. The original-input wrapper pays for search and decoding. -/
def lowExec (hd : d ws≤ws.length) (bound : ℕ) (interpret : Interpret ws os q := candidate ws os q) :
    Execution (Option (F ws os)) :=
  match (IntegerShortWork.test ws (d ws)).1 with
  | none => schedule ws os q hd (guessSchedule bound) interpret
  | some z => ordinary (pureLaw (shortAnswer ws os q z)) 0

theorem low_output (hd : d ws≤ws.length) (bound : ℕ) :
    (lowExec ws os q hd bound).output = IntegerMeasuredFair.low ws os q (d ws) hd bound := by
  cases e : PESSProof.Dictionary.balancedTest ws (d ws) with
  | none => simp only [lowExec,IntegerShortWork.test_value,e,IntegerMeasuredFair.low,
      ite_true,schedule_output]
  | some z =>
    simp only [lowExec,IntegerShortWork.test_value,e,IntegerMeasuredFair.low,reduceCtorEq,ite_false,
      ordinary_output]
    exact short_pure ws os q hd bound z e

variable (n : ℕ) (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length=min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀x∈ws++os,x<q)

private theorem sieve_le {n : ℕ} (split : ws.length=min (ws.length+os.length) (2*budgetBits n))
    (len : (ws++os).length≤n) :
    (PrimeHashCost.sieveWithCost (ws.length.choose (d ws)).size).2≤sieveFactor n*2^budgetBits n := by
  have within := split.trans_le (min_le_right ..)
  have sv := ((IntegerHeadline.prime_setup n ws.length 1 within).2 _ (Or.inl rfl)).2
  have hn : ws.length≤n := by simp only [List.length_append] at len; omega
  have S := Nat.one_le_pow (budgetBits n) 2 (by decide)
  change _ ≤ (40*(ws.length+1)+10)*(2^810*(ws.length+1)^2*2^budgetBits n)+5 at sv
  apply sv.trans
  change _ ≤ ((40*(n+1)+10)*((2^810:ℕ):ℕ)*(n+1)^2+5)*2^budgetBits n
  conv_rhs => rw [Nat.add_mul]
  apply Nat.add_le_add
  · calc _ ≤ (40*(n+1)+10)*(2^810*(n+1)^2*2^budgetBits n) := by gcongr
         _ = _ := by ring
  · simpa using Nat.mul_le_mul_left 5 S

omit [NeZero q] in
private theorem depth_le (n : ℕ) (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (red : ∀x∈ws++os,x<q) : depth ws (d ws)≤depthFactor n := by
  have bw := (IntegerSmallResources.padded_dimensions n q (ws++os) len fits red).2
  have wsle : ws.sum ≤ (PaddedDense.padded (ws++os) q).sum := by simp [PaddedDense.padded]
  have b := (Nat.size_le_size wsle).trans bw
  have w := ConcretePrimes.cap_in_input_bits (h:=ws.length) (d:=d ws) ws.sum.size
  have wl : ws.length≤2*n+3 := by rw [List.length_append] at len; omega
  simp only [depth,labels,depthFactor,Nat.zero_add]
  change 4000*_+1≤1+4000*_
  rw [Nat.add_comm]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply w.trans
  gcongr

include fits len split small red in
theorem attempt_work (hd : d ws≤ws.length) (B : ℕ) (hb : 0<B) :
    (attemptExec ws os q hd B hb).WorkBound
      ((nativeCap ws os q B + (13*bitsPer ws+fixedFactor n*2^budgetBits n):ℕ):ℝ) := by
  let k := budgetBits n
  let s := 2^k
  have one : 1≤s := Nat.one_le_pow _ _ (by decide)
  let primeOps := (PrimeHashCost.sieveWithCost (ws.length.choose (d ws)).size).2
  let D := depth ws (d ws)
  have sv : primeOps≤sieveFactor n*s := sieve_le ws os split len
  have dl : D≤depthFactor n := depth_le ws os q n fits len red
  let ticket := 2*primeOps + 13*bitsPer ws + 4*(D+1)^2
  have tw (o : Option (ZMod q)) : (ticketExec ws q hd o).WorkBound (ticket:ℝ) := by
    rw [ticket_spec]
    intro t
    let p := labelProgram ws q (d ws) hd o
    let c := bitCap (calls ws (d ws)) p
    have bc : c≤bitsPer ws := label_bits ws q hd o
    have cw : ((execute (calls ws (d ws)) p).usage t).work ≤ c := by
      exact_mod_cast IntegerFairExecutor.work (calls ws (d ws)) p t
    change ((({classicalOps:=2*primeOps+12*bitsPer ws+4*(D+1)^2}:Usage).thenUse _).work:ℝ) ≤ _
    rw [Usage.work_thenUse]
    have nat : ({classicalOps:=2*primeOps+12*bitsPer ws+4*(D+1)^2}:Usage).work +
        ((execute (calls ws (d ws)) p).usage t).work ≤ ticket := by
      simp only [Usage.work,Nat.add_zero] at cw ⊢
      dsimp only [ticket]
      omega
    exact Nat.cast_le.mpr nat
  have pw (o : Option (H ws q)) : (post ws os q o).WorkBound (recoveryCap n:ℝ) := by
    cases o with
    | none => intro _; apply Nat.cast_le.mpr; exact Nat.zero_le _
    | some h => intro _; exact_mod_cast candidate_work n ws os q fits len split small red h
  have ab := Execution.bind_workBound _ _ (nativeCap ws os q B:ℝ) ((ticket:ℝ)+recoveryCap n)
    (NativeSmallExecution.sample_workBound (fun _ : Fin (ws++os).length => 2) (a ws os q) B hb)
    (fun o => Execution.bind_workBound _ _ _ _ (tw o) pw)
  intro t
  apply (ab t).trans
  push_cast
  have dc := Nat.pow_le_pow_left (Nat.add_le_add_right dl 1) 2
  have prod := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 4 dc)
  have Dp : 4*(D+1)^2≤4*(depthFactor n+1)^2*s := by
    apply le_trans _ prod
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*(D+1)^2) one
  have upper : ticket+recoveryCap n≤13*bitsPer ws+fixedFactor n*s := by
    dsimp only [ticket,fixedFactor,recoveryCap]
    change _+_*s≤_
    nlinarith only [sv,Dp]
  apply add_le_add le_rfl
  exact_mod_cast upper

include fits len split small red in
theorem arm_work (hd : d ws≤ws.length) (B : ℕ) :
    (armExec ws os q hd B).WorkBound ((64*(nativeCap ws os q B+(13*bitsPer ws+fixedFactor n*2^budgetBits n)):ℕ):ℝ) := by
  unfold armExec
  split
  next h =>
    rw [Nat.cast_mul]
    exact Execution.repeated_workBound _ 64 _ (by positivity) (attempt_work ws os q n fits len split small red hd B h)
  next => intro _; apply Nat.cast_le.mpr; exact Nat.zero_le _

include fits len split small red in
theorem schedule_work (hd : d ws≤ws.length) (bs : List ℕ) :
    (schedule ws os q hd bs).WorkBound (((bs.map fun b => 64*nativeCap ws os q b).sum+
      bs.length*64*(13*bitsPer ws+fixedFactor n*2^budgetBits n):ℕ):ℝ) := by
  induction bs with
  | nil => intro _; change ((0:ℕ):ℝ)≤((0+0*64*_:ℕ):ℝ); simp
  | cons b bs ih =>
    have ab := arm_work ws os q n fits len split small red hd b
    have both := Execution.followed_workBound _ _ _ _ (by positivity) ab ih
    intro t
    apply (both t).trans_eq
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring

def workPolynomial : ℕ[X] :=
  IntegerQuantumRun.gatePolynomial+13*coinPolynomial+(X+2)*64*fixedFactor X

private theorem work_eval (n : ℕ) : workPolynomial.eval n = IntegerQuantumRun.gatePolynomial.eval n+
    13*coinPolynomial.eval n+(n+2)*64*fixedFactor n := by
  simp only [workPolynomial,fixedFactor,depthFactor,sieveFactor,IntegerMeasuredSchedule.factor,eval_add,eval_mul,
    eval_X,eval_pow,eval_ofNat,eval_natCast,eval_one,Nat.cast_id]

include fits len split small red in
theorem low_work (hd : d ws≤ws.length) :
    (lowExec ws os q hd (2^block n (ws++os).length)).WorkBound
      ((workPolynomial.eval n * 2^budgetBits n:ℕ):ℝ) := by
  let k := budgetBits n
  let S := 2^k
  let B := 2^block n (ws++os).length
  let bs := guessSchedule B
  have one : 1≤S := Nat.one_le_pow _ _ (by decide)
  simp only [lowExec,IntegerShortWork.test_value]
  split
  next ok =>
    have work := schedule_work ws os q n fits len split small red hd bs
    have N := (IntegerSmallResources.quantum_caps (a ws os q) len fits).1
    have bound : (IntegerHeadlineSampler.samplerCap (a ws os q) B:ℝ) ≤ (IntegerQuantumRun.time n:ℝ) := by
      simpa only [IntegerQuantumRun.time,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using N
    have ng : IntegerQuantumRun.time n ≤ IntegerQuantumRun.gatePolynomial.eval n*S := by
      have hn : k≤n := by unfold k budgetBits; omega
      simp only [IntegerQuantumRun.gatePolynomial,eval_mul,eval_add,eval_pow,eval_X,eval_ofNat,eval_one]
      unfold IntegerQuantumRun.time NativeSamplerCost.inputPolynomial inputScale
      calc _ = (2*k+2)*16384*(10^24*12^15*(8*(n+1)+30)^15)*S := by dsimp only [k,S]; ring
           _ ≤ _ := by gcongr
    have nq : (bs.map fun b => 64*nativeCap ws os q b).sum ≤ IntegerQuantumRun.gatePolynomial.eval n*S :=
      (show IntegerHeadlineSampler.samplerCap (a ws os q) B≤IntegerQuantumRun.time n by exact_mod_cast bound).trans ng
    have lenB : bs.length≤n+2 := by
      simp only [bs,B,guessSchedule,List.length_map,List.length_range,Nat.log2_two_pow,block]
      omega
    let L := 2*n+3
    let D := depthFactor n
    have dep : depth ws (d ws)≤D := depth_le ws os q n fits len red
    have cap : rejectionCap (calls ws (d ws)) ≤ 4*(16*D+6) := by
      have hh : (calls ws (d ws)+1).size ≤ calls ws (d ws)+1 := Nat.size_le.mpr Nat.lt_two_pow_self
      dsimp only [calls,rejectionCap] at *
      omega
    have wlen : ws.length≤L := by simp only [List.length_append] at len; dsimp only [L]; omega
    have nr : bs.length≤L+2 := by dsimp only [L]; omega
    have coins : bs.length*64*bitsPer ws≤coinPolynomial.eval n := by
      have eval : coinPolynomial.eval n=(L+2)*64*(D*(4*(16*D+6)*(L+3))) := by
        let k : ℕ[X] := 2*X+3
        let v : ℕ[X] := depthFactor X
        change ((k+2)*64*(v*(4*(16*v+6)*(k+3)))).eval n = _
        simp [L,D,k,v,depthFactor]
      rw [eval]
      dsimp only [bitsPer]
      gcongr
    have nc := Nat.mul_le_mul_right (fixedFactor n*S) (Nat.mul_le_mul_right 64 lenB)
    have cc : bs.length*64*bitsPer ws≤coinPolynomial.eval n*S :=
      coins.trans (by simpa using Nat.mul_le_mul_left (coinPolynomial.eval n) one)
    intro t
    apply (work t).trans
    exact_mod_cast (show _≤workPolynomial.eval n*S by
      rw [work_eval]
      change (bs.map fun b => 64*nativeCap ws os q b).sum+
        bs.length*64*(13*bitsPer ws+fixedFactor n*S)≤_
      nlinarith only [cc,nq,nc])
  next => intro _; apply Nat.cast_le.mpr; exact Nat.zero_le _

private def Profile {A : Type} (e : Execution A) (bits : ℕ) :=
  (∀h,(e.usage h).activeBits≤bits) ∧ Zero e

private theorem profile_ordinary {A : Type} [Fintype A] (p : Law A) (c bits : ℕ) :
    Profile (ordinary p c) bits := ⟨fun _ => Nat.zero_le _,fun _ => rfl⟩

private theorem profile_bind {A B : Type} [Fintype A] (e : Execution A) (f : A → Execution B)
    {bits : ℕ} (src : Profile e bits) (post : ∀v,Profile (f v) bits) : Profile (e.bind f) bits :=
  ⟨fun h => max_le (src.1 h.1) ((post _).1 h.2),zero_bind _ _ src.2 (fun v => (post v).2)⟩

private theorem profile_repeat {A : Type} (e : Execution (Option A)) (r bits : ℕ)
    (source : Profile e bits) : Profile (e.repeated r) bits := by
  refine ⟨?_,zero_repeat _ source.2 _⟩
  intro h
  change (Execution.retryUsage e h).activeBits≤bits
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨first,rest⟩ := h
    rw [Execution.retryUsage]
    change max _ (match e.flow.result first with | some _ => Usage.empty | none => Execution.retryUsage e rest).activeBits ≤ bits
    apply max_le (source.1 first)
    cases e.flow.result first with
    | some _ => exact Nat.zero_le _
    | none => exact ih rest

private theorem profile_follow {A : Type} (e f : Execution (Option A)) (bits : ℕ)
    (a : Profile e bits) (b : Profile f bits) : Profile (e.followed f) bits := by
  refine ⟨?_,zero_follow _ _ a.2 b.2⟩
  intro h
  apply max_le (a.1 h.1)
  change (match e.flow.result h.1 with | some _ => Usage.empty | none => f.usage h.2).activeBits≤bits
  cases e.flow.result h.1 with
  | some _ => exact Nat.zero_le _
  | none => exact b.1 h.2

private theorem profile_prepend {A : Type} (e : Execution A) (ops bits : ℕ)
    (he : Profile e bits) : Profile (e.prepend [] {classicalOps:=ops}) bits :=
  ⟨fun h => max_le (Nat.zero_le _) (he.1 h),zero_prepend _ _ _ he.2 rfl⟩

private theorem profile_ticket (hd : d ws≤ws.length) (o : Option (ZMod q)) (bits : ℕ) :
    Profile (ticketExec ws q hd o) bits := by
  rw [ticket_spec]
  apply profile_prepend
  let p := labelProgram ws q (d ws) hd o
  have only := IntegerFairExecutor.only (calls ws (d ws)) p
  exact ⟨fun h => (only h).2.1.trans_le (Nat.zero_le _),fun h => (only h).2.2⟩

private theorem profile_post (result : Option (H ws q)) (bits : ℕ) :
    Profile (post ws os q result) bits := profile_ordinary _ _ _

private theorem schedule_profile (hd : d ws≤ws.length) (bs : List ℕ) (bits : ℕ)
    (each : ∀ b∈bs,∀ pos : 0<b,
      Profile (NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2) (a ws os q) b pos) bits) :
    Profile (schedule ws os q hd bs) bits := by
  induction bs with
  | nil => exact profile_ordinary _ _ _
  | cons b bs ih =>
    apply profile_follow
    · unfold armExec
      split
      next pos =>
        apply profile_repeat
        apply profile_bind _ _ (each b (List.mem_cons_self ..) pos)
        intro o
        apply profile_bind
        · exact profile_ticket ws q hd o bits
        · exact fun result => profile_post ws os q result bits
      next => exact profile_ordinary _ _ _
    · exact ih (fun v hv => each v (List.mem_cons_of_mem _ hv))

private theorem low_profile (n : ℕ) (hd : d ws≤ws.length)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n) :
    Profile (lowExec ws os q hd (2^block n (ws++os).length)) (NativeSamplerSpace.inputPolynomial (inputScale n)) := by
  unfold lowExec
  split
  next =>
    apply schedule_profile
    intro b hb pos
    have z := (IntegerSmallResources.quantum_caps (a ws os q) len fits).2 b hb pos
    exact ⟨fun h => (z.2.1 h).1,z.2.2⟩
  next => exact profile_ordinary _ _ _

theorem low_qubits (n : ℕ) (hd : d ws≤ws.length)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n) (t) :
    ((lowExec ws os q hd (2^block n (ws++os).length)).usage t).activeBits≤
      NativeSamplerSpace.inputPolynomial (inputScale n) := (low_profile ws os q n hd fits len).1 t

theorem low_no_reads (n : ℕ) (hd : d ws≤ws.length)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n) (t) :
    ((lowExec ws os q hd (2^block n (ws++os).length)).usage t).tableReads=0 :=
  (low_profile ws os q n hd fits len).2 t

end
end PESS.IntegerMeasuredFairExecution
