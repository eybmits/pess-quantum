import Historical.IntegerFairBits
import Historical.IntegerSmallResources
import Historical.IntegerRunResourcesOriginal

/-! Fair-bit sampling of the prime and every ordinary label on the low
modular branch. The classical program runs conditional on the measured
residue of the existing native sampler. Its timeout produces failure. -/
namespace PESS.IntegerMeasuredFair
open DenseBin DenseAlgorithmLaw DenseAlgorithmRejection ProbabilisticControl QuantumUniformSolver
open PaperBirthday PaperSimpleSampler PivotAccess PESSProof.Dictionary PrimeHash ModularBranchLaw
open IntegerFairProgram IntegerHeadlineBudget
open scoped BigOperators

noncomputable section
open Classical

abbrev labels (ws : List ℕ) (d : ℕ) := 4000*SmallSchedule.w ws d
abbrev depth (ws : List ℕ) (d : ℕ) := (0+labels ws d)+1
def calls (ws : List ℕ) (d : ℕ) := 16*depth ws d

def project (ws os : List ℕ) (q d : ℕ) [NeZero q] (h : SmallSchedule.History ws q d) :=
  (afterSample ws os d (SmallSchedule.w ws d) (SmallSchedule.P ws d)
    (SmallSchedule.pr ws d) h.2 h.1).map mergePair

def labelProgram (ws : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (o : Option (ZMod q)) :
    Program (SmallSchedule.History ws q d) (depth ws d) :=
  prime (SmallSchedule.P ws d) (Finset.nonempty_coe_sort.mp (ConcretePrimes.nonempty (Nat.choose_pos hd)))
    (fun p => vector p.val (SmallSchedule.pr ws d p.val p.property).pos (labels ws d)
      (fun v => .ret ⟨o,⟨p,v⟩⟩))

private theorem mixed_mean {X : Type} [Fintype X] (Y : X → Type) [∀ x,Fintype (Y x)]
    (p : Law X) (m : (x:X)→Law (Y x)) (f : (Σ x,Y x) → ℝ) :
    (mixedTrial Y p m).expect f = p.expect fun x => (m x).expect fun y => f ⟨x,y⟩ := by
  simp only [Law.expect,mixedTrial,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

theorem prime_labels_mean (ws : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length)
    (o : Option (ZMod q)) (f : SmallSchedule.History ws q d → ℝ) :
    let _ := ConcretePrimes.nonempty (Nat.choose_pos hd)
    (idealLaw (labelProgram ws q d hd o)).expect f =
      (firstPrimeLaw (SmallSchedule.P ws d) (SmallSchedule.pr ws d) (labels ws d)).expect
        (fun y => f ⟨o,y⟩) := by
  let _ := ConcretePrimes.nonempty (Nat.choose_pos hd)
  dsimp only
  simp only [labelProgram,prime_expect,firstPrimeLaw,mixed_mean]
  congr 1
  funext p
  let _ : NeZero p.val := ⟨(SmallSchedule.pr ws d p.val p.property).ne_zero⟩
  rw [vector_expect]
  simp only [idealLaw,pure_expect]

def native (ws os : List ℕ) (q B : ℕ) [NeZero q] (pos : 0<B) : Law (Option (ZMod q)) :=
  (NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
    (residueWeights (q:=q) (ws++os)) B pos).output

/-- The native measurement precedes the classical fair-bit table choices. -/
def attempt (ws os : List ℕ) (q d B : ℕ) [NeZero q] (hd : d≤ws.length) (pos : 0<B) :
    Law (Option (Witness (ws++os))) :=
  bindLaw (native ws os q B pos) fun o =>
    ModularBranchLaw.push (ws++os) q (fairLaw (calls ws d) (labelProgram ws q d hd o))
      (fun result => result.bind (project ws os q d))

private def worth (ws os : List ℕ) (q d : ℕ) [NeZero q] (h : SmallSchedule.History ws q d) :
    Set.Icc (0:ℝ) 1 :=
  ⟨if (ModularBranchLaw.check (ws++os) q (project ws os q d h)).isSome then 1 else 0,
    by split <;> norm_num⟩

theorem attempt_loss (ws os : List ℕ) (q d B : ℕ) [NeZero q] (hd : d≤ws.length) (pos : 0<B) :
    let _ := ConcretePrimes.nonempty (Nat.choose_pos hd)
    let p := mixedTrial (fun _ : Option (ZMod q) => FirstDraw (SmallSchedule.P ws d) (labels ws d))
      (native ws os q B pos) (fun _ => firstPrimeLaw (SmallSchedule.P ws d) (SmallSchedule.pr ws d) _)
    p.mass (SmallSchedule.valid ws os q d) ≤ success (attempt ws os q d B hd pos)+1/512 := by
  let _ := ConcretePrimes.nonempty (Nat.choose_pos hd)
  let P := SmallSchedule.P ws d
  let table := firstPrimeLaw P (SmallSchedule.pr ws d) (labels ws d)
  let n := native ws os q B pos
  let dec := project ws os q d
  let f := worth ws os q d
  let coin o := fairLaw (calls ws d) (labelProgram ws q d hd o)
  have good (h : SmallSchedule.History ws q d) (v : SmallSchedule.valid ws os q d h) :
      (ModularBranchLaw.check (ws++os) q (dec h)).isSome := by
    obtain ⟨xy,hxy,hv⟩ := v
    exact (check_isSome ..).2 ⟨_,by simp [dec,project,hxy],mergePair_valid hv⟩
  have bad (o : Option (ZMod q)) :
      (table.expect fun y => if SmallSchedule.valid ws os q d ⟨o,y⟩ then (1:ℝ) else 0) ≤
        (coin o).expect (score f)+1/512 := by
    have cmp : (table.expect fun y => if SmallSchedule.valid ws os q d ⟨o,y⟩ then (1:ℝ) else 0) ≤
        table.expect (fun y => (f ⟨o,y⟩).val) := by
      apply table.expect_mono
      intro y
      by_cases v : SmallSchedule.valid ws os q d ⟨o,y⟩
      · have keep : (ModularBranchLaw.check (ws++os) q (project ws os q d ⟨o,y⟩)).isSome := good _ v
        simp [v,f,worth,keep]
      · simp only [v,ite_false]; exact (f ⟨o,y⟩).property.1
    have loss := IntegerFairProgram.loss (calls ws d) (labelProgram ws q d hd o) f
    rw [prime_labels_mean] at loss
    have δ : (depth ws d:ℝ)/(32*(calls ws d+1:ℝ)) ≤ 1/512 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [calls,Nat.cast_mul,Nat.cast_ofNat]
      linarith
    change _ ≤ (coin o).expect (score f)+1/512
    change (table.expect (fun y => (f ⟨o,y⟩).val))-(coin o).expect (score f) ≤ _ at loss
    linarith
  rw [success_expect,attempt,bind_expect]
  change (mixedTrial _ n (fun _ => table)).mass _ ≤ _+_
  simp only [Law.mass,Law.restricted,mixed_mean]
  rw [← n.expect_const (1/512),← n.expect_add]
  apply n.expect_mono
  intro o
  apply (bad o).trans_eq
  congr 1
  simp only [ModularBranchLaw.push,DenseAlgorithmLaw.map_expect]
  apply congrArg (coin o).expect
  funext s
  cases s with
  | none => rfl
  | some h => rfl

theorem raw_success (ws os : List ℕ) (q d B : ℕ) [NeZero q] (hd : d≤ws.length)
    (pos : 0<B) (hq : q<2^(ws++os).length)
    (lo : binaryExcess (residueWeights (q:=q) (ws++os))≤B)
    (hi : B≤2*binaryExcess (residueWeights (q:=q) (ws++os)))
    (ok : balancedTest ws d=none) : (1:ℝ)/40 ≤ success (attempt ws os q d B hd pos) := by
  let R := ws.length.choose d
  have hr : 0<R := Nat.choose_pos hd
  let _ := ConcretePrimes.nonempty hr
  have first := small_deficit_pair ws os q d _ B hq pos lo hi ok hd
    (SmallSchedule.P ws d) (SmallSchedule.pr ws d)
    (fun p hin => ((ConcretePrimes.mem R p).mp hin).1.trans (ConcretePrimes.ceiling hr))
    hr (ConcretePrimes.sufficient hr ws.sum.size)
  have h := attempt_loss ws os q d B hd pos
  dsimp only at h first
  have both := first.trans h
  linarith

def arm (ws os : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (B : ℕ) :
    Law (Option (Witness (ws++os))) :=
  if pos : 0<B then retryLaw (attempt ws os q d B hd pos) 64 else failLaw

def low (ws os : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (bound : ℕ) :
    Law (Option (Witness (ws++os))) :=
  if balancedTest ws d=none then
    AlgorithmComposition.schedule ((guessSchedule bound).map (arm ws os q d hd))
  else ModularBranchLaw.low ws os q d hd bound

theorem low_success (ws os : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length)
    (bound : ℕ) (hq : q<2^(ws++os).length)
    (small : binaryExcess (residueWeights (q:=q) (ws++os))≤bound) :
    (2:ℝ)/3 ≤ success (low ws os q d hd bound) := by
  unfold low
  split
  next ok =>
    have excess := IdealSampler.excess_pos_of_pigeonhole
      (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) (residueWeights (q:=q) (ws++os)))
      (show q < Fintype.card (∀ _ : Fin (ws++os).length, Fin 2) by simpa using hq)
    obtain ⟨B,hB,pos,lo,hi⟩ := guessSchedule_has_correct_scale bound _ excess small
    apply le_trans _ (AlgorithmComposition.schedule_success_member _ _ (List.mem_map_of_mem hB))
    rw [arm,dite_eq_left pos,success,attempt_sum_some,retry_failure]
    have hh := raw_success ws os q d B hd pos hq lo hi ok
    have hf := attempt_sum_some (attempt ws os q d B hd pos)
    change success _ = _ at hf
    have a := pow_le_pow_left₀ ((attempt ws os q d B hd pos).weight_nonneg none)
      (show (attempt ws os q d B hd pos).weight none ≤ 1-1/40 by linarith) 64
    have u : (1-(1:ℝ)/40)^64 ≤ 1/3 := by norm_num
    linarith [a.trans u]
  next => exact ModularBranchLaw.low_success ws os q d hd bound hq small 

theorem low_invalid (ws os : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length)
    (bound : ℕ) (y : Witness (ws++os)) (bad : ¬PaddedDense.originalSolution (ws++os) q (raw y)) :
    (low ws os q d hd bound).weight (some y)=0 := by
  unfold low
  split
  · apply AlgorithmComposition.schedule_support _ (fun y => PaddedDense.originalSolution (ws++os) q (raw y)) ?_ y bad
    intro p hp v hv
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp hp
    unfold arm
    split
    next hb =>
      apply retry_preserves_support _ (fun y => PaddedDense.originalSolution (ws++os) q (raw y)) ?_ 64 v hv
      intro z hz
      simp only [attempt,bindLaw]
      apply Finset.sum_eq_zero
      intro o _
      rw [ModularBranchLaw.push_invalid _ _ _ _ z hz,mul_zero]
    next => rfl
  · exact ModularBranchLaw.low_invalid ws os q d hd bound y bad 

theorem clipped_success (ws os : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length)
    (k : ℕ) (hq : q<2^(ws++os).length)
    (eligible : (ws++os).length ≤ 2*k ∨
      binaryExcess (residueWeights (q:=q) (ws++os)) ≤ 2^(2*k)) :
    (2:ℝ)/3 ≤ success (low ws os q d hd (2^min (ws++os).length (2*k))) := by
  apply low_success _ _ _ _ _ _ hq
  by_cases len : (ws++os).length ≤ 2*k
  · rw [min_eq_left len]
    have hh := excess_le_population (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2)
      (residueWeights (q:=q) (ws++os)))
    have card : Fintype.card (∀ _ : Fin (ws++os).length, Fin 2) = 2^(ws++os).length := by simp
    rwa [card] at hh
  · rw [min_eq_right (by omega)]; exact eligible.resolve_left len

/-- Every rank of the prime pool and each residue label fits in h+3 bits. -/
theorem label_fits (ws : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (o : Option (ZMod q)) :
    fits (ws.length+3) (labelProgram ws q d hd o) := by
  let R := ws.length.choose d
  let P := SmallSchedule.P ws d
  have hr : R.size ≤ ws.length+1 :=
    (Nat.size_le_size (Nat.choose_le_two_pow ws.length d)).trans_eq Nat.size_pow
  have pmax (p : ℕ) (inP : p ∈ P) : p≤2^(ws.length+1) :=
    ((ConcretePrimes.mem R p).1 inP).1.trans (Nat.pow_le_pow_right (by decide) hr)
  have card : P.card ≤ 2^(ws.length+1)+1 := by
    have incl : P ⊆ Finset.range (2^(ws.length+1)+1) := by
      intro y hy; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (pmax y hy))
    simpa using Finset.card_le_card incl
  have upper : 2^(ws.length+1)+1 < 2^(ws.length+3) := by
    have eq : (2:ℕ)^(ws.length+3) = 2^(ws.length+1)*4 := pow_add 2 (ws.length+1) 2
    rw [eq]
    have : 0 < 2^(ws.length+1) := by positivity
    omega
  apply fits_prime
  · exact Nat.size_le.mpr (card.trans_lt upper)
  · intro p
    apply fits_vector
    · exact Nat.size_le.mpr (lt_of_le_of_lt (pmax p.val p.property) (by omega))
    · intro _; trivial

/-- The largest allowed physical bit tape on any measured residue, times all
64 repetitions at every guess. A short relation reaches no fair rank draws. -/
def coinBudget (ws : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (bound : ℕ) :=
  if balancedTest ws d=none then
    (guessSchedule bound).length*64*(Finset.univ.sup fun o : Option (ZMod q) =>
      bitCap (calls ws d) (labelProgram ws q d hd o))
  else 0

private def coinFactor {R : Type*} [CommSemiring R] (n : R) :=
  let L := 2*n+3
  let w := 1000*(1+3*(L+1)*L)
  let D := 1+4000*w
  (L+2)*64*(D*(4*(16*D+6)*(L+3)))

def coinPolynomial : Polynomial ℕ := coinFactor Polynomial.X

theorem coins_polynomial (n : ℕ) (ws os : List ℕ) (q d k : ℕ) [NeZero q] (hd : d≤ws.length)
    (len : (ws++os).length≤2*n+3) (bits : ws.sum.size≤2*n+3) :
    coinBudget ws q d hd (2^min (ws++os).length (2*k)) ≤ coinPolynomial.eval n := by
  let L := 2*n+3
  let W := 1000*(1+3*(L+1)*L)
  let D := 1+4000*W
  have hlen : ws.length≤L := (Nat.le_add_right _ os.length).trans (by simpa only [List.length_append] using len)
  have wle : SmallSchedule.w ws d ≤ W := (ConcretePrimes.cap_in_input_bits ws.sum.size).trans (by
    dsimp only [W]; gcongr)
  have dep : depth ws d ≤ D := by dsimp only [depth,labels,D]; omega
  have cap : rejectionCap (calls ws d) ≤ 4*(16*D+6) := by
    have hh : (calls ws d+1).size ≤ calls ws d+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [calls,rejectionCap] at *
    omega
  have sup : (Finset.univ.sup fun o : Option (ZMod q) => bitCap (calls ws d) (labelProgram ws q d hd o)) ≤
      D*(4*(16*D+6)*(L+3)) := by
    apply Finset.sup_le
    intro o _
    apply (bit_bound _ _ _ (label_fits ws q d hd o)).trans
    gcongr
  have eval : coinPolynomial.eval n=(L+2)*64*(D*(4*(16*D+6)*(L+3))) := by
    simp [coinPolynomial,coinFactor,L,W,D]
  rw [eval]
  unfold coinBudget
  split
  · apply Nat.mul_le_mul _ sup
    apply Nat.mul_le_mul_right
    simp only [guessSchedule,List.length_map,List.length_range,Nat.log2_two_pow]
    omega
  · exact Nat.zero_le _

end
end PESS.IntegerMeasuredFair
