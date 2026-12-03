import Historical.IntegerDenseFair
import Historical.IntegerFairSequence

/-! End-to-end ordinary fair-bit version of the dense integer solver. Every
one of its ranks has a finite timeout, including tags, primes and addresses.
Two independent complete runs absorb the aggregate timeout probability. -/
namespace PESS.IntegerDenseFairRun
open IntegerFairProgram DenseBin DenseAlgorithmLaw DenseAlgorithmTape PaperBirthday
open ResidueFamily PrimeHash ConcreteDense IntegerHeadlineBudget IntegerHeadlineThreshold
open IntegerDenseRun ProbabilisticControl

noncomputable section
open Classical

abbrev Tag (n : ℕ) (ws : List ℕ) := Fin (block n ws.length+1)
abbrev params (n : ℕ) (ws : List ℕ) (t : Tested n ws) (i : Tag n ws) :=
  arms ws (block n ws.length) (IntegerHeadlineDense.radii n ws) (IntegerDenseRun.valid n ws) t i

def slotBudget (n : ℕ) (ws : List ℕ) := 2*draws n ws+4000*ConcreteDense.width ws.length ws.sum.size+3

abbrev maximum (n : ℕ) (ws : List ℕ) (_t : Tested n ws) := slotBudget n ws

theorem room (n : ℕ) (ws : List ℕ) (t : Tested n ws) (i : Tag n ws) :
    IntegerDenseFair.slots (params n ws t i) (draws n ws) ≤ maximum n ws t := by
  let l := ws.take i.val
  have hl : l.length≤ws.length := by simp [l]
  have hs : l.sum≤ws.sum := by
    have eq := congrArg List.sum (List.take_append_drop i.val ws)
    rw [List.sum_append] at eq
    dsimp only [l]; omega
  have hd := Nat.size_le_size hs
  have hw : (params n ws t i).w≤ConcreteDense.width ws.length ws.sum.size := by
    apply (ConcretePrimes.cap_in_input_bits (h:=l.length) (d:=IntegerHeadlineDense.radii n ws i) l.sum.size).trans
    unfold ConcreteDense.width
    gcongr
  unfold IntegerDenseFair.slots Parameters.labels maximum slotBudget
  omega

def record (n : ℕ) (ws : List ℕ) (t : Tested n ws) (i : Tag n ws)
    (h : IntegerDenseFair.History (params n ws t i) (draws n ws)) : IntegerDenseRun.History n ws t := ⟨i,h⟩

def rawTagged (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    Program (IntegerDenseRun.History n ws t) (maximum n ws t+1) :=
  .rank (block n ws.length+1) (Nat.succ_pos _) fun i =>
    pad (IntegerDenseFair.arm (params n ws t i) (draws n ws)
      (fun h => .ret (record n ws t i h))) (maximum n ws t)
      (room n ws t i)

theorem raw_exact (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    idealLaw (rawTagged n ws t) = trial n ws t := by
  apply law_eq_of_expect
  intro f
  unfold rawTagged
  rw [idealLaw,bind_expect]
  simp only [pad_mean,IntegerDenseFair.arm_expect,idealLaw,pure_expect]
  unfold trial
  have M {X : Type} [Fintype X] (Y : X → Type) [∀ x,Fintype (Y x)]
      (L : Law X) (U : (x : X) → Law (Y x)) (g : (Σ x,Y x) → ℝ) :
      (mixedTrial Y L U).expect g=L.expect fun x => (U x).expect fun y => g ⟨x,y⟩ := by
    simp only [Law.expect,mixedTrial,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]
  rw [M]
  rfl

def tagged (n : ℕ) (ws : List ℕ) (t : Tested n ws) :=
  mapped (result n ws t) (rawTagged n ws t)

theorem tagged_exact (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    idealLaw (tagged n ws t) = mapLaw (trial n ws t) (result n ws t) := by
  apply law_eq_of_expect
  intro f
  rw [tagged,mapped_mean,raw_exact,DenseAlgorithmLaw.map_expect]

def program (n : ℕ) (ws : List ℕ) : Σ d,Program (Option (Pair ws.length)) d :=
  ⟨repeatDepth (slotBudget n ws+1) (repetitions n ws),
   if e : early n ws=none then retry (tagged n ws (tested_of_empty n ws e)) (repetitions n ws)
   else dummy (early n ws) _⟩

theorem ideal_output (n : ℕ) (ws : List ℕ) :
    idealLaw (program n ws).2 = IntegerDenseRun.run n ws := by
  cases e : early n ws with
  | some z =>
    have actual : IntegerDenseRun.run n ws = pureLaw (some z) := by
      unfold IntegerDenseRun.run
      split
      next v h => have hv : v=z := Option.some.inj (h.symm.trans e); subst v; rfl
      next h => simp [e] at h
    rw [actual]
    simp only [program,e,reduceCtorEq,↓reduceDIte]
    apply law_eq_of_expect
    intro f
    rw [dummy_mean,pure_expect]
  | none =>
    let t := tested_of_empty n ws e
    have actual : IntegerDenseRun.run n ws=retryLaw (mapLaw (trial n ws t) (result n ws t)) (repetitions n ws) := by
      unfold IntegerDenseRun.run
      split
      next v h => simp [e] at h
      next h => rfl
    rw [actual]
    simp only [program,dite_eq_left e,retry_exact,tagged_exact]

def run (n : ℕ) (ws : List ℕ) :=
  let p := program n ws
  retryLaw (flatten p.2 p.1) 2

theorem success_of_ideal (n : ℕ) (ws : List ℕ)
    (hs : (2:ℝ)/3 ≤ success (IntegerDenseRun.run n ws)) : (2:ℝ)/3 ≤ success (run n ws) := by
  apply wins _ _ le_rfl
  rwa [ideal_output]

theorem sound (n : ℕ) (ws : List ℕ) (z : Pair ws.length) (nz : (run n ws).weight (some z)≠0) :
    Good ws z := by
  apply IntegerDenseRun.run_sound n ws z
  intro bad
  apply nz
  apply retry_preserves_support _ (fun y => y≠z) _ _ _ (fun h => h rfl)
  intro y no
  obtain rfl : y=z := by simpa using no
  apply flatten_support
  rwa [ideal_output]

end
end PESS.IntegerDenseFairRun
