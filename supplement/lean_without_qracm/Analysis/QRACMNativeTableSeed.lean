import Analysis.QRACMNativeRanks
import Historical.IntegerPrimeRanks
import Historical.IntegerMeasuredFair
import Historical.WindowCappedTables

/-! Native rank measurements and a single read of the prepared sieve yield
the actual prime-and-label choices in the modular witness and factor tables. -/
namespace PESS.QRACMNativeTableSeed
open IntegerFairProgram DenseBin DenseAlgorithmLaw DenseAlgorithmTape IntegerMeasuredFair
open WindowCappedPivot WindowCappedTables DenseAlgorithmSampling PaperBirthday
open scoped BigOperators
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def primeAt (R : ℕ) (i : Fin (ConcretePrimes.pool R).card) : ConcretePrimes.pool R :=
  ⟨((IntegerPrimeRanks.prepare R).1[i.val]?).getD 0,by rw [IntegerPrimeRanks.read]; exact ((ConcretePrimes.pool R).orderIsoOfFin rfl i).property⟩

theorem primeAt_eq (R : ℕ) (i : Fin (ConcretePrimes.pool R).card) :
    primeAt R i=(ConcretePrimes.pool R).orderIsoOfFin rfl i := by
  apply Subtype.ext; simp [primeAt,IntegerPrimeRanks.read]

variable (ws : List ℕ) (d : ℕ) (hd : d≤ws.length)

private def fill (p : SmallSchedule.P ws d) : Program (Settings ws d) (0+labels ws d) :=
  vector p.val (SmallSchedule.pr ws d p.val p.property).pos (labels ws d) (fun v => .ret ⟨p,v⟩)

private theorem pool_pos (hd : d≤ws.length) : (SmallSchedule.P ws d).Nonempty := Finset.nonempty_coe_sort.mp (ConcretePrimes.nonempty (Nat.choose_pos hd))

def program : Program (Settings ws d) (depth ws d) :=
  .rank _ (Finset.card_pos.mpr (pool_pos ws d hd)) fun i => fill ws d (primeAt (ws.length.choose d) i)

private theorem program_eq : program ws d hd = prime (SmallSchedule.P ws d) (pool_pos ws d hd) (fill ws d) := by
  have H : primeAt (ws.length.choose d) = fun i => (SmallSchedule.P ws d).orderIsoOfFin rfl i := funext (primeAt_eq _)
  unfold program prime
  rw [H]

private theorem mixed_mean {X : Type} [Fintype X] (Y : X → Type) [∀x,Fintype (Y x)]
    (p : Law X) (v : (x:X)→Law (Y x)) (f : (Σ x,Y x) → ℝ) :
    (mixedTrial Y p v).expect f = p.expect fun x => (v x).expect fun y => f ⟨x,y⟩ := by
  simp only [Law.expect,mixedTrial,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

theorem run_eq : QRACMNativeRanks.run (program ws d hd) = WindowCappedPivot.law ws d hd := by
  let npos := ConcretePrimes.nonempty (Nat.choose_pos hd)
  rw [QRACMNativeRanks.run_eq,program_eq]
  apply law_eq_of_expect
  intro f
  rw [prime_expect]
  unfold WindowCappedPivot.law firstPrimeLaw
  rw [mixed_mean]
  apply congrArg _; funext p
  let : NeZero p.val := ⟨(SmallSchedule.pr ws d _ p.property).ne_zero⟩
  unfold fill
  rw [vector_expect]
  simp only [idealLaw,pure_expect]

private theorem fits_of_size {A : Type} {n w : ℕ} (p : Program A n) (h : fits w p) : QRACMNativeRanks.widthFits w p := by
  induction p with
  | ret => trivial
  | rank m pos next ih => exact ⟨NumericSamplerResources.indexBits_le _ _ pos (Nat.size_le.mp h.1).le,fun i => ih i (h.2 i)⟩

theorem path_bounds (h : QRACMNativeRanks.Path (program ws d hd)) :
    let W := ws.length+3
    let u := QRACMNativeRanks.usage (program ws d hd) h
    u.1 ≤ depth ws d*QRACMNativeRanks.eventBound W ∧ u.2.1≤FiniteAbelianUniformExecution.bitBound W ∧ u.2.2≤depth ws d*W := by
  apply QRACMNativeRanks.path_bounds
  apply fits_of_size
  rw [program_eq]
  apply fits_prime
  · have H := label_fits ws 1 d hd none
    exact H.1
  intro p
  unfold fill
  have width : p.val.size≤ws.length+3 := by
    have rel := ((ConcretePrimes.mem _ _).mp p.property).1
    have hr := Nat.size_le_size (Nat.choose_le_two_pow ws.length d)
    rw [Nat.size_pow] at hr
    apply Nat.size_le.mpr
    calc p.val ≤ 2^(ws.length+1) := rel.trans (Nat.pow_le_pow_right (by decide) hr)
         _ < 2^(ws.length+3) := Nat.pow_lt_pow_right (by decide) (by omega)
  apply fits_vector _ _ _ _ width; intro v; trivial

variable (l r : List ℕ) (dl dr : ℕ) (hl : dl≤l.length) (hr : dr≤r.length)

def pair := bindLaw (QRACMNativeRanks.run (program l dl hl)) fun z =>
  mapLaw (QRACMNativeRanks.run (program r dr hr)) (Prod.mk z)

theorem pair_eq : pair l r dl dr hl hr=pairLaw l r dl dr hl hr := by simp only [pair,pairLaw,run_eq]

def tape (n : ℕ) := tapeLaw (pair l r dl dr hl hr) n

theorem tape_eq (n : ℕ) : tape l r dl dr hl hr n=tapeLaw (pairLaw l r dl dr hl hr) n := by rw [tape,pair_eq]

end
end PESS.QRACMNativeTableSeed
