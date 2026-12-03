import Historical.IntegerFiniteWork
import Historical.IntegerCandidateSchedule
import Historical.IntegerInputWork
import Historical.IntegerShortSchedule
import Historical.IntegerSmallResources
import Historical.IntegerShortExecution
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Ordinary work outside the dense birthday trials and the measured low-excess
lookup. This upper ledger follows the input branch. It allows all tags, all
short-test prefixes, both low short-test evaluations and two mask decodes.
The finite branch pays the cost returned by the literal reference search. -/
namespace PESS.IntegerOrdinaryOverhead
open IntegerStructure IntegerSmallPlan IntegerSmallRun IntegerHeadlineBudget IntegerHeadlineThreshold
open IntegerCandidateWork IntegerVisibleFamily IntegerShortWork IntegerInputWork IntegerSmallResources
open IntegerKey IntegerPermutation IntegerHeadlineStructure PaddedDense Polynomial

private def common {R : Type*} [CommSemiring R] (n : R) :=
  (5*(n+1)*n+4*n)+n*(3*n+11)+4*n+10
private def makeLarge {R : Type*} [CommSemiring R] (n : R) :=
  n*(3*n+11)+100*(n+1)^2+1
private def layouts {R : Type*} [CommSemiring R] (n : R) :=
  7*(n+1)+(n+1)*(41*(n+1)+4)+3*(n+1)+2
private def recovering {R : Type*} [CommSemiring R] (n : R) :=
  41*(n+1)+4+((n+1)*(2*n+12)+3)+(2*n+3)+(14*n+2)+5*n+4
private def perTest {R : Type*} [CommSemiring R] (m bits : R) :=
  (m+1)*(4*(7*m+bits+18)+8*m+17)+m+3
/-- Radius computation, slicing, loop control, and verification of a possible
short witness use at most this many extra operations per visited dense key. -/
def prefixExtras {R : Type*} [CommSemiring R] (m : R) := (m+1)*(10*m+9+8*(m+1)^2+12)

private def largeFactor {R : Type*} [CommSemiring R] (n : R) :=
  common n+makeLarge n+layouts n+(n+1)*(2*recovering n+prefixExtras (n+1))+
    (n+1)*((n+2)*perTest (n+1) (2*n))

private def smallFactor {R : Type*} [CommSemiring R] (n : R) :=
  let m := 2*n+1
  let bits := 2*n+3
  common n+(19*n+27)+(5*n+1)+(20*n+12)+12*(m+1)^2+
    3*prefixExtras m+3*((m+1)*perTest m bits)

theorem early_refinement (n : ℕ) (ws : List ℕ) :
    (IntegerShortExecution.run n ws).1=IntegerDenseRun.early n ws ∧
      (IntegerShortExecution.run n ws).2 ≤ scanTests n ws+prefixExtras ws.length :=
  ⟨IntegerShortExecution.output ..,IntegerShortExecution.work ..⟩

noncomputable def polynomial : ℕ[X] := C (2^75) + largeFactor X + smallFactor X

private theorem eval_poly (n : ℕ) :
    polynomial.eval n = 2^75+largeFactor n+smallFactor n := by
  simp [polynomial,largeFactor,smallFactor,common,makeLarge,layouts,recovering,perTest,prefixExtras]

private theorem scale_self (n K : ℕ) : K≤K*2^budgetBits n := by
  have hs : 1≤2^budgetBits n := Nat.one_le_pow _ _ (by decide)
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hs

private theorem input_bound {n : ℕ} (a : Fin n → ℕ) : (decideSmall a).2 ≤ common n := by
  apply (decideSmall_work a).trans
  dsimp only [common]
  gcongr
  exact Nat.log2_le_self _

private theorem mono_test (a b d e : ℕ) (hm : a≤b) (hb : d≤e) :
    prefixFactor a d ≤ perTest b e := by
  dsimp only [prefixFactor,perTest]
  gcongr

private theorem mono_extras (a b : ℕ) (h : a≤b) : prefixExtras a ≤ prefixExtras b := by
  dsimp only [prefixExtras]; gcongr

def large {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  let b := sortedRead a
  let p := visiblePlan a
  (decideSmall a).2+(makePlan b).2+(allWeights b p).2+
    (family a).length*(2*recovering n+prefixExtras (n+1))+allTests a

theorem large_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    large a ≤ largeFactor n*2^budgetBits n := by
  have i := input_bound a
  have p := (makePlan_spec a).2
  have w := allWeights_work (sortedRead a) (visiblePlan a)
  have cnt := Nat.mul_le_mul_right (2*recovering n+prefixExtras (n+1)) (family_length a)
  have t := all_tests_work a hp
  let H := common n + makeLarge n + layouts n + (n+1)*(2*recovering n+prefixExtras (n+1))
  have overhead : (decideSmall a).2+(makePlan (sortedRead a)).2+(allWeights (sortedRead a) (visiblePlan a)).2+
      (family a).length*(2*recovering n+prefixExtras (n+1)) ≤ H :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add i p) w) cnt
  apply (Nat.add_le_add (overhead.trans (scale_self n H)) t).trans_eq
  change H*_+((n+1)*((n+2)*perTest (n+1) (2*n)))*_ = (H+_)*_
  exact (Nat.add_mul H _ _).symm

def small {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) : ℕ :=
  let p := make a hp (window_ok a hn hs)
  let w := fun i => (p.weights i:ℤ)
  let q := p.key.q
  let xs := ModularOriginalMasks.words q w
  let z := padded xs q
  (decideSmall a).2+prepareWork a hp (window_ok a hn hs)+
    (PaperModular.prefixRun q (PaperModular.prefixLength q) w).scalarOps+
    (20*n+12)+12*(z.length+1)^2+2*prefixExtras xs.length+prefixExtras z.length+
    2*scanTests n xs + scanTests n z

/-- The last low-excess prefix is part of the charged full sweep. Two sweeps
cover the separate deterministic calls in SmallOriginal.run and .result. -/
theorem short_prefix_charged (n : ℕ) (ws : List ℕ) :
    let i := block n ws.length
    (test (ws.take i) (radius i)).2 ≤ scanTests n ws := by
  let k := block n ws.length
  let i : Fin (k+1) := ⟨k,Nat.lt_succ_self _⟩
  let f (j : Fin (k+1)) := (test (ws.take j.val) (radius j.val)).2
  let ls := (List.finRange (k+1)).map f
  change f i ≤ ls.sum
  have inside : f i ∈ ls := List.mem_map_of_mem (List.mem_finRange i)
  exact List.single_le_sum (l:=ls) (fun x _ => Nat.zero_le x) (f i) inside

theorem small_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :
    small a hp hn hs ≤ smallFactor n*2^budgetBits n := by
  let hsz := window_ok a hn hs
  let p := make a hp hsz
  let w := fun i => (p.weights i:ℤ)
  let q := p.key.q
  let xs := ModularOriginalMasks.words q w
  let z := padded xs q
  let m := 2*n+1
  let bits := 2*n+3
  obtain ⟨lx,lq,_,red⟩ := ModularOriginalMasks.reduced_prefix w p.key.positive p.key.fits
  have hx : xs.length ≤ n := lx.trans p.len
  obtain ⟨zm,zb⟩ := padded_dimensions n q xs hx lq red
  change z.length≤m at zm
  change z.sum.size≤bits at zb
  have xz : xs.sum ≤ z.sum := by simp [z,padded]
  have xb : xs.sum.size ≤ bits := (Nat.size_le_size xz).trans zb
  let F := (m+1)*perTest m bits
  have tests (ws : List ℕ) (len : ws.length ≤ m) (b : ws.sum.size ≤ bits) :
      scanTests n ws ≤ F*2^budgetBits n := (scan_work n ws).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right len _) (mono_test _ _ _ _ len b)))
  have xm : xs.length ≤ m := le_trans hx (by dsimp only [m]; omega)
  have tx := tests xs xm xb
  have tz := tests z zm zb
  have i := input_bound a
  have k := prepareWork_le a hp hsz
  have reduced : (PaperModular.prefixRun q (PaperModular.prefixLength q) w).scalarOps ≤ 5*n+1 := by
    rw [PaperModular.prefixRun,PaperModular.reduce_ops]
    rw [show PaperModular.prefixLength q=xs.length from (ModularOriginalMasks.words_length q w).symm]
    omega
  have Z := Nat.pow_le_pow_left (Nat.add_le_add_right zm 1) 2
  have xe := mono_extras _ m xm
  have ze := mono_extras _ m zm
  let H := common n+(19*n+27)+(5*n+1)+(20*n+12)+12*(m+1)^2+3*prefixExtras m
  have overhead : (decideSmall a).2+prepareWork a hp hsz+
      (PaperModular.prefixRun q (PaperModular.prefixLength q) w).scalarOps+
      (20*n+12)+12*(z.length+1)^2+2*prefixExtras xs.length+prefixExtras z.length ≤ H := by
    dsimp only [H]; omega
  have scaled := overhead.trans (scale_self n H)
  apply (Nat.add_le_add (Nat.add_le_add scaled (Nat.mul_le_mul_left 2 tx)) tz).trans_eq
  change H*2^budgetBits n+2*(F*2^budgetBits n)+F*2^budgetBits n=(H+3*F)*2^budgetBits n
  ring

def ordinary {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  if hn : 32≤n then
    if h : Small a then small a hp hn h else large a
  else (IntegerFiniteWork.run a).2

theorem bounded {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    ordinary a hp ≤ polynomial.eval n * 2^budgetBits n := by
  rw [eval_poly]
  unfold ordinary
  split
  next hn =>
    split
    next hs => exact (small_bound a hp hn hs).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    next => exact (large_bound a hp).trans (Nat.mul_le_mul_right _ (by omega))
  next hn =>
    exact ((IntegerFiniteWork.run_work a (by omega)).trans (scale_self n _)).trans
      (Nat.mul_le_mul_right _ (by omega))

end PESS.IntegerOrdinaryOverhead
