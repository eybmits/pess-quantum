import Historical.IntegerMeasuredJoint
import Historical.IntegerRunResourcesOriginal

/-! A joint run of the two ordinary dictionary algorithms, with a fixed
polynomial overhead on the original input length. The counts include failed
measured recoveries and all executed dense lookups/terminal scans. -/
namespace PESS.IntegerOriginalCosts
open DenseBin DenseAlgorithmLaw IntegerMeasuredJoint IntegerMeasuredSchedule IntegerRunResources
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerSmallPlan IntegerSmallRun IntegerStructure
open SmallSchedule QuantumUniformSolver PESSProof.Dictionary Polynomial

noncomputable section
open Classical
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

private def allowance (n : ℕ) := 64*((2*IntegerMeasuredSchedule.factor n+16*(n+1)+1)*2^budgetBits n)
def lowPolynomial : ℕ[X] := (2*X+2)*64*(2*IntegerMeasuredSchedule.factor X+16*(X+1)+1)
def combinedPolynomial : ℕ[X] := lowPolynomial + densePolynomial

variable (n q : ℕ) [NeZero q] (l r : List ℕ)
variable (fits : q<2^(l++r).length) (len : (l++r).length≤n)
variable (split : l.length = min (l.length+r.length) (2*budgetBits n))
variable (small : (2^(l.length+r.length))^2 < 256*2^n*(2^budgetBits n)^2)
variable (red : ∀x∈l++r,x<q)

private def scheduleJoint (hd : radius l.length ≤ l.length) : (bs : List ℕ) →
    Joint (H l q) (SmallSchedule.run l r q (radius l.length) hd bs) (bs.length*allowance n)
  | [] => (Joint.observe _).weaken (Nat.zero_le _)
  | b::bs => by
    let A := armJoint l r q n b hd fits len split small red
    let B := scheduleJoint hd bs
    exact (A.thenDo B).weaken (by simp [Nat.succ_mul,allowance,Nat.add_comm])

private theorem capped {m n : ℕ} (len : m≤n) :
    (guessSchedule (2^block n m)).length*allowance n ≤ lowPolynomial.eval n*2^budgetBits n := by
  have h : (guessSchedule (2^block n m)).length ≤ 2*n+2 := by
    simp only [guessSchedule,List.length_map,List.length_range,Nat.log2_two_pow]
    have bound := (min_le_left m (2*budgetBits n)).trans len
    unfold block; omega
  apply (Nat.mul_le_mul_right _ h).trans_eq
  have pe : lowPolynomial.eval n = (2*n+2)*64*(2*IntegerMeasuredSchedule.factor n+16*(n+1)+1) := by
    simp only [lowPolynomial,IntegerMeasuredSchedule.factor,eval_add,eval_mul,eval_ofNat,eval_natCast,eval_one,eval_X,eval_pow,Nat.cast_id]
  rw [pe]; unfold allowance; ac_rfl

def lowJoint (hd : radius l.length ≤ l.length) :
    Joint (ModularBranchLaw.Witness (l++r))
      (ModularBranchLaw.low l r q (radius l.length) hd (2^block n (l++r).length))
      (lowPolynomial.eval n*2^budgetBits n) := by
  let B := 2^block n (l++r).length
  have raw : Joint (SmallOriginal.Tag l q (radius l.length))
      (SmallOriginal.run l r q (radius l.length) hd B) (lowPolynomial.eval n*2^budgetBits n) := by
    unfold SmallOriginal.run
    split
    next z => exact (Joint.observe _).weaken (Nat.zero_le _)
    next =>
      let J := scheduleJoint n q l r fits len split small red hd (guessSchedule B)
      convert (J.post (Option.map (Sum.inr (α:=Unit)))).weaken (capped len) using 1
      congr 1; apply Subsingleton.elim
  exact raw.post (fun o => ModularBranchLaw.check (l++r) q (o.bind fun x => (SmallOriginal.result l r q (radius l.length) x).map ModularBranchLaw.mergePair))

theorem scope {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :
    let p := make a hp (window_ok a hn hs)
    let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
    (2^xs.length)^2 < 256*2^n*(2^budgetBits n)^2 := by
  let p := make a hp (window_ok a hn hs)
  have red := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ)) p.key.positive p.key.fits
  let A := distance (IntegerKey.weights (IntegerPermutation.sorted a) n)
  have rank : A^2 ≤ ((2^budgetBits n:ℕ):ℤ)^2*2^n := hs
  have lo := mul_self_lt_mul_self (show (0:ℤ)≤2^p.m by positivity) p.upper
  have base : (2^p.m)^2 < 256*2^n*(2^budgetBits n)^2 := by
    exact_mod_cast (show ((2:ℤ)^p.m)^2 < 256*2^n*((2^budgetBits n:ℕ):ℤ)^2 by nlinarith only [lo,rank])
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) red.1) 2) base

def original {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    Joint (IntegerWorstCaseRun.Pair n) (IntegerWorstCaseRun.run a hp) (lowPolynomial.eval n*2^budgetBits n + densePolynomial.eval n*2^budgetBits n) := by
  let J := originalJoint a hp (lowPolynomial.eval n*2^budgetBits n)
  apply J
  intro hn hs
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  have lr : l++r=xs := List.take_append_drop ..
  obtain ⟨hl,fits,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ)) p.key.positive p.key.fits
  have add : l.length+r.length=xs.length := by simpa only [List.length_append] using congrArg List.length lr
  have split : l.length=min (l.length+r.length) (2*budgetBits n) := by
    rw [add]
    exact List.length_take.trans (min_eq_left (min_le_left ..))
  have small := scope a hp hn hs
  have rad : radius l.length≤l.length := by have h := (radius_bounds l.length).1; omega
  exact lowJoint n p.key.q l r (lr ▸ fits) (lr ▸ hl.trans p.len) split (add ▸ small) (lr ▸ red) rad

end
end PESS.IntegerOriginalCosts
