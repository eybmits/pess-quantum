import Analysis.QRACMFarRun
import Analysis.QRACMConcreteTableWork
import Analysis.QRACMFarShortWork
import Analysis.QRACMFarSearchWork

/-! Resource bounds on the concrete visible far trials. The short test and
three reached table constructions are classical. The second bound counts
amplification rounds in the direct, short-draw, and partner searches. -/
namespace PESS.QRACMFarTrialWork

open QRACMFarList QRACMFarRun QRACMConcreteTable QRACMConcreteTableWork QRACMConcreteSearchCaps
open QRACMFarShortWork QRACMFarSearchWork QRACMFarBudget QRACMDraw
open IntegerStructure IntegerKey IntegerPermutation PESSProof.Dictionary

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ) (t : Tag a)

abbrev pivot := firstBlock a t
abbrev outside := remaining a t
abbrev h := (pivot a t).length
abbrev d := h a t/10

abbrev table (ok : balancedTest (pivot a t) (d a t)=none) :=
  params (pivot a t) (outside a t) (d a t) (Nat.div_le_self _ _) ok

def shortOps : ℕ := (IntegerShortWork.test (pivot a t) (d a t)).2

def setupOps (ok : balancedTest (pivot a t) (d a t)=none)
    (z : (table a t ok).Settings) : ℕ :=
  (IntegerPrimeRanks.prepare ((h a t).choose (d a t))).2 +
  (IntegerPrimeRanks.prepare (ConcreteDictionary.otherScale (h a t) (d a t))).2 +
  preparation (table a t ok) z

def rounds (ok : balancedTest (pivot a t) (d a t)=none) : ℕ :=
  let B := (table a t ok).addressSize
  let T := drawCount a t
  let Δ := threshold a t
  directCap (M a t) B (BlockSize (pivot a t)) Δ +
    T*shortDrawCap (2^(d a t)) + partnerCap B T (M a t) (P a t) Δ

def classicalFactor (ok : balancedTest (pivot a t) (d a t)=none) : ℕ :=
  2*shortCoeff (h a t) (pivot a t).sum.size +
    3*tableCoeff (h a t) (outside a t).length (pivot a t).sum.size (table a t ok).w

def roundsFactor : ℕ :=
  (32*P a t+4)*(16*chi a t*zeta n)+256*(P a t)^3+8

/-- All short-relation work and all three possible fresh table preparations
on a trial have the claimed far exponent, uniformly over the actual draws. -/
theorem counted_classical
    (ok : balancedTest (pivot a t) (d a t)=none)
    (z₀ z₁ z₂ : (table a t ok).Settings) :
    ((shortOps a t + setupOps a t ok z₀ + setupOps a t ok z₁ + setupOps a t ok z₂:ℕ):ℝ) ≤
      (classicalFactor a t ok:ℝ)*2^(11*(n:ℝ)/50) := by
  let ws := pivot a t
  let os := outside a t
  have wid : ws.length≤block n := by simp [ws,firstBlock]
  have s := short_exponent ws n wid
  have z0 := table_exponent ws os n wid ok z₀
  have z1 := table_exponent ws os n wid ok z₁
  have z2 := table_exponent ws os n wid ok z₂
  unfold classicalFactor shortOps setupOps
  push_cast at z0 z1 z2 ⊢
  dsimp only [pivot,outside,h,d,ws,os,table] at s z0 z1 z2 ⊢
  nlinarith only [s,z0,z1,z2]

private theorem full_block (population : 2^(4*(n/5))≤M a t) (nlarge : 5≤n) :
    (pivot a t).length=block n := by
  unfold pivot firstBlock
  rw [List.length_take,min_eq_left]
  have hblock : block n≤4*(n/5) := by unfold block; omega
  apply hblock.trans
  have len : (firstBlock a t).length+(remaining a t).length=(list a t).length := by
    simpa only [firstBlock,remaining,List.length_append] using
      congrArg List.length (List.take_append_drop (block n) (list a t))
  unfold M Population at population
  rw [len] at population
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp population

/-- The ceiling and population inequality hold for each scheduled tag, so
the round count bound also applies to trials with little actual surplus. -/
theorem counted_rounds
    (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5))
    (ok : balancedTest (pivot a t) (d a t)=none) :
    (rounds a t ok:ℝ)≤(roundsFactor a t:ℝ)*2^(11*(n:ℝ)/50) := by
  have nlarge : 5≤n := by
    by_contra! h
    have div : n/5=0 := by omega
    rw [div,pow_zero] at cutoff
    have pos : 0<chi a t*zeta n := by unfold chi P QRACMConcretePolynomialDraw.overhead zeta; positivity
    rw [Nat.mul_assoc] at cutoff
    omega
  have pop := all_populations_lower a promise far t
  have len := full_block a t pop nlarge
  have caps := round_exponent (pivot a t) (outside a t) n (zeta n) (threshold a t)
    len ok pop (threshold_density a t) cutoff
  unfold rounds roundsFactor drawCount chi
  dsimp only at caps
  push_cast at caps ⊢
  exact caps

end
end PESS.QRACMFarTrialWork
