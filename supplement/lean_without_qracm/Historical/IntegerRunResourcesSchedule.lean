import Historical.IntegerRunResourcesTerminal
import Historical.IntegerTapeBudget

/-! Dense dictionary operations and terminal sort/scan counts on the whole
original-input schedule, allowing every retry and every visible key. -/
namespace PESS.IntegerRunResources

open IntegerHeadlineBudget IntegerDenseRun IntegerHeadlineBatches IntegerHeadlineThreshold
open Polynomial ResidueFamily ConcreteDense PESSProof.Dictionary
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024

def maxLen {R : Type*} [CommSemiring R] (n : R) := 2*n+3
private def widthCap {R : Type*} [CommSemiring R] (L : R) := 1000*(1+3*(L+1)*L)
private def bucketsCap {R : Type*} [CommSemiring R] (L : R) :=
  1+1000*(16*widthCap L)*(3*(L+1))*L
private def drawsFactor {R : Type*} [CommSemiring R] (n L : R) :=
  4*80*32000*(widthCap L)^2*bucketsCap L*(L+1)*(64*(2*n+1)^2)
def repeatFactor {R : Type*} [CommSemiring R] (L : R) :=
  2*(100*(1+18*(L+1)^2*L^2)*(L+1))
def armFactor {R : Type*} [CommSemiring R] (n : R) :=
  let L := maxLen n
  let w := widthCap L
  let t := 4000*w
  let T := bucketsCap L
  let M := 8*w*2^810*(L+1)^2
  let F := 4*L+2*L+(L+2)+5*(3+w+L+1)+18
  let E := 16*w*(2^810*(L+1)^2)
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  let prep := (28*L+8+L)+(28*(2*L+L)*(L+1)+8*(L+1)+(2*L+L))+
    t*M*(7*L+3)+t*(F*M+L+L+3)
  let en := t*((15*L+10)*E+2)
  let q := 12*(2*L+L)+5*(L+L)+7*L+3*L+(L+2)+T+L+46
  let k := drawsFactor n L+1
  2*sieve+prep+en+2*k*q+((5*(2*k+n+1)+2*L+5)*(2*k)+14*L+19)

noncomputable def densePolynomial : ℕ[X] :=
  (X+1)*repeatFactor (maxLen X)*armFactor X

theorem poly_eval (n : ℕ) :
    densePolynomial.eval n=(n+1)*repeatFactor (maxLen n)*armFactor n := by
  simp [densePolynomial,repeatFactor,armFactor,drawsFactor,bucketsCap,widthCap,maxLen]

private theorem draw_mono (n m D : ℕ) (hm : m≤maxLen n) (hb : D≤maxLen n) :
    samplesCoeff n m D ≤ drawsFactor n (maxLen n) := by
  unfold samplesCoeff ConcreteDense.bucketCap ConcreteDense.width drawsFactor bucketsCap widthCap
  gcongr

theorem reps_le (n : ℕ) (xs : List ℕ)
    (hl : xs.length ≤ maxLen n) (hb : xs.sum.size ≤ maxLen n) :
    repetitions n xs ≤ repeatFactor (maxLen n) := by
  have h := (min_le_left xs.length (2*budgetBits n)).trans hl
  unfold repetitions hashLoss repeatFactor
  gcongr
  exact h

/-- A table choice and its two full query tapes. Taking an initial segment of
the key is represented by splitting its actual weight list into two parts. -/
structure Arm (n : ℕ) (weights : List ℕ) where
  ws : List ℕ
  os : List ℕ
  split : ws++os=weights
  within : ws.length ≤ 2*budgetBits n
  distance : radius ws.length ≤ ws.length
  passed : balancedTest ws (radius ws.length)=none
  history : (ConcreteDictionary.make ws os (radius ws.length) distance passed).flatPlan.History
    (draws n (ws++os))

noncomputable def armOps {n : ℕ} {weights : List ℕ} (arm : Arm n weights) : ℕ :=
  let C := ConcreteDictionary.make arm.ws arm.os (radius arm.ws.length) arm.distance arm.passed
  let e := arm.history
  dictionaryOps C e.1.1 e.1.2 e.2.1 e.2.2 +
    (finishChecked (arm.ws++arm.os) C.flatPlan _ e).2

theorem arm_bound {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n) :
    armOps arm ≤ armFactor n*2^budgetBits n := by
  let h := arm.ws.length
  let o := arm.os.length
  let D := arm.ws.sum.size
  let L := maxLen n
  let S := 2^budgetBits n
  let k := drawsFactor n L+1
  let C := ConcreteDictionary.make arm.ws arm.os (radius h) arm.distance arm.passed
  let e := arm.history
  let r := (show C.Settings from e.1.1).2.val
  have hlen : h≤L := by
    have hh := congrArg List.length arm.split
    simp only [List.length_append] at hh
    dsimp only [h,L]; omega
  have olen : o≤L := by
    have hh := congrArg List.length arm.split
    simp only [List.length_append] at hh
    dsimp only [o,L]; omega
  have Dle : D≤L := by
    have ss := congrArg List.sum arm.split
    rw [List.sum_append] at ss
    exact (Nat.size_le_size (show arm.ws.sum≤weights.sum by omega)).trans bits
  obtain ⟨hw₀,hT₀,hr₀⟩ := concrete_parameters arm.ws arm.os _ arm.distance arm.passed e.1.1
  have wle : C.w ≤ widthCap L := hw₀.trans (by unfold width widthCap; gcongr)
  have Tle : C.T ≤ bucketsCap L := hT₀.trans (by unfold bucketCap width bucketsCap widthCap; gcongr)
  have rle : r.size ≤ L+2 := hr₀.trans (Nat.add_le_add_right hlen 2)
  have wsiz : C.w.size≤widthCap L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans wle
  have tmax : C.labels ≤ 4000*widthCap L := Nat.mul_le_mul_left _ wle
  have draw := draw_mono n weights.length weights.sum.size len bits
  rw [←arm.split] at draw
  have dict := dictionary_ops_bound n C e.1.1 e.1.2 e.2.1 e.2.2 arm.within rfl
  have fin := finishChecked_work arm.ws arm.os C (draws n (arm.ws++arm.os)) e
  let N := draws n (arm.ws++arm.os)
  have raw := IntegerHeadlineDense.draw_cap n (arm.ws++arm.os).length (arm.ws++arm.os).sum.size
  change N ≤ samplesCoeff n (arm.ws++arm.os).length (arm.ws++arm.os).sum.size*S+1 at raw
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have nc : N≤k*S := by
    have ha := Nat.mul_le_mul_right S draw
    dsimp only [k]; nlinarith only [raw,ha,hs]
  have logCap : (2*N).log2 ≤ 2*k+n := by
    have a := (Nat.lt_two_pow_self (n:=2*k)).le
    have expo : budgetBits n ≤ n := by unfold budgetBits; omega
    have sn := Nat.pow_le_pow_right (n:=2) (by decide) expo
    have hh := Nat.mul_le_mul a sn
    have bound : 2*N≤2^(2*k+n) := by
      rw [pow_add]; apply le_trans _ hh
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 nc
    exact CoreResourceExecution.log2_le_of_le_power _ _ bound
  have llen : (arm.ws++arm.os).length ≤ L := by simpa only [arm.split] using len
  have fmax : (finishChecked (arm.ws++arm.os) C.flatPlan N e).2 ≤
      ((5*(2*k+n+1)+2*L+5)*(2*k)+14*L+19)*S := by
    apply fin.trans
    have hfield : 5*((2*N).log2+1)+2*(arm.ws++arm.os).length+5 ≤ 5*(2*k+n+1)+2*L+5 := by omega
    have main := Nat.mul_le_mul hfield (Nat.mul_le_mul_left 2 nc)
    have padding : 14*(arm.ws++arm.os).length+19 ≤ (14*L+19)*S :=
      (by omega : 14*(arm.ws++arm.os).length+19 ≤ 14*L+19) |>.trans
        (by simpa using Nat.mul_le_mul_left (14*L+19) hs)
    change (5*((2*N).log2+1)+2*(arm.ws++arm.os).length+5)*(2*N)+14*(arm.ws++arm.os).length+19 ≤ _
    nlinarith only [main,padding]
  let coarse := 2*((40*(L+1)+10)*(2^810*(L+1)^2)+5)+
    ((28*L+8+L)+(28*(2*L+L)*(L+1)+8*(L+1)+(2*L+L))+
      4000*widthCap L*(8*widthCap L*2^810*(L+1)^2)*(7*L+3)+
      4000*widthCap L*((4*L+2*L+(L+2)+5*(3+widthCap L+L+1)+18)*
        (8*widthCap L*2^810*(L+1)^2)+L+L+3))+
    4000*widthCap L*((15*L+10)*(16*widthCap L*(2^810*(L+1)^2))+2)+
    2*k*(12*(2*L+L)+5*(L+L)+7*L+3*L+(L+2)+bucketsCap L+L+46)
  have dc : dictionaryOps C e.1.1 e.1.2 e.2.1 e.2.2 ≤ coarse*S := by
    apply dict.trans
    apply Nat.mul_le_mul_right
    dsimp only [prepCoeff,enumCoeff,pivotCoeff,sieveCoeff,queryFactor,coarse,k]
    gcongr
  apply (Nat.add_le_add dc fmax).trans_eq
  rw [←Nat.add_mul]
  rfl


open IntegerStructure IntegerSmallPlan IntegerSmallRun IntegerVisibleFamily IntegerVisibleWidths

/-- All integer keys reached on a maximum-length execution in the input's
branch. An actual run may stop on an earlier key or short relation. -/
def visibleDenseKeys {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) : List (List ℕ) :=
  if hn : 32≤n then
    if hs : Small a then
      let p := make a hp (window_ok a hn hs)
      let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
      [PaddedDense.padded xs p.key.q]
    else (family a).map fun c => List.ofFn c.weight
  else []

theorem visible_dimensions {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (visibleDenseKeys a hp).length ≤ n+1 ∧
      ∀ xs∈visibleDenseKeys a hp, xs.length ≤ maxLen n ∧ xs.sum.size ≤ maxLen n := by
  unfold visibleDenseKeys
  split
  next hn =>
    split
    next hs =>
      let p := make a hp (window_ok a hn hs)
      let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
      obtain ⟨hl,hq,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ))
        p.key.positive p.key.fits
      have h := IntegerSmallResources.padded_dimensions n p.key.q xs (hl.trans p.len) hq red
      refine ⟨by simp,?_⟩
      intro l hl
      obtain rfl : l=PaddedDense.padded xs p.key.q := List.mem_singleton.mp hl
      exact ⟨h.1.trans (by unfold maxLen; omega),h.2⟩
    next =>
      refine ⟨by simpa using family_length a,?_⟩
      intro ws hw
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
      obtain ⟨cm,_⟩ := family_spec a c hc
      have cb := family_span_bits a hp c hc
      exact ⟨(List.length_ofFn.trans_le cm).trans (by unfold maxLen; omega),
        cb.trans (by unfold maxLen; omega)⟩
  next => simp

abbrev ScheduledTapes {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  (i : Fin (visibleDenseKeys a hp).length) →
    Fin (repetitions n ((visibleDenseKeys a hp).get i)) →
      Option (Arm n ((visibleDenseKeys a hp).get i))

/-- A stopped or skipped trial contributes zero, while every reached trial
charges its concrete setup, both query tapes and terminal comparison count. -/
noncomputable def scheduledOps {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (tapes : ScheduledTapes a hp) :=
  ∑ i, ∑ j, ((tapes i j).map armOps).getD 0

theorem all_dense_histories {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (tapes : ScheduledTapes a hp) :
    scheduledOps a hp tapes ≤ densePolynomial.eval n * 2^budgetBits n := by
  let A := armFactor n*2^budgetBits n
  let R := repeatFactor (maxLen n)
  obtain ⟨hnum,hdims⟩ := visible_dimensions a hp
  have each (i : Fin (visibleDenseKeys a hp).length) :
      (∑ j, ((tapes i j).map armOps).getD 0) ≤ R*A := by
    obtain ⟨hl,hb⟩ := hdims _ (List.get_mem _ _)
    let xs := (visibleDenseKeys a hp).get i
    calc
      _ ≤ ∑ _ : Fin (repetitions n xs), A := by
        apply Finset.sum_le_sum
        intro j _
        cases e : tapes i j with
        | none => exact Nat.zero_le _
        | some w => exact arm_bound w hl hb
      _ = repetitions n xs*A := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (reps_le n xs hl hb)
  calc
    _ ≤ ∑ _ : Fin (visibleDenseKeys a hp).length, R*A := Finset.sum_le_sum fun i _ => each i
    _ = (visibleDenseKeys a hp).length*(R*A) := by simp
    _ ≤ (n+1)*(R*A) := Nat.mul_le_mul_right _ hnum
    _ = _ := by rw [poly_eval]; dsimp only [R,A]; ac_rfl

end PESS.IntegerRunResources
