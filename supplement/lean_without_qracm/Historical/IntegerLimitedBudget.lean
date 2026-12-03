import Historical.IntegerLimitedTrial
import Analysis.IntegerHeadlineBudget
import Mathlib.Algebra.Order.Floor.Div

/-! Use a quarter of the original dimension for ordinary storage in the
dense birthday arm. The draw count, buffer cutoff and threshold are
computed from observed key sizes. Bounds apply whether or not the key has
sufficient excess for success. -/
namespace PESS.IntegerLimitedBudget

open ConcreteDense IntegerLimitedTrial IntegerHeadlineBatches

def block (n m : ℕ) := min m (2*(n/4))
def radiusLimit (n m : ℕ) := block n m/9
def ratioFactor {R : Type*} [CommSemiring R] (n : R) := 64*(2*n+1)^2
def ratio (n : ℕ) := ratioFactor n * 2^((n+1)/2-n/4)

def threshold (n m : ℕ) :=
  max ((2^m)^2 ⌈/⌉ (ratio n^2 * 2^block n m)) ((2^m) ⌈/⌉ (ratio n))

theorem usable (n m : ℕ) :
    0<threshold n m ∧ (2^m)^2 ≤ ratio n^2*(2^block n m*threshold n m) ∧
    2^m ≤ ratio n*threshold n m := by
  have hv : 0<ratio n := by unfold ratio ratioFactor; positivity
  have two : 2^m ≤ ratio n*threshold n m := (ceilDiv_le_iff_le_mul hv).1 (le_max_right ..)
  have one : (2^m)^2 ≤ (ratio n^2*2^block n m)*threshold n m :=
    (ceilDiv_le_iff_le_mul (by positivity)).1 (le_max_left ..)
  refine ⟨?_,by simpa only [mul_assoc] using one,two⟩
  by_contra! h
  rw [show threshold n m=0 by omega,mul_zero] at two
  exact Nat.not_le_of_lt (by positivity) two

/-- The two structural inequalities used after dyadic reduction imply that
the visible threshold is a lower bound on the excess of this key. -/
theorem within_excess (n m F : ℕ)
    (first : (2^m)^2 ≤ 64^2*(2*n+1)^2*2^n*F)
    (second : (2^m)^2*(2^(n/4))^2 ≤ 64^2*(2*n+1)^4*2^n*F^2) :
    threshold n m ≤ F := by
  let S := 2^(n/4)
  let D := 2^((n+1)/2-n/4)
  let C := 2*n+1
  let V := ratio n
  have eq : V=64*C^2*D := rfl
  have full : 2^n ≤ (S*D)^2 := by
    dsimp [S,D]; rw [←pow_add,←pow_mul]; apply Nat.pow_le_pow_right (by decide); omega
  have vp : 0<V := by rw [eq]; dsimp [C,D]; positivity
  have good : 2^m ≤ V*F := by
    have sqBound : (2^m*S)^2 ≤ (V*F*S)^2 := calc
      _ = (2^m)^2*S^2 := mul_pow ..
      _ ≤ 64^2*C^4*2^n*F^2 := second
      _ ≤ 64^2*C^4*(S*D)^2*F^2 := by gcongr
      _ = _ := by rw [eq]; ring
    exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp sqBound)
      (by dsimp [S]; positivity)
  apply max_le
  · apply (ceilDiv_le_iff_le_mul (show 0<V^2*2^block n m by positivity)).2
    by_cases short : m≤2*(n/4)
    · rw [block,min_eq_left short]
      have v2 : V≤V^2 := by nlinarith only [Nat.mul_le_mul_left V vp]
      calc
        _ = (2^m)*(2^m) := sq _
        _ ≤ (2^m)*(V*F) := Nat.mul_le_mul_left _ good
        _ ≤ (2^m)*(V^2*F) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v2)
        _ = _ := by ring
    · rw [block,min_eq_right (by omega),Nat.mul_comm 2 (n/4),pow_mul]
      have co : C^2 ≤ C^4 := Nat.pow_le_pow_right (by dsimp [C]; omega) (by decide)
      calc
        _ ≤ 64^2*C^2*2^n*F := first
        _ ≤ 64^2*C^4*(S*D)^2*F := by gcongr
        _ = _ := by change _=V^2*S^2*F; rw [eq]; ring
  · exact (ceilDiv_le_iff_le_mul vp).2 good

def draws (n m bits : ℕ) := samples m bits (radiusLimit n m) (block n m) (threshold n m)
def records (n m bits : ℕ) := storage m bits (block n m) (draws n m bits) (radiusLimit n m)

/-- This factor is a polynomial in n and in the two visible key sizes. -/
def coefficient (n m bits : ℕ) :=
  80*(32000*(width m bits)^2*bucketCap m bits)*(m+1)*ratioFactor n

private theorem draw_bound (n m bits : ℕ) :
    draws n m bits ≤ coefficient n m bits * 2^((n+1)/2-n/4) * 2^radiusLimit n m + 1 := by
  obtain ⟨pos,first,second⟩ := usable n m
  apply (dense_draw_budget m bits (radiusLimit n m) (block n m) (threshold n m) (ratio n) pos first second).trans
  unfold addressLoss ratio coefficient
  ring_nf
  rfl

/-- The actual number of raw rank draws per tape has exponent 11/36;
the simultaneous valid-record buffer has exponent 1/4. -/
theorem resources (n m bits : ℕ) :
    draws n m bits ≤ (4*coefficient n m bits+1)*2^(11*n/36) ∧
    records n m bits ≤ (inverse m bits (block n m)*(4*coefficient n m bits+2))*2^(n/4) := by
  let k := draws n m bits
  let c := coefficient n m bits
  let D := radiusLimit n m
  let b := (n+1)/2-n/4
  have t : k ≤ c * 2^b * 2^D + 1 := draw_bound n m bits
  have hb : b ≤ n/4+2 := by dsimp [b]; omega
  have hD : D+b ≤ 11*n/36+2 := by
    have h : block n m≤2*(n/4) := min_le_right .. 
    dsimp [D,radiusLimit,b]; omega
  have pow (a v : ℕ) (hv : a≤v+2) : (2:ℕ)^a ≤ 4*2^v := by
    exact (Nat.pow_le_pow_right (by decide) hv).trans_eq (by rw [pow_add]; ring)
  have e : 2^b * 2^D ≤ 4*2^(11*n/36) := by
    rw [←pow_add,Nat.add_comm b]; exact pow _ _ hD
  have dpos : 1≤2^D := Nat.one_le_pow _ _ (by decide)
  have sum : k/2^D ≤ c*2^b+1 := by
    apply Nat.div_le_of_le_mul
    apply t.trans
    nlinarith only [dpos]
  constructor
  · have one : 1≤2^(11*n/36) := Nat.one_le_pow _ _ (by decide)
    change k≤(4*c+1)*2^(11*n/36)
    nlinarith only [t,Nat.mul_le_mul_left c e,one]
  · unfold records storage
    change inverse m bits (block n m)*(k/2^D+1) ≤ (inverse m bits (block n m)*(4*c+2))*2^(n/4)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have S : 1 ≤ (2:ℕ)^(n/4) := Nat.one_le_pow _ _ (by decide)
    nlinarith only [sum,Nat.mul_le_mul_left c (pow _ _ hb),S]

/-- The finite caps from `resources` apply to this literal bounded-buffer
trial on the key. A suitable integer deficit is only a success hypothesis. -/
theorem key (n : ℕ) (weights : List ℕ)
    (tested : ∀ i : Fin (block n weights.length+1),
      PESSProof.Dictionary.balancedTest (weights.take i.val) (IntegerHeadlineBudget.radius i.val)=none)
    (enough : threshold n weights.length ≤ (ResidueFamily.inputs weights).card -
      ((ResidueFamily.inputs weights).image (PivotAccess.pivotKey weights)).card) :
    let m := weights.length
    let h := block n m
    let d := fun i : Fin (h+1) => IntegerHeadlineBudget.radius i.val
    ∃ valid : ∀ i,d i ≤ (weights.take i.val).length,
      let B := Plans weights h (radiusLimit n m) d valid tested
      let k := draws n m weights.sum.size
      let cap := records n m weights.sum.size
      let law := PaperBirthday.mixedTrial (fun i => (B i).History k) (PrimeHash.uniformLaw (Fin (h+1)))
        (fun i => (B i).trialLaw k)
      1/(2*(inverse m weights.sum.size h:ℝ)) ≤ law.mass (fun tag =>
        (IntegerLimitedBatch.capped (B tag.1) cap k (PivotAccess.pivotKey weights) tag.2).isSome) ∧
      k ≤ (4*coefficient n m weights.sum.size+1)*2^(11*n/36) ∧
      cap ≤ (inverse m weights.sum.size h*(4*coefficient n m weights.sum.size+2))*2^(n/4) := by
  let m := weights.length
  let h := block n m
  let d := fun i : Fin (h+1) => IntegerHeadlineBudget.radius i.val
  have within : h≤m := min_le_left ..
  have valid (i : Fin (h+1)) : d i ≤ (weights.take i.val).length := by
    have r := (IntegerHeadlineBudget.radius_bounds i.val).1
    rw [List.length_take,min_eq_left (by change i.val≤m; omega)]
    dsimp only [d]; omega
  have rad (i : Fin (h+1)) : d i≤radiusLimit n m := by
    have r := (IntegerHeadlineBudget.radius_bounds i.val).1
    change IntegerHeadlineBudget.radius i.val ≤ h/9; omega
  exact ⟨valid,capped_success weights h (radiusLimit n m) (threshold n m) within d valid rad tested
    (usable n m).1 enough, resources n m weights.sum.size⟩

end PESS.IntegerLimitedBudget
