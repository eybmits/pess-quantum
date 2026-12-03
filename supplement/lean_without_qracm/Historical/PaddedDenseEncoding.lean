import Historical.ConcreteDenseSamples
import Historical.ResiduePadding

/-! Actual binary padding with the ordered integer weights q, 2q, ... . -/
namespace PESS.PaddedDense
open PivotAccess ResidueFamily PESSProof.Integer

def binaryWeights (q : ℕ) : ℕ → List ℕ
  | 0 => []
  | s+1 => q::binaryWeights (2*q) s

@[simp] theorem binaryWeights_length (q s : ℕ) : (binaryWeights q s).length=s := by
  induction s generalizing q <;> simp [binaryWeights, *]

def code : Mask → ℕ
  | [] => 0
  | b::bs => b.toNat+2*code bs

def digits : ℕ → ℕ → Mask
  | 0,_ => []
  | s+1,j => (decide (j%2=1))::digits s (j/2)

@[simp] theorem digits_length (s j : ℕ) : (digits s j).length=s := by
  induction s generalizing j <;> simp [digits, *]

theorem code_digits (s j : ℕ) (hj : j<2^s) : code (digits s j)=j := by
  induction s generalizing j with
  | zero => simp only [pow_zero] at hj; simp [digits,code]; omega
  | succ s ih =>
    rw [pow_succ] at hj
    simp only [digits,code,ih (j/2) (by omega)]
    by_cases h : j%2=1 <;> simp [h] <;> omega

theorem digits_code (x : Mask) : digits x.length (code x)=x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    have half : (1+2*code bs)/2=code bs := by omega
    cases b <;> simp [digits,code,ih,Nat.add_mul_mod_self_left,half]

theorem code_lt (x : Mask) : code x<2^x.length := by
  induction x with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [code,Bool.toNat_false,Bool.toNat_true,List.length_cons,pow_succ] <;> omega

theorem selected_binary (q s : ℕ) (x : Mask) (len : x.length=s) :
    selectedSum (binaryWeights q s) x=q*code x := by
  induction s generalizing q x with
  | zero => obtain rfl : x=[] := List.length_eq_zero_iff.mp len; simp [code,binaryWeights,selectedSum]
  | succ s ih =>
    cases x with
    | nil => simp at len
    | cons b bs =>
      have h := Nat.succ.inj len
      cases b <;> simp [binaryWeights,selectedSum,code,ih _ bs h] <;> ring

/-- The bit length of n is precisely the number of padding bits needed
to represent any integer between zero and n, inclusive. -/
def padded (ws : List ℕ) (q : ℕ) := ws++binaryWeights q ws.length.size

@[simp] theorem padded_length (ws : List ℕ) (q : ℕ) :
    (padded ws q).length=ws.length+ws.length.size := by simp [padded]

theorem padded_count (ws : List ℕ) (q : ℕ) :
    (inputs (padded ws q)).card ≤ 2*(ws.length+1)*2^ws.length := by
  rw [input_count,padded_length,pow_add,mul_comm]
  apply Nat.mul_le_mul_right
  cases h : ws.length with
  | zero => decide
  | succ n => exact (ConcretePrimes.ceiling (by omega : 0<n+1)).trans (by omega)

def originalPair (n : ℕ) (xy : Mask × Mask) : Mask × Mask := (xy.1.take n,xy.2.take n)

def originalSolution (ws : List ℕ) (q : ℕ) (ab : Mask × Mask) :=
  ab.1.length=ws.length ∧ ab.2.length=ws.length ∧ ab.1≠ab.2 ∧
    selectedSum ws ab.1%q=selectedSum ws ab.2%q

theorem project (ws : List ℕ) (q : ℕ) (hq : 0<q) (a b : Mask)
    (ha : a∈inputs (padded ws q)) (hb : b∈inputs (padded ws q)) (hne : a≠b)
    (eq : pivotKey (padded ws q) a=pivotKey (padded ws q) b) :
    originalSolution ws q (originalPair ws.length (a,b)) := by
  let n := ws.length
  let s := n.size
  have parts (x : Mask) (hx : x∈inputs (padded ws q)) :
      (x.take n).length=n ∧ (x.drop n).length=s ∧
      selectedSum (padded ws q) x=selectedSum ws (x.take n)+q*code (x.drop n) := by
    have len : x.length = n+s := (mem_inputs.mp hx).trans (padded_length ws q)
    have hl : (x.take n).length=n := by simp [List.length_take,len]
    have hr : (x.drop n).length=s := by simp [len]
    refine ⟨hl,hr,?_⟩
    have h := selected_append ws (binaryWeights q s) (x.take n) (x.drop n) hl
    rw [List.take_append_drop,selected_binary q s _ hr] at h
    exact h
  have A := parts a ha
  have B := parts b hb
  have eh : selectedSum ws (a.take n)+q*code (a.drop n)=selectedSum ws (b.take n)+q*code (b.drop n) :=
    A.2.2.symm.trans ((Int.ofNat_inj.mp eq).trans B.2.2)
  refine ⟨A.1,B.1,?_,?_⟩
  · intro same
    change a.take n=b.take n at same
    rw [same] at eh
    have ch := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel eh)
    have da := digits_code (a.drop n)
    rw [A.2.1,ch,←B.2.1,digits_code] at da
    apply hne
    calc a = a.take n++a.drop n := (List.take_append_drop ..).symm
         _ = b.take n++b.drop n := by rw [same,da]
         _ = b := List.take_append_drop ..
  · change selectedSum ws (a.take n)%q=selectedSum ws (b.take n)%q
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun j => j%q) eh

end PESS.PaddedDense
