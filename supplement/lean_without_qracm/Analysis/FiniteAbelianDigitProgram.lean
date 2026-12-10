import Analysis.FiniteAbelianArithmeticWidth
import Analysis.FiniteAbelianUniform

/-! Extract every digit from one binary mixed-radix rank by literal
quotient and remainder instructions. Repeated and invalid padded ranks
use the same straight-line program. -/
namespace PESS.FiniteAbelianDigitProgram
open scoped BigOperators
open RawProgram RawWordLowering NumericSafeTrace FiniteAbelianUniform FiniteAbelianCoefficients
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)]

def place (i : Fin k) := (List.ofFn (fun j : Fin i.val => q (Fin.castLE i.is_lt.le j))).prod
def digit (j : ℕ) (i : Fin k) := j/place q i%q i

theorem digits_val (j : Fin (∏ i,q i)) (i : Fin k) :
    (digits q j i).val = digit q j.val i := by
  have H (t : ℕ) [NeZero t] (x : Fin t) : (ZMod.finEquiv t x).val = x.val := by cases t with
    | zero => exact Fin.elim0 x
    | succ t => rfl
  change (ZMod.finEquiv (q i) (finPiFinEquiv.symm j i)).val = _
  rw [H,digit,place,List.prod_ofFn]
  rfl

def one {n : ℕ} (index : Fin n) (i : Fin k) : Build n Fin :=
  ⟨n+4,.step (.const (place q i)) (.step (.divide index.castSucc (Fin.last n))
    (.step (.const (q i)) (.step (.remainder (Fin.castSucc (Fin.last (n+1))) (Fin.last (n+2))) (.done _)))),
   Fin.last (n+3)⟩

omit [∀ i,NeZero (q i)] in
theorem one_correct {n : ℕ} (index : Fin n) (i : Fin k) (v : Fin n → ℤ) (j : ℕ) (hj : v index=j) :
    (one q index i).code.eval v (one q index i).result = digit q j i := by
  simp [one,Program.eval,Op.eval,digit,hj]

noncomputable def rangeBits (R : ℕ) := R.size+(∏ i,q i).size+2

private theorem place_le (i : Fin k) : place q i ≤ ∏ i,q i := by
  rw [place,List.prod_ofFn,MixedRadix.prefix_product]
  apply Nat.le_of_dvd (Finset.prod_pos fun i _ => NeZero.pos (q i))
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..)

theorem one_safe {n w : ℕ} (index : Fin n) (i : Fin k) (v : Fin n → ℤ)
    (j R : ℕ) (hj : v index=j) (hjR : j<R) (hw : rangeBits q R ≤ w) :
    SafeTrace w (one q index i).code v := by
  have jp : j≤2^R.size := hjR.le.trans (Nat.lt_size_self R).le
  have jfit := fits_of_natAbs_le_pow (w:=w) (b:=R.size) (by unfold rangeBits at hw; omega)
    (show (j:ℤ).natAbs≤2^R.size by simpa using jp)
  have dp : j/place q i ≤ 2^R.size := (Nat.div_le_self ..).trans jp
  have dfit := fits_of_natAbs_le_pow (w:=w) (b:=R.size) (by unfold rangeBits at hw; omega)
    (show (Int.ofNat (j/place q i)).natAbs≤2^R.size from dp)
  let Q := ∏ i,q i
  have bound : ((Q:ℕ):ℤ)<(2:ℤ)^w := by
    exact_mod_cast (Nat.lt_size_self Q).trans_le (Nat.pow_le_pow_right (by decide)
      (by dsimp [Q]; unfold rangeBits at hw; omega) : 2^Q.size≤2^w)
  have pq : ((place q i:ℕ):ℤ)<(2:ℤ)^w := (show ((place q i:ℕ):ℤ)≤Q by exact_mod_cast place_le q i).trans_lt bound
  have qi : q i≤Q := Nat.le_of_dvd (Finset.prod_pos fun j _ => NeZero.pos (q j)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have qt : (q i:ℤ)<(2:ℤ)^w := (show (q i:ℤ)≤Q by exact_mod_cast qi).trans_lt bound
  have pp : (0:ℤ)<place q i := by rw [place,List.prod_ofFn]; exact_mod_cast Finset.prod_pos (fun (j : Fin i.val) _ => NeZero.pos (q (Fin.castLE i.is_lt.le j)))
  have qp : (0:ℤ)<q i := by exact_mod_cast NeZero.pos (q i)
  have dfit' : SignedWord.Fits w ((j:ℤ)/(place q i:ℤ)) := by exact_mod_cast dfit
  simp only [one,SafeTrace,OpSafe,Op.eval,extend_last,extend_old,hj,true_and,and_true]
  exact ⟨⟨jfit,pp,pq⟩,dfit',qp,qt⟩

abbrev Indices (k n : ℕ) := Fin k → Fin n

def collect : List (Fin k) → {n : ℕ} → Fin n → Indices k n → Build n (Indices k)
  | [],_,_,old => .pure old
  | i::is,_,index,old =>
    let z := one q index i
    z.append (collect is (Fin.castLE z.code.le index)
      (fun j => if j=i then z.result else Fin.castLE z.code.le (old j)))

omit [∀ i,NeZero (q i)] in
theorem collect_correct (is : List (Fin k)) {n : ℕ} (index : Fin n) (old : Indices k n) (v : Fin n → ℤ)
    (j : ℕ) (hj : v index=j) (i : Fin k) :
    let b := collect q is index old
    b.code.eval v (b.result i) = if i∈is then (digit q j i:ℤ) else v (old i) := by
  induction is generalizing n with
  | nil => simp [collect,Build.pure,Program.eval]
  | cons t ts ih =>
    let z := one q index t
    let ids := fun m => if m=t then z.result else Fin.castLE z.code.le (old m)
    have h := ih (Fin.castLE z.code.le index) ids (z.code.eval v) ((z.code.eval_prefix ..).trans hj)
    let tail := collect q ts (Fin.castLE z.code.le index) ids
    change tail.code.eval (z.code.eval v) (tail.result i) = _
    apply h.trans
    by_cases hit : i∈ts <;> by_cases he : i=t <;>
      simp [hit,he,ids,z,one_correct q index t v j hj,Program.eval_prefix]

theorem collect_safe (is : List (Fin k)) {n w : ℕ} (index : Fin n) (old : Indices k n) (v : Fin n → ℤ)
    (j R : ℕ) (hj : v index=j) (hjR : j<R) (hw : rangeBits q R ≤ w) :
    SafeTrace w (collect q is index old).code v := by
  induction is generalizing n with
  | nil => trivial
  | cons i is ih =>
    let z := one q index i
    simp only [collect,Build.append,safe_append]
    exact ⟨one_safe q index i v j R hj hjR hw,ih _ _ (z.code.eval v) ((z.code.eval_prefix ..).trans hj)⟩

omit [∀ i,NeZero (q i)] in
theorem collect_steps (is : List (Fin k)) {n : ℕ} (index : Fin n) (old : Indices k n) :
    (collect q is index old).code.steps=4*is.length := by
  induction is generalizing n with
  | nil => rfl
  | cons i is ih => simp only [collect,Build.append,Program.steps_append,ih,List.length_cons]
                    change 4 + 4*is.length = 4*(is.length+1)
                    omega

end PESS.FiniteAbelianDigitProgram
