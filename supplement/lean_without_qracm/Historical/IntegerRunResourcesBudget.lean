import Historical.IntegerRunResourcesDecoder
import Analysis.IntegerHeadlineBudget
import Historical.ConcreteDictionary

/-! The operation counters of the prepared pivot rows and the two suffix tables
at the integer solver's chosen radius. These bounds are uniform over prime and
label draws satisfying the stated size constraints. -/
namespace PESS.IntegerRunResources

open IntegerHeadlineBudget CorrectionAccess CorrectionRank PivotAccess
open scoped BigOperators
set_option exponentiation.threshold 1024

private theorem pivot_bounds (n : ℕ) (ws : List ℕ) (w : ℕ)
    (within : ws.length ≤ 2*budgetBits n) :
    let h := ws.length
    let cap := pivotCap h (radius h) w
    cap ≤ (8*w*2^810*(h+1)^2)*2^budgetBits n ∧ cap.log2 ≤ 3+w.size+h := by
  let h := ws.length
  let R := h.choose (radius h)
  let S := 2^budgetBits n
  have D := integer_headline_parameters n ws 0 within
  have room := (radius_bounds h).1
  have hr : 0<R := Nat.choose_pos (by omega)
  have large : 2^h ≤ 2^810*(h+1)^2*S*R := D.2.2.1
  have wsmall := (Nat.lt_size_self w).le
  have bound : 8*w*2^h ≤ 2^(3+w.size+h) := by
    rw [pow_add,pow_add]; apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left 8 wsmall
  constructor
  · dsimp only [pivotCap]
    apply Nat.div_le_of_le_mul
    calc
      8*w*2^ws.length ≤ 8*w*(2^810*(h+1)^2*S*R) := Nat.mul_le_mul_left (8*w) large
      _ = _ := by change _ = R*((8*w*2^810*(h+1)^2)*S); ring
  · have hb := (Nat.div_le_self (8*w*2^h) R).trans bound
    exact_mod_cast (show (pivotCap h (radius h) w).log2 ≤ 3+w.size+h by
      rw [← show (2^(3+w.size+h)).log2 = 3+w.size+h from Nat.log2_two_pow]
      simpa only [R,pivotCap,Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hb)

/-- Each charged preparation operation belongs to the actual automaton or row
constructor. The coefficient of the single exponential is polynomial in the
input parameters, the multiplicity bound, and the number of sampled labels. -/
theorem setup_work (n : ℕ) (ws os : List ℕ) (p r w : ℕ) (hp : 0<p)
    [NeZero (modulus ws p)] [NeZero (modulus [] p)] {t : ℕ} (tape : Fin t → Fin p)
    (within : ws.length ≤ 2*budgetBits n)
    (primeBound : p ≤ 2*ws.length.choose (radius ws.length)) :
    let h := ws.length
    let l := 2*h+os.length
    let d := radius h
    let cap := pivotCap h d w
    let M := 8*w*2^810*(h+1)^2
    let F := 4*h+2*ws.sum.size+r.size+5*(3+w.size+h+1)+18
    let S := 2^budgetBits n
    (rows (digits [] ws p)).2 + (rows (digits ws os p)).2 +
      (∑ i, countedEnumerate (pivotBins ws p (tape i)) cap) +
      (∑ i, (prepareRow ws r (masksAt ws p cap (tape i))).2) ≤
        ((28*h+8+h)+(28*l*(h+1)+8*(h+1)+l) +
          t*M*(7*h+3)+t*(F*M+h+ws.sum.size+3))*S := by
  let h := ws.length
  let l := 2*h+os.length
  let d := radius h
  let cap := pivotCap h d w
  let M := 8*w*2^810*(h+1)^2
  let F := 4*h+2*ws.sum.size+r.size+5*(3+w.size+h+1)+18
  let S := 2^budgetBits n
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have hpmax : p ≤ 2*S := primeBound.trans
    (Nat.mul_le_mul_left 2 (integer_headline_parameters n ws 0 within).2.1)
  obtain ⟨hc,hl⟩ := pivot_bounds n ws w within
  have hcap : cap ≤ M*S := hc
  have hfac : rowFactor h ws.sum.size r cap ≤ F := by
    unfold rowFactor F; dsimp only [h,cap,d] at *; omega
  have h0 := Nat.mul_le_mul_left (14*h) hpmax
  have h1 := Nat.mul_le_mul_left 4 hpmax
  have h2 := Nat.mul_le_mul_left (14*l*(h+1)) hpmax
  have h3 := Nat.mul_le_mul_left (4*(h+1)) hpmax
  have h4 := Nat.mul_le_mul_left (t*(7*h+3)) hcap
  have h5 := Nat.mul_le_mul_left t (Nat.mul_le_mul hfac hcap)
  have h6 : h ≤ h*S := by simpa using Nat.mul_le_mul_left h hs
  have h7 : l ≤ l*S := by simpa using Nat.mul_le_mul_left l hs
  have h8 : t*(h+ws.sum.size+3) ≤ (t*(h+ws.sum.size+3))*S := by
    simpa using Nat.mul_le_mul_left (t*(h+ws.sum.size+3)) hs
  apply (Nat.add_le_add (compiled_and_enumerated ws os p d w tape)
    (rows_work ws p r d w hp tape)).trans
  change (14*h*p+4*p+h)+(14*l*((h+1)*p)+4*((h+1)*p)+l)+t*cap*(7*h+3)+
      t*(rowFactor h ws.sum.size r cap*cap+h+ws.sum.size+3) ≤
    ((28*h+8+h)+(28*l*(h+1)+8*(h+1)+l)+t*M*(7*h+3)+t*(F*M+h+ws.sum.size+3))*S
  nlinarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]

theorem setup_stored (n : ℕ) (ws : List ℕ) (p r w : ℕ) (hp : 0<p)
    [NeZero (modulus [] p)] {t : ℕ} (tape : Fin t → Fin p)
    (within : ws.length ≤ 2*budgetBits n) :
    let h := ws.length
    let cap := pivotCap h (radius h) w
    let M := 8*w*2^810*(h+1)^2
    (∑ i, storedWords h (prepareRow ws r (masksAt ws p cap (tape i))).1) ≤
      t*((ws.sum.size+r.size+h+5)*M+2*h+8)*2^budgetBits n := by
  have hcap := (pivot_bounds n ws w within).1
  have hs : 1 ≤ 2^budgetBits n := Nat.one_le_pow _ _ (by decide)
  have rest := Nat.mul_le_mul_left (t*(2*ws.length+8)) hs
  have body := Nat.mul_le_mul_left (t*(ws.sum.size+r.size+ws.length+5)) hcap
  apply (rows_stored ws p r (radius ws.length) w hp tape).trans
  nlinarith only [body,rest]

end PESS.IntegerRunResources
