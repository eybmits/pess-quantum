import Analysis.QRACMFarRun
import Historical.IntegerHeadlinePrimary

/-! Literal terminal verification of a proposed original-index answer.
Each indexed membership query scans at most the original input length. -/
namespace PESS.QRACMFarOriginalCheck

open QRACMFarRun IntegerStructure IntegerHeadlinePrimary
open PESSProof.Integer

variable {n : ℕ} (a : Fin n → ℕ)

private def mask (x : Finset (Fin n)) : List Bool :=
  List.ofFn fun i => decide (i∈x)

private theorem mask_injective : Function.Injective (mask (n:=n)) := by
  intro x y he
  ext i
  have e := congrArg (fun l : List Bool => l[i.val]?) he
  simpa [mask,List.getElem?_ofFn,i.isLt] using e

private theorem mask_value {m : ℕ} (w : Fin m → ℕ) (f : Fin m → Bool) :
    selectedSum (List.ofFn w) (List.ofFn f)=∑ i, if f i then w i else 0 := by
  induction m with
  | zero => simp [selectedSum]
  | succ m ih => rw [List.ofFn_succ,List.ofFn_succ,selectedSum,ih,Fin.sum_univ_succ]

private theorem key_value (x : Finset (Fin n)) :
    (sumKey (List.ofFn a) (mask x)).1=value a x := by
  rw [sumKey_value,mask,mask_value]
  simp [value]

/-- Check distinct masks and their two exact subset sums. The allowance
for producing the dense masks includes the input vector read and scan
of each subset for every coordinate. -/
def terminal : Option (Answer n) → Option (Answer n) × ℕ
  | none => (none,1)
  | some (x,y) =>
    let xs := mask x
    let ys := mask y
    let s := sumKey (List.ofFn a) xs
    let t := sumKey (List.ofFn a) ys
    let eq := equalBits xs ys
    (if !eq.1 && decide (s.1=t.1) then some (x,y) else none,
      2*n*(n+2)+n+s.2+t.2+eq.2+4)

theorem terminal_value (xy : Answer n) :
    (terminal a (some xy)).1=(if xy.1≠xy.2 ∧ value a xy.1=value a xy.2 then some xy else none) := by
  rcases xy with ⟨x,y⟩
  have e : mask x=mask y ↔ x=y := ⟨fun h => mask_injective h,congrArg mask⟩
  simp [terminal,key_value,equalBits_value,e]

theorem terminal_work (answer : Option (Answer n)) :
    (terminal a answer).2≤8*(n+1)^2 := by
  cases answer with
  | none =>
    change 1≤8*(n+1)^2
    have h : 0<(n+1)^2 := by positivity
    omega
  | some xy =>
    rcases xy with ⟨x,y⟩
    have sx : (sumKey (List.ofFn a) (mask x)).2≤n+1 := by simpa using sumKey_work (List.ofFn a) (mask x)
    have sy : (sumKey (List.ofFn a) (mask y)).2≤n+1 := by simpa using sumKey_work (List.ofFn a) (mask y)
    have ex : (equalBits (mask x) (mask y)).2≤n+1 := by simpa [mask] using equalBits_work (mask x) (mask y)
    dsimp only [terminal]
    nlinarith

end PESS.QRACMFarOriginalCheck
