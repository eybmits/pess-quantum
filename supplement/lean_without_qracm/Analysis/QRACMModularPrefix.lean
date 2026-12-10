import Historical.ModularPrefixWork

/-! Reducing a signed input into the two balanced QRACM halves, and
converting its two measured mask lists back to original input indices. -/
namespace PESS.QRACMModularPrefix
open PaperModular ModularOriginalMasks ModularPrefixWork
noncomputable section

def prepare {n : ℕ} (q : ℕ) (a : Fin n → ℤ) :=
  let w := width q
  let m := w.1
  let r := prefixRun q m a
  let xs := copy r (List.finRange m)
  let cut := splitWords xs.1 (m/2)
  (cut.1,w.2+r.scalarOps+xs.2+cut.2+8*(m+1)^2+10)

theorem prepare_spec {n : ℕ} (q : ℕ) (a : Fin n → ℤ) :
    let m:=prefixLength q
    let xs:=words q a
    (prepare q a).1=(xs.take (m/2),xs.drop (m/2)) ∧ (prepare q a).2≤5*m+1+32*(m+1)^2 := by
  intro m xs
  let r:=prefixRun q m a
  have E : (copy r (List.finRange m)).1=xs := by dsimp only [xs]; rw [(copy_spec ..).1,words,List.ofFn_eq_map]
  have C := (copy_spec r (List.finRange m)).2
  rw [List.length_finRange] at C
  have S := split_spec xs (m/2)
  have w := width_spec q
  have L : xs.length=m := words_length q a
  have counts : r.scalarOps = 5*m+1 := by unfold r prefixRun; rw [reduce_ops]; omega
  dsimp only [prepare]
  rw [w.1,w.2]
  change (splitWords (copy r (List.finRange m)).1 (m/2)).1=_ ∧
    4*q.log2+2+r.scalarOps+(copy r (List.finRange m)).2+(splitWords (copy r (List.finRange m)).1 (m/2)).2+
      8*(m+1)^2+10≤_
  rw [E,S.1,C,counts]
  have cap := S.2
  rw [L] at cap
  have lm : q.log2+1=m := rfl
  constructor
  · rfl
  · nlinarith only [cap,lm,Nat.zero_le (m*m),Nat.zero_le m]

def unpack {m n : ℕ} (hm : m≤n) (x y : List Bool) :=
  let a := decode hm x
  let b := decode hm y
  ((a.1,b.1),a.2+b.2+2*(m+1)^2+1)

theorem unpack_spec {m n : ℕ} (hm : m≤n) (x y : List Bool) :
    (unpack hm x y).1=(indexSet hm x,indexSet hm y) ∧ (unpack hm x y).2≤
      2*((2*m+8)*m+1)+2*(m+1)^2+1 := by
  have a:=decode_cost hm x; have b:=decode_cost hm y
  constructor
  · simp only [unpack,decode_value]
  · unfold unpack; dsimp only; omega
end
end PESS.QRACMModularPrefix
