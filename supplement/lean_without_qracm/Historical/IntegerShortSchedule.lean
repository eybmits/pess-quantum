import Historical.IntegerShortWork
import Analysis.IntegerVisibleWidths

/-! Aggregate the deterministic preliminary short tests at every attempted
prefix length and every generated integer key, allowing every test to run. -/
namespace PESS.IntegerShortWork
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerVisibleFamily IntegerVisibleWidths IntegerStructure

def scanTests (n : ℕ) (ws : List ℕ) :=
  ((List.finRange (block n ws.length+1)).map fun i =>
    (test (ws.take i.val) (radius i.val)).2).sum

def allTests {n : ℕ} (a : Fin n → ℕ) :=
  ((family a).map fun c => scanTests n (List.ofFn c.weight)).sum

private theorem list_bound {A : Type} (ls : List A) (f : A → ℕ) (C : ℕ)
    (bound : ∀ x∈ls, f x≤C) : (ls.map f).sum ≤ ls.length*C := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x (by simp)
    have ht := ih (fun y hy => bound y (by simp [hy]))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm C] using Nat.add_le_add hx ht

def prefixFactor (m bits : ℕ) :=
  (m+1)*(4*(7*m+bits+18)+8*m+17)+m+3

private theorem prefix_mono (a b c d : ℕ) (h₁ : a≤b) (h₂ : c≤d) :
    prefixFactor a c ≤ prefixFactor b d := by dsimp only [prefixFactor]; gcongr

theorem scan_work (n : ℕ) (ws : List ℕ) :
    scanTests n ws ≤ (ws.length+1)*prefixFactor ws.length ws.sum.size*2^budgetBits n := by
  let h := block n ws.length
  have h₁ : h ≤ ws.length := min_le_left ..
  have h₂ : h ≤ 2*budgetBits n := min_le_right ..
  have test_bound (i : Fin (h+1)) :
      (test (ws.take i.val) (radius i.val)).2 ≤ prefixFactor ws.length ws.sum.size*2^budgetBits n := by
    have hi : i.val ≤ h := by omega
    have len : (ws.take i.val).length=i.val := by simp [List.length_take,min_eq_left (hi.trans h₁)]
    have hsum : (ws.take i.val).sum ≤ ws.sum := by
      have hh : (ws.take i.val ++ ws.drop i.val).sum = (ws.take i.val).sum+(ws.drop i.val).sum := List.sum_append
      rw [List.take_append_drop] at hh
      omega
    have hbits : (ws.take i.val).sum.size ≤ ws.sum.size := Nat.size_le_size hsum
    have K := test_work n (ws.take i.val) (by rw [len]; exact hi.trans h₂)
    rw [len] at K
    apply K.trans
    dsimp only [prefixFactor]
    gcongr <;> omega
  apply (list_bound _ _ _ fun i _ => test_bound i).trans
  simp only [List.length_finRange]
  change (h+1)*_ ≤ _
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem all_tests_work {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) :
    allTests a ≤ (n+1)*((n+2)*prefixFactor (n+1) (2*n))*2^budgetBits n := by
  let K := (n+2)*prefixFactor (n+1) (2*n)*2^budgetBits n
  have per (c : Candidate n) (hc : c∈family a) : scanTests n (List.ofFn c.weight) ≤ K := by
    apply (scan_work ..).trans
    have m := (family_spec a c hc).1
    have bits := family_span_bits a promise c hc
    dsimp only [K]
    simp only [List.length_ofFn]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (prefix_mono _ _ _ _ m bits))
  apply (list_bound _ _ K per).trans
  apply (Nat.mul_le_mul_right K (family_length a)).trans
  exact le_of_eq (by dsimp only [K]; ac_rfl)

end PESS.IntegerShortWork
