import Analysis.RandomOriginal
import Mathlib.Data.Nat.Find

/-! The auxiliary digit alphabet and the cost of removing the conditioning
are derived from the original cutoff U and the two actual prime sizes. -/
namespace PESSAnalysis.RandomOriginal
private theorem separate {p a d : ℕ} (hp : 4<p) (lo : 0<d) (hi : d≤4)
    (ha : p∣a) (hb : p∣a+d) : False := by
  have h : p∣d := (Nat.dvd_add_iff_right ha).mpr hb
  have := Nat.le_of_dvd lo h
  omega

private theorem three (p q a : ℕ) (hp : 4<p) (hq : 4<q) :
    (¬p∣a ∧ ¬q∣a) ∨ (¬p∣a+2 ∧ ¬q∣a+2) ∨ (¬p∣a+4 ∧ ¬q∣a+4) := by
  have triples (k : ℕ) (hk : 4<k) :
      ¬(k∣a ∧ k∣a+2) ∧ ¬(k∣a ∧ k∣a+4) ∧ ¬(k∣a+2 ∧ k∣a+4) := by
    refine ⟨fun h => separate hk (by decide : 0<2) (by decide) h.1 h.2,
      fun h => separate hk (by decide : 0<4) (by decide) h.1 h.2,
      fun h => separate hk (by decide : 0<2) (by decide) h.1 ?_⟩
    simpa only [Nat.add_assoc] using h.2
  have P := triples p hp
  have Q := triples q hq
  tauto

def rho (p q U : ℕ) := Nat.findGreatest (fun k => (2*(p*q)).Coprime k) (U/(p*q))

theorem rho_bounds {p q U : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 4<p) (hq : 4<q)
    (enough : 6 ≤ U/(p*q)) :
    let r := rho p q U
    0<r ∧ (2*(p*q)).Coprime r ∧ p*q*r≤U ∧ U-p*q*r < 6*(p*q) := by
  let N := U/(p*q)
  let a := 2*((N-5)/2)+1
  have coprimeTriple (s : ℕ) (odd : Odd s) (lo : ¬p∣s) (hi : ¬q∣s) : (2*(p*q)).Coprime s :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr odd,
      Nat.coprime_mul_iff_left.mpr ⟨pp.coprime_iff_not_dvd.mpr lo,pq.coprime_iff_not_dvd.mpr hi⟩⟩
  have near : ∃ j, 0<j ∧ j≤N ∧ N<j+6 ∧ (2*(p*q)).Coprime j := by
    change 6 ≤ N at enough
    rcases three p q a hp hq with v|v|v
    · exact ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,by dsimp [a]; omega,
        coprimeTriple a ⟨(N-5)/2,rfl⟩ v.1 v.2⟩
    · exact ⟨a+2,by omega,by dsimp [a]; omega,by dsimp [a]; omega,
        coprimeTriple (a+2) ⟨(N-5)/2+1,by dsimp only [a]; omega⟩ v.1 v.2⟩
    · exact ⟨a+4,by omega,by dsimp [a]; omega,by dsimp [a]; omega,
        coprimeTriple (a+4) ⟨(N-5)/2+2,by dsimp only [a]; omega⟩ v.1 v.2⟩
  obtain ⟨j,jp,jl,jh,jc⟩ := near
  let r := rho p q U
  have hl : j≤r := Nat.le_findGreatest jl jc
  have hu : r≤N := Nat.findGreatest_le _
  have fit : p*q*r ≤ U := (Nat.mul_le_mul_left (p*q) hu).trans (Nat.mul_div_le ..)
  have lt := Nat.lt_mul_div_succ U (Nat.mul_pos pp.pos pq.pos)
  change U < p*q*(N+1) at lt
  have jump := Nat.mul_le_mul_left (p*q) (show N+1 ≤ r+6 by omega)
  rw [Nat.mul_add] at jump
  exact ⟨jp.trans_le hl,Nat.findGreatest_spec jl jc,fit,by nlinarith only [lt,jump,fit,Nat.sub_add_cancel fit]⟩

theorem original_cutoff {I : Type*} [Fintype I] {p q U : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hp : 4<p) (hq : 4<q) (enough : 6 ≤ U/(p*q)) :
    let r := rho p q U
    (1:ℚ)-6*Fintype.card I*(p*q:ℕ)/U ≤ probability (I:=I) U (within (K:=p*q*r)) := by
  obtain ⟨hr,_,le,lt⟩ := rho_bounds pp pq hp hq enough
  let K := p*q*rho p q U
  have hK : 0<K := Nat.mul_pos (Nat.mul_pos pp.pos pq.pos) hr
  have hu : (0:ℚ)<U := by exact_mod_cast hK.trans_le le
  have H := transfer (I:=I) (K:=K) le hK (within (K:=K)) 1 (by decide) (by
    have e : (fun y : I → Fin K => within (K:=K) (includeSample le y))=fun _ => True := by
      funext y; exact propext ⟨fun _ => trivial,fun _ i => (y i).isLt⟩
    rw [e,certain K hK])
  rw [mul_one] at H
  apply le_trans _ H
  have hl : ((U-K:ℕ):ℚ) ≤ 6*(p*q:ℕ) := by exact_mod_cast lt.le
  have m := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Fintype.card I) : (0:ℚ) ≤ _)
  have d := div_le_div_of_nonneg_right m hu.le
  exact sub_le_sub_left (by simpa only [mul_left_comm,mul_assoc] using d) 1
end PESSAnalysis.RandomOriginal
