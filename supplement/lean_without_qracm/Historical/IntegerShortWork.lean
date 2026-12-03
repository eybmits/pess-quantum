import Historical.IntegerShortJoin
import Analysis.IntegerHeadlineThreshold

/-! Charged refinement of the balanced short-relation test. The two trie joins
return the same first witnesses as the tree-map joins. Candidate generation
also charges its recursive calls, list maps and concatenations. -/
namespace PESS.IntegerShortWork
open PESSProof.Dictionary IntegerHeadlineBudget IntegerHeadlineThreshold

/-- Charge four cell operations per output word at each recursion level for
the sign cons, map, concatenation and length traversal. -/
def gen : ℕ → ℕ → List Word × ℕ
  | 0, _ => ([[]],1)
  | n+1, 0 =>
    let a := gen n 0
    let out := a.1.map (Sign.zero :: ·)
    (out,a.2+4*out.length)
  | n+1, d+1 =>
    let a := gen n (d+1)
    let b := gen n d
    let out := a.1.map (Sign.zero :: ·) ++ b.1.map (Sign.minus :: ·) ++ b.1.map (Sign.plus :: ·)
    (out,a.2+2*b.2+4*out.length)

theorem gen_value (n d : ℕ) : (gen n d).1 = boundedSigns n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => cases d <;> simp [gen,boundedSigns,ih]

theorem gen_cost (n d : ℕ) : (gen n d).2 ≤ (4*n+1)*(boundedSigns n d).length := by
  induction n generalizing d with
  | zero => simp [gen,boundedSigns]
  | succ n ih =>
    cases d with
    | zero =>
      have ha := ih 0
      simp only [gen,boundedSigns,gen_value,List.length_map]
      nlinarith only [ha]
    | succ d =>
      have ha := ih (d+1)
      have hb := ih d
      simp only [gen,boundedSigns,gen_value,List.length_map,List.length_append]
      nlinarith only [ha,hb]

def nonzero : List Word → List Word × ℕ
  | [] => ([],1)
  | x::xs =>
    let sub := nonzero xs
    (if 0<support x then x::sub.1 else sub.1,sub.2+x.length+3)

theorem nonzero_value (ls : List Word) : (nonzero ls).1=nz ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 0<support x <;> simp [nonzero,nz,h,ih]

theorem nonzero_cost (ls : List Word) (h : ℕ) (good : ∀ x∈ls,x.length≤h) :
    (nonzero ls).2 ≤ (h+3)*ls.length+1 := by
  induction ls with
  | nil => simp [nonzero]
  | cons x xs ih =>
    have hx := good x (by simp)
    have ht := ih (fun y hy => good y (by simp [hy]))
    simp only [nonzero,List.length_cons,Nat.mul_succ]
    omega

def cutRun (ws : List ℕ) (d t : ℕ) : Option (Word × Word) × ℕ :=
  let seg := cut t ws
  let l := gen seg.1.length d
  let r := gen seg.2.length d
  let ln := nonzero l.1
  let rn := nonzero r.1
  let pass := trieJoin seg.1 seg.2 ln.1 r.1
  let next := trieJoin seg.1 seg.2 l.1 rn.1
  (pass.1.orElse (fun _ => next.1),
    l.2+r.2+ln.2+rn.2+pass.2+next.2+4*ws.length+4)

theorem cutRun_value (ws : List ℕ) (d t : ℕ) : (cutRun ws d t).1=matchCut ws d t := by
  simp only [cutRun,matchCut,trieJoin_value,nonzero_value,gen_value]

private theorem cut_sum : ∀ (ws : List ℕ) (t : ℕ),
    (cut t ws).1.sum + (cut t ws).2.sum = ws.sum
  | [], _ => rfl
  | [_], _ => by simp [cut]
  | a::b::ws, t => by
    have ih := cut_sum ws (t-1)
    by_cases ht : t=0 <;> simp only [cut,ht,ite_true,ite_false,List.sum_cons] at * <;> omega

theorem cut_work (ws : List ℕ) (d t : ℕ) : (cutRun ws d t).2 ≤
    (7*ws.length+ws.sum.size+18)*cutTreeBudget ws d t+6*ws.length+14 := by
  let l := (cut t ws).1
  let r := (cut t ws).2
  let ls := boundedSigns l.length d
  let rs := boundedSigns r.length d
  have wh := cut_widths ws t
  have dim : l.length+r.length=ws.length := by dsimp only [l,r]; omega
  have hbits : (2*l.sum).size ≤ ws.sum.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have h₁ := cut_sum ws t
    have h₂ := Nat.lt_size_self ws.sum
    dsimp only [l]; omega
  have g₁ : (gen l.length d).2 ≤ (4*ws.length+1)*ls.length :=
    (gen_cost ..).trans (Nat.mul_le_mul_right _ (by omega))
  have g₂ : (gen r.length d).2 ≤ (4*ws.length+1)*rs.length :=
    (gen_cost ..).trans (Nat.mul_le_mul_right _ (by omega))
  have f₁ := nonzero_cost ls ws.length (fun x hx => (mem_boundedSigns _ _ _).mp hx |>.1.le.trans (by omega))
  have f₂ := nonzero_cost rs ws.length (fun x hx => (mem_boundedSigns _ _ _).mp hx |>.1.le.trans (by omega))
  have T : l.length+r.length+(2*l.sum).size+12 ≤ ws.length+ws.sum.size+13 := by omega
  have j₁ := (trieJoin_work l r (nz ls) rs).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ T) _) 4)
  have j₂ := (trieJoin_work l r ls (nz rs)).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ T) _) 4)
  dsimp only [cutRun,cutTreeBudget]
  simp only [gen_value,nonzero_value]
  change (gen l.length d).2+(gen r.length d).2+(nonzero ls).2+(nonzero rs).2+
    (trieJoin l r (nz ls) rs).2+(trieJoin l r ls (nz rs)).2+4*ws.length+4 ≤
    (7*ws.length+ws.sum.size+18)*((nz ls).length+rs.length+ls.length+(nz rs).length)+6*ws.length+14
  nlinarith only [g₁,g₂,f₁,f₂,j₁,j₂,dim,
    Nat.zero_le (ws.length*(nz ls).length),Nat.zero_le (ws.length*(nz rs).length)]

def test (ws : List ℕ) (d : ℕ) : Option Word × ℕ :=
  let z := first (fun t =>
    let k := cutRun ws d t
    (k.1.map (fun lr => uncut t lr.1 lr.2), k.2+2*ws.length+2)) (List.range (ws.length+1))
  (z.1,z.2+ws.length+2)

theorem test_value (ws : List ℕ) (d : ℕ) : (test ws d).1=balancedTest ws d := by
  simp only [test,first_value,cutRun_value,balancedTest]

theorem test_work (n : ℕ) (ws : List ℕ) (within : ws.length ≤ 2*budgetBits n) :
    (test ws (radius ws.length)).2 ≤
      ((ws.length+1)*(4*(7*ws.length+ws.sum.size+18)+8*ws.length+17)+ws.length+3)*2^budgetBits n := by
  let S := 2^budgetBits n
  let F := 7*ws.length+ws.sum.size+18
  have hS : 1≤S := Nat.one_le_pow _ _ (by decide)
  let action (t : ℕ) := let k := cutRun ws (radius ws.length) t
                        (k.1.map (fun lr => uncut t lr.1 lr.2), k.2+2*ws.length+2)
  have hcut (t : ℕ) : (action t).2 ≤ 4*F*S+8*ws.length+16 := by
    have core := cut_work ws (radius ws.length) t
    have budget := (integer_headline_parameters n ws t within).2.2.2.1
    have mb := Nat.mul_le_mul_left F budget
    dsimp only [action,F,S] at *
    nlinarith only [core,mb]
  have hfirst := first_cost action (List.range (ws.length+1)) _ (fun t _ => hcut t)
  rw [List.length_range] at hfirst
  change (first action (List.range (ws.length+1))).2+ws.length+2 ≤ _
  change _ ≤ ((ws.length+1)*(4*F+8*ws.length+17)+ws.length+3)*S
  have hs₁ := Nat.mul_le_mul_left ((ws.length+1)*(8*ws.length+17)) hS
  have hs₂ := Nat.mul_le_mul_left (ws.length+3) hS
  nlinarith only [hfirst,hs₁,hs₂]

end PESS.IntegerShortWork
