import Historical.IntegerDenseMemory
import Historical.IntegerMeasuredMemory
import Historical.IntegerMeasuredSchedule

/-! A complete measured dictionary layout reserves all address tuples,
candidate payloads, prepared primary rows, both DP tables, sieve buffers
and the fixed label vector simultaneously. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerMeasuredScan IntegerMeasuredBudget IntegerHeadlineBudget
open IntegerHeadlineThreshold CorrectionAccess PivotAccess SmallSchedule

def lowLayoutFactor {R : Type*} [CommSemiring R] (n : R) :=
  let L := maxLen n
  let w := wLimit L
  let t := 4000*w
  let M := 8*w*2^810*(L+1)^2
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  2*sieve+(4*(L+1)+L+4*(2*L+L+1)*(L+1)+(2*L+L))+
    (t*((L+1+L+5)*M+2*L+8)+2*t)+(L+L+8)*IntegerMeasuredSchedule.factor n+t+5

noncomputable def lowLayout (ws os : List ℕ) (p w q r : ℕ) [NeZero (modulus ws p)]
    [NeZero (modulus [] p)] (tape : Fin (4000*w) → Fin p) :=
  let h := ws.length
  let d := radius h
  sieveWords (h.choose d).size+(dpWords (digits [] ws p)+dpWords (digits ws os p))+
    retainedTable h (IntegerRunResources.build ws os p 1 d w tape)+
    measuredCells ws os p w q r tape+4000*w+5

theorem low_layout_bound {n q : ℕ} (ws os : List ℕ) (hq : 0<q)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈ws++os,x<q) (z : IntegerMeasuredSchedule.Record ws) :
    letI : NeZero (modulus ws z.1.1.val) := ⟨Nat.mul_ne_zero (by omega) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    letI : NeZero (modulus [] z.1.1.val) := ⟨Nat.mul_ne_zero (by decide) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    lowLayout ws os z.1.1.val (w ws (radius ws.length)) q z.2 z.1.2 ≤
      lowLayoutFactor n*2^budgetBits n := by
  let s := z.1
  let r := z.2
  let h := ws.length
  let o := os.length
  let d := radius h
  let p := s.1.val
  let mult := w ws d
  let tape := s.2
  let L := maxLen n
  let W := wLimit L
  let t := 4000*W
  let M := 8*W*2^810*(L+1)^2
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  let dp := 4*(L+1)+L+4*(2*L+L+1)*(L+1)+(2*L+L)
  let tt := t*((L+1+L+5)*M+2*L+8)+2*t
  let S := 2^budgetBits n
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have pos := (pr ws d p s.1.property).pos
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) pos.ne'⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) pos.ne'⟩
  have hd : d≤h := by have hd := (radius_bounds h).1; dsimp only [d]; omega
  have hh : h≤L := by rw [List.length_append] at len; dsimp only [h,L,maxLen]; omega
  have ho : o≤L := by rw [List.length_append] at len; dsimp only [o,L,maxLen]; omega
  have hp : p≤2*h.choose d := ((ConcretePrimes.mem _ _).mp s.1.property).1.trans
    (ConcretePrimes.ceiling (Nat.choose_pos hd))
  have within : h≤2*budgetBits n := split.trans_le (min_le_right ..)
  have sumBound : ws.sum≤(PaddedDense.padded (ws++os) q).sum := by simp [PaddedDense.padded]
  have D := (Nat.size_le_size sumBound).trans (IntegerSmallResources.padded_dimensions n q (ws++os) len fits red).2
  change ws.sum.size≤L at D
  have wr : mult≤W := (ConcretePrimes.cap_in_input_bits ws.sum.size).trans (by dsimp only [W,wLimit]; gcongr)
  have lr := Nat.mul_le_mul_left 4000 wr
  have mid := IntegerHeadline.prime_setup n h mult within
  have st := (mid.2 (h.choose d) (Or.inl rfl)).2
  change _ ≤ (40*(h+1)+10)*(2^810*(h+1)^2*S)+5 at st
  have larger : (40*(h+1)+10)*(2^810*(h+1)^2*S) ≤ (40*(L+1)+10)*(2^810*(L+1)^2*S) := by gcongr
  have sv : sieveWords (h.choose d).size ≤ 2*sieve*S := by
    have u := sieve_work_space (h.choose d).size
    dsimp only [sieve]; nlinarith only [u,st,larger,hs]
  have dpc : dpWords (digits [] ws p)+dpWords (digits ws os p) ≤ dp*S := by
    apply (dp_both n ws os p within hp).trans
    apply Nat.mul_le_mul_right
    dsimp only [dp]
    change 4*(h+1)+h+4*(2*h+o+1)*(h+1)+(2*h+o) ≤ _
    gcongr
  have tc : retainedTable h (IntegerRunResources.build ws os p 1 d mult tape) ≤ tt*S := by
    apply (retainedTable_bound n ws os p 1 mult pos tape within).trans
    apply Nat.mul_le_mul_right
    dsimp only [tt,M]
    change (4000*mult)*((ws.sum.size+(1:ℕ).size+h+5)*(8*mult*2^810*(h+1)^2)+2*h+8)+2*(4000*mult) ≤ _
    rw [show (1:ℕ).size=1 by decide]; gcongr
  have med := measured_cells_le ws os p mult q r tape
  have sc := IntegerMeasuredSchedule.one_bound ws os hq fits len split small red s r
  have ma : measuredCells ws os p mult q r tape ≤ (L+L+8)*IntegerMeasuredSchedule.factor n*S :=
    med.trans ((Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hh ho) 8) sc).trans_eq (by ring))
  have tail : 4000*mult+5≤(t+5)*S := (Nat.add_le_add_right lr 5).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t+5) hs)
  change sieveWords (h.choose d).size+(dpWords (digits [] ws p)+dpWords (digits ws os p))+
    retainedTable h (IntegerRunResources.build ws os p 1 d mult tape)+measuredCells ws os p mult q r tape+
    4000*mult+5 ≤ (2*sieve+dp+tt+(L+L+8)*IntegerMeasuredSchedule.factor n+t+5)*S
  nlinarith only [sv,dpc,tc,ma,tail]

end PESS.IntegerPhaseMemory
