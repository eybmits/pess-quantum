import Historical.WindowCappedPivot

/-! Use the two actual compressed pivot builders as the random input to
coherent half recovery. Pad the two address spaces by disjoint union, so the
number of addresses is the sum of their sizes. -/
namespace PESS.WindowCappedTables
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape ModularBranchLaw
open WindowCappedHalves WindowCappedPivot PivotAccess PaperWindowValidated
open scoped BigOperators

section
open Classical
variable (l r : List ℕ) (dl dr q : ℕ) [NeZero q]
abbrev Seeds := Settings l dl × Settings r dr
abbrev Addresses := Address l dl q ⊕ Address r dr q

def lread (s : Seeds l r dl dr) (v : ZMod q) : Addresses l r dl dr q → Option (Word l)
  | .inl i => WindowCappedPivot.raw l dl q s.1 v i
  | .inr _ => none

def rread (s : Seeds l r dl dr) (v : ZMod q) : Addresses l r dl dr q → Option (Word r)
  | .inl _ => none
  | .inr i => WindowCappedPivot.raw r dr q s.2 v i

noncomputable def pairLaw (hl : dl≤l.length) (hr : dr≤r.length) : Law (Seeds l r dl dr) :=
  bindLaw (law l dl hl) (fun s => mapLaw (law r dr hr) (Prod.mk s))

private theorem leftLaw {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : Law A) (q : Law B) (e : A → Prop) :
    (bindLaw p (fun a => mapLaw q (Prod.mk a))).mass (fun t => e t.1)=p.mass e := by
  simp only [Law.mass,Law.restricted,bind_expect,DenseAlgorithmLaw.map_expect]
  congr 1
  funext a
  by_cases h : e a <;> simp [h,Law.expect_const]

private theorem rightLaw {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : Law A) (q : Law B) (e : B → Prop) :
    (bindLaw p (fun a => mapLaw q (Prod.mk a))).mass (fun t => e t.2)=q.mass e := by
  simp only [Law.mass,Law.restricted,bind_expect,DenseAlgorithmLaw.map_expect]
  trans p.expect (fun _ => q.mass e)
  · congr 1
  · exact p.expect_const _

instance addressNonempty (ws : List ℕ) (d q : ℕ) : Nonempty (Address ws d q) := by
  have w : 0<SmallSchedule.w ws d := by unfold SmallSchedule.w ConcretePrimes.multiplicity; positivity
  let t := 4000*SmallSchedule.w ws d
  have p : 0<t := Nat.mul_pos (by decide) w
  have c : 0<correctionCap d 0 (SmallSchedule.w ws d) := by unfold correctionCap; positivity
  exact ⟨⟨0,Nat.succ_pos _⟩,⟨0,p⟩,⟨0,c⟩⟩

instance wordNonempty (ws : List ℕ) : Nonempty (Word ws) :=
  ⟨⟨List.replicate ws.length false,by simp⟩⟩

theorem address_bound (ws : List ℕ) (d q : ℕ) (hq : 0<q) (red : ∀v∈ws, v<q) :
    Fintype.card (Address ws d q) ≤ (ws.length+1)*
        ((4000*SmallSchedule.w ws d)*(8*SmallSchedule.w ws d*2^d)) := by
  have lifts := lift_length ws [] q 0 hq (by simpa using red)
  simp only [PivotAccess.lifts,List.length_map,List.length_range,List.sum_nil,List.length_nil,
    Nat.add_zero] at lifts
  rw [Fintype.card_prod,Fintype.card_fin,address_count]
  simpa using Nat.mul_le_mul_right ((4000*SmallSchedule.w ws d)*(8*SmallSchedule.w ws d*2^d)) lifts

/-- The actual mixture of independent prime-and-label table builds gives
small coherent erasure error simultaneously over all half-inputs. -/
theorem coherent_pivot {b : ℕ} (nl : Word l → BitVec b) (nr : Word r → BitVec b)
    (hl : dl≤l.length) (hr : dr≤r.length)
    (il : Function.Injective (key l q)) (ir : Function.Injective (key r q)) (n ell : ℕ) :
    1-((Fintype.card (Word l):ℝ)+Fintype.card (Word r))*(2/1001:ℝ)^(n+1) ≤
      (tapeLaw (pairLaw l r dl dr hl hr) (n+1)).mass (fun t =>
        error (key l q) (key r q) nl nr (lread l r dl dr q) (rread l r dl dr q) t ell ≤ (1/64:ℝ)^ell) := by
  apply coherent_coverage _ _ _ _ _ _ _ _ _ _ il ir
  · intro x
    let E (s : Settings l dl) := ∃i, WindowCappedPivot.raw l dl q s (key l q x) i=some x
    have m := marginal l dl q hl il x
    change _ ≤ (law l dl hl).mass E at m
    rw [← leftLaw (law l dl hl) (law r dr hr) E] at m
    apply (le_trans (by norm_num : (1:ℝ)-2/1001 ≤ 999/1001) m).trans
    apply DenseAlgorithmSampling.mass_mono
    rintro s ⟨i,hi⟩
    exact ⟨Sum.inl i,hi⟩
  · intro x
    let E (s : Settings r dr) := ∃i, WindowCappedPivot.raw r dr q s (key r q x) i=some x
    have m := marginal r dr q hr ir x
    change _ ≤ (law r dr hr).mass E at m
    rw [← rightLaw (law l dl hl) (law r dr hr) E] at m
    apply (le_trans (by norm_num : (1:ℝ)-2/1001 ≤ 999/1001) m).trans
    apply DenseAlgorithmSampling.mass_mono
    rintro s ⟨i,hi⟩
    exact ⟨Sum.inr i,hi⟩

theorem count_words (ws : List ℕ) : Fintype.card (Word ws) = 2^ws.length :=
  (Fintype.card_of_subtype (ResidueFamily.inputs ws) (fun _ => ResidueFamily.mem_inputs)).trans
    (ResidueFamily.input_count ws)

/-- One more independent table pair than the binary input length makes the
simultaneous preparation error guarantee hold with probability at least 99/100. -/
theorem linear_repetitions {b : ℕ} (nl : Word l → BitVec b) (nr : Word r → BitVec b)
    (hl : dl≤l.length) (hr : dr≤r.length)
    (il : Function.Injective (key l q)) (ir : Function.Injective (key r q)) :
    let ell := l.length+r.length
    (99:ℝ)/100 ≤ (tapeLaw (pairLaw l r dl dr hl hr) (ell+1)).mass (fun t =>
      error (key l q) (key r q) nl nr (lread l r dl dr q) (rread l r dl dr q) t ell ≤ (1/64:ℝ)^ell) := by
  intro ell
  apply le_trans _ (coherent_pivot l r dl dr q nl nr hl hr il ir ell ell)
  simp only [count_words,Nat.cast_pow,Nat.cast_ofNat]
  have ll : l.length ≤ ell := by dsimp only [ell]; omega
  have rl : r.length ≤ ell := by dsimp only [ell]; omega
  have L := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ll
  have R := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) rl
  have bound : ((2:ℝ)^l.length+2^r.length)*(2/1001)^(ell+1) ≤ 4/1001 := by
    calc
      _ ≤ (2*2^ell)*(2/1001)^(ell+1) := mul_le_mul_of_nonneg_right (by linarith only [L,R]) (by positivity)
      _ = (4/1001)*((2:ℝ)^ell*(2/1001)^ell) := by rw [pow_succ]; ring
      _ = (4/1001)*(4/1001)^ell := by rw [←mul_pow]; norm_num
      _ ≤ 4/1001 := by
        have p := pow_le_one₀ (by norm_num : (0:ℝ)≤4/1001) (by norm_num : (4:ℝ)/1001≤1) (n:=ell)
        linarith only [p]
  linarith

end
end PESS.WindowCappedTables
