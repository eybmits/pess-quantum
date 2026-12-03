import Historical.WindowCappedHalves
import Historical.ModularBranchLaw

/-! Instantiate the table coverage experiment with concrete sieved primes,
compressed pivot dictionaries, correction addresses and modular lifts. -/
namespace PESS.WindowCappedPivot
open PESSProof.Integer PESSProof.Dictionary DenseBin DenseAlgorithmSampling
open PivotAccess DictionaryWords CorrectionAccess PaperBirthday ModularBranchLaw
open WindowCappedCoverage WindowCappedHalves
open SmallSchedule

def key (ws : List ℕ) (q : ℕ) (x : Word ws) : ZMod q := selectedSum ws x.val

abbrev Settings (ws : List ℕ) (d : ℕ) := FirstDraw (P ws d) (4000*w ws d)
abbrev Address (ws : List ℕ) (d q : ℕ) :=
  Fin (ws.sum/q+1) × SmallAddress (4000*w ws d) d 0 (w ws d)

noncomputable def law (ws : List ℕ) (d : ℕ) (hd : d≤ws.length) : Law (Settings ws d) := by
  letI := ConcretePrimes.nonempty (Nat.choose_pos hd)
  exact firstPrimeLaw (P ws d) (pr ws d) (4000*w ws d)

def asWord (ws : List ℕ) (xy : MaskPair) : Option (Word ws) :=
  if fits : xy.1.length=ws.length then some ⟨xy.1,fits⟩ else none

def raw (ws : List ℕ) (d q : ℕ) [NeZero q] (z : Settings ws d) (r : ZMod q) (idx : Address ws d q) :
    Option (Word ws) :=
  let p := z.1.val
  let hp := (pr ws d p z.1.property).ne_zero
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) hp⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) hp⟩
  let F := build ws [] p d (w ws d) z.2
  let s : ℤ := ((r.val+q*idx.1.val:ℕ):ℤ)
  (read F ws [] (correctionCap d 0 (w ws d)) s idx.2.1.val idx.2.2.val).bind (asWord ws)

private theorem distinct_impossible {ws : List ℕ} {q : ℕ} (unique : Function.Injective (key ws q))
    {a b : Mask} (ha : a.length=ws.length) (hb : b.length=ws.length)
    (ne : a≠b) (eq : selectedSum ws a=selectedSum ws b) : False := by
  have h : key ws q ⟨a,ha⟩=key ws q ⟨b,hb⟩ := congrArg (fun z : ℕ => (z : ZMod q)) eq
  exact ne (congrArg (fun x : Word ws => x.val) (unique h))

/-- The hypothesis of half injectivity excludes every early integer relation.
Every fixed original word is therefore reached by a concrete compressed read
at one of the residue's integer lifts with probability at least 999/1001. -/
theorem marginal (ws : List ℕ) (d q : ℕ) [NeZero q] (hd : d≤ws.length)
    (unique : Function.Injective (key ws q)) (x : Word ws) :
    (999:ℝ)/1001 ≤ (law ws d hd).mass (fun z => ∃i, raw ws d q z (key ws q x) i=some x) := by
  classical
  let _ := ConcretePrimes.nonempty (Nat.choose_pos hd)
  have hr := Nat.choose_pos hd
  have ok : balancedTest ws d=none := by
    cases hit : balancedTest ws d with
    | none => rfl
    | some z =>
      obtain ⟨ha,hb,ne,eq⟩ := balancedTest_sound hit
      exact False.elim (distinct_impossible unique ha hb ne eq)
  have per := probabilistic_recovery ws [] x.val [] d (w ws d) x.property rfl ok hd
    (P ws d) (pr ws d)
    (fun p hp => (ConcretePrimes.mem _ _ |>.mp hp).1.trans (by rw [x.property]; exact ConcretePrimes.ceiling hr))
    (by rw [x.property]; exact hr) (by rw [x.property]; exact ConcretePrimes.sufficient hr _)
  apply per.trans (mass_mono _ _ _ ?_)
  intro z recovered
  rcases recovered with ⟨ab,_,ha,hb,ne,eq⟩ | ⟨i,hit⟩
  · unfold pivotKey at eq
    exact False.elim (distinct_impossible unique ha hb ne (by exact_mod_cast eq))
  · let s := selectedSum ws x.val
    have bound : s/q < ws.sum/q+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (selectedSum_le ws x.val))
    let idx : Address ws d q := (⟨s/q,bound⟩,i)
    refine ⟨idx,?_⟩
    have lifted : (key ws q x).val+q*(s/q)=s := by
      change ((s:ZMod q)).val+q*(s/q)=s
      rw [ZMod.val_natCast,Nat.mod_add_div]
    dsimp only [raw,idx]
    rw [lifted]
    have atKey : fullValue ws [] x.val []=(s:ℤ) := by simp [fullValue,selectedSum,s]
    simp only [atKey,List.length_nil] at hit
    rw [hit]
    simp [asWord,x.property]

/-- Success probability for simultaneous coherent recovery on one half. -/
theorem full (ws : List ℕ) (d q : ℕ) [NeZero q] (hd : d≤ws.length)
    (unique : Function.Injective (key ws q)) (count : ℕ) :
    1-(Fintype.card (Word ws):ℝ)*(2/1001:ℝ)^count ≤
      (DenseAlgorithmTape.tapeLaw (law ws d hd) count).mass
        (fun t => PaperWindowValidated.Covered (key ws q) (readAt (raw ws d q) t)) := by
  classical
  let hit (x : Word ws) (s : Settings ws d) := ∃ i, raw ws d q s (key ws q x) i=some x
  have p := all_words (law ws d hd) hit count ((2:ℝ)/1001) (fun x => by
    exact (by norm_num : (1:ℝ)-2/1001 = 999/1001).le.trans (marginal ws d q hd unique x))
  apply p.trans (mass_mono _ _ _ ?_)
  intro t covered x
  obtain ⟨j,i,found⟩ := covered x
  exact ⟨(j,i),found⟩

end PESS.WindowCappedPivot
