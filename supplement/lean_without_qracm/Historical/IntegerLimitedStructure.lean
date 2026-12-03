import Historical.IntegerLimitedBudget
import Historical.IntegerHeadlineMasks
import Historical.IntegerSmallRun
import Analysis.IntegerVisibleFamily

/-! Visible dense keys for the quarter-storage run. The large branch uses the
existing list of candidates. The small branch uses its actual selected prefix
and binary padding when the modular excess exceeds the low-sampler cutoff. -/
namespace PESS.IntegerLimitedStructure
open IntegerStructure IntegerKey IntegerPermutation IntegerHeadlineStructure
  IntegerVisibleFamily IntegerLimitedBudget IntegerHeadlineMasks PivotAccess
  PaddedDense ResidueFamily PaperSimpleSampler

/-- Every returned pair in a capped trial is a genuine collision, even on a
key whose density is too small to guarantee a hit. -/
theorem capped_valid {ws os : List ℕ} (C : Parameters ws os) (D cap k : ℕ)
    (h : (IntegerLimitedTrial.plan C D).History k) (z : Mask × Mask)
    (hit : IntegerLimitedBatch.capped (IntegerLimitedTrial.plan C D) cap k (pivotKey (ws++os)) h=some z) :
    z.1∈inputs (ws++os) ∧ z.2∈inputs (ws++os) ∧ z.1≠z.2 ∧
      pivotKey (ws++os) z.1=pivotKey (ws++os) z.2 := by
  let B := IntegerLimitedTrial.plan C D
  rw [IntegerLimitedBatch.capped_spec] at hit
  split at hit
  next =>
    cases early : B.early h.1.1 with
    | some a =>
      have eq : a=z := by
        change (IntegerHeadlineBatches.finish B k _ h).1=some z at hit
        simpa only [IntegerHeadlineBatches.finish,early,Option.some.injEq] using hit
      exact eq ▸ IntegerLimitedConcrete.early C h.1.1 early
    | none =>
      let tape := PaperBirthday.decodedTapes (B.decode h.1.1 h.1.2) h.2
      have scan : (IntegerHeadlineBatches.sortScan (pivotKey (ws++os)) tape).1=some z := by
        change (IntegerHeadlineBatches.finish B k _ h).1=some z at hit
        simpa only [IntegerHeadlineBatches.finish,early] using hit
      obtain ⟨left,right,ne,equal⟩ := IntegerHeadlineBatches.sortScan_solution _ _ scan
      have inside (x : Mask) (hx : x∈tape) : x∈inputs (ws++os) := by
        obtain ⟨a,_,yes⟩ := List.mem_filterMap.mp hx
        obtain ⟨u,read⟩ := (IntegerLimitedPadding.witness (IntegerLimitedConcrete.plan C) (D-C.d) h.1.1 h.1.2 x).mp ⟨a,yes⟩
        exact IntegerLimitedConcrete.member C _ _ u read
      exact ⟨inside _ left,inside _ right,ne,equal⟩
  next => contradiction

/-- The same scheduled family contains a key that meets the new quarter-storage
threshold. No unknown excess or successful tag is used to select the family. -/
theorem large {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (far : ((2^(n/4):ℕ):ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    ∃ c∈family a, let w := List.ofFn c.weight
      threshold n w.length ≤ IntegerHeadlineDense.excess w ∧
      ∀ x∈inputs w, ∀ y∈inputs w, x≠y → pivotKey w x=pivotKey w y →
        c.decode (positions c.m x)≠c.decode (positions c.m y) ∧
          value a (c.decode (positions c.m x))=value a (c.decode (positions c.m y)) := by
  obtain ⟨p,hp,_,_,_,_,t,ht,_,h₁,h₂⟩ := large_canonical a promise (2^(n/4)) far
  subst p
  let p := visiblePlan a
  let tag : {u // u∈visit p} := ⟨t,(visit_mem p t).mpr ht⟩
  let c := candidate a p t ht
  have mem : c∈family a := List.mem_map.mpr ⟨tag,List.mem_attach _ _,rfl⟩
  change (Fintype.card (CoreFamilyUniform.Input p t):ℤ)^2 ≤ _ at h₁
  change (Fintype.card (CoreFamilyUniform.Input p t):ℤ)^2*((2^(n/4):ℕ):ℤ)^2 ≤ _ at h₂
  rw [candidate_excess a p t ht,candidate_population a p t ht] at h₁ h₂
  refine ⟨c,mem,?_,?_⟩
  · rw [List.length_ofFn,IntegerHeadlineDense.excess,← excess_ofFn]
    apply within_excess
    · exact_mod_cast h₁
    · exact_mod_cast h₂
  · intro x hx y hy different same
    obtain ⟨ne,eq⟩ := mask_collision c.weight hx hy different same
    exact (family_spec a c mem).2 _ _ ne eq

/-- Population and modular surplus bounds for the actual padded key. -/
theorem padded {n q : ℕ} [NeZero q] (w : List ℕ) (len : w.length≤n)
    (small : (2^w.length)^2 < 256*2^n*(2^(n/4))^2)
    (reduced : ∀ a∈w,a<q)
    (enough : (2^(n/4))^2 ≤ binaryExcess (residueWeights (q:=q) w)) :
    threshold n (padded w q).length ≤ IntegerHeadlineDense.excess (padded w q) := by
  let F := binaryExcess (residueWeights (q:=q) w)
  let S := 2^(n/4)
  let N := 2^n
  let c := 2*n+1
  have count := padded_count w q
  rw [input_count] at count
  have coeff : (2*(w.length+1))^2*256 ≤ 64^2*c^2 := calc
    _ = (32*(w.length+1))^2 := by ring
    _ ≤ (64*c)^2 := Nat.pow_le_pow_left (by dsimp [c]; omega) 2
    _ = _ := by ring
  have bound : (2^(PaddedDense.padded w q).length)^2 ≤ 64^2*c^2*N*S^2 := calc
    _ ≤ (2*(w.length+1)*2^w.length)^2 := Nat.pow_le_pow_left count 2
    _ = (2*(w.length+1))^2*(2^w.length)^2 := mul_pow ..
    _ ≤ (2*(w.length+1))^2*(256*N*S^2) := Nat.mul_le_mul_left _ small.le
    _ = ((2*(w.length+1))^2*256)*N*S^2 := by ring
    _ ≤ _ := by gcongr
  apply le_trans _ (modular_excess_le w q reduced)
  apply within_excess
  · exact bound.trans (Nat.mul_le_mul_left _ enough)
  · calc
      _ ≤ (64^2*c^2*N*S^2)*S^2 := Nat.mul_le_mul_right _ bound
      _ = (64^2*c^2*N)*(S^2)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by dsimp [c]; omega : 0<c) (by decide : 2≤4))))
        (Nat.pow_le_pow_left enough 2)

private theorem window {n : ℕ} (a : Fin n → ℕ) (hn : 32≤n)
    (near : distance (weights (sorted a) n)^2 ≤ ((2^(n/4):ℕ):ℤ)^2*2^n) :
    8*distance (weights (sorted a) n) ≤ 2^n := by
  apply IntegerSmallRun.window_ok a hn
  apply near.trans
  have e : n/4 ≤ IntegerHeadlineBudget.budgetBits n := by unfold IntegerHeadlineBudget.budgetBits; omega
  gcongr

/-- Start at the original sorted-distance comparison and the actually
materialised, reduced prefix. Only the dense fallback needs the surplus. -/
theorem small {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) (hn : 32≤n)
    (near : distance (weights (sorted a) n)^2 ≤ ((2^(n/4):ℕ):ℤ)^2*2^n) :
    ∃ win : 8*distance (weights (sorted a) n) ≤ 2^n,
      let p := IntegerSmallPlan.make a promise win
      letI : NeZero p.key.q := ⟨p.key.positive.ne'⟩
      let w := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
      (2^(n/4))^2 ≤ binaryExcess (residueWeights (q:=p.key.q) w) →
        threshold n (PaddedDense.padded w p.key.q).length ≤
          IntegerHeadlineDense.excess (PaddedDense.padded w p.key.q) := by
  let win := window a hn near
  refine ⟨win,?_⟩
  let p := IntegerSmallPlan.make a promise win
  let : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let w := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  obtain ⟨short,_,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ))
    p.key.positive p.key.fits
  change (2^(n/4))^2 ≤ binaryExcess (residueWeights (q:=p.key.q) w) → _
  intro high
  apply padded w (short.trans p.len) _ red high
  have sb : (2^w.length)^2 ≤ (2^p.m)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) short) 2
  have sq := mul_self_lt_mul_self (show (0:ℤ)≤2^p.m by positivity) p.upper
  apply lt_of_le_of_lt sb
  exact_mod_cast (show ((2:ℤ)^p.m)^2 < 256*2^n*((2^(n/4):ℕ):ℤ)^2 by nlinarith only [sq,near])

end PESS.IntegerLimitedStructure
