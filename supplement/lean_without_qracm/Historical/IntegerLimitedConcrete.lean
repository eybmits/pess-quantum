import Historical.IntegerLimitedDensity
import Historical.IntegerLimitedMean

/-! Uniform valid-address density and representation coverage for the
guarded concrete dictionary in the dense integer birthday trial. -/
namespace PESS.IntegerLimitedConcrete

open IntegerLimitedTargets IntegerLimitedMean IntegerLimitedDensity ConcreteDictionary
  PaperBirthday PivotAccess ResidueFamily ResidueFamily.Parameters DenseBin PrimeHash
open scoped BigOperators

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

abbrev plan := canonical C.flatPlan (pivotKey (ws++os))

theorem frequency_bound (z : C.Settings) (capacity : C.cap=4*2^ws.length) :
    frequency (plan C) z ≤ 1/(4*(2:ℝ)^C.d) := by
  have dens := density C z
  rw [frequency_count (plan C) z]
  split
  · positivity
  · change ((accepted C z).card:ℝ) / (Fintype.card (Fin C.cap × Fin C.addressSize):ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have den : 0 < ((C.cap*C.addressSize:ℕ):ℝ) := by
      exact_mod_cast (Nat.mul_pos C.capPos (NeZero.pos C.addressSize))
    apply (div_le_div_iff₀ den (by positivity)).2
    have realBound : (2:ℝ)^C.d*(accepted C z).card ≤ (2:ℝ)^ws.length*C.addressSize := by exact_mod_cast dens
    rw [Nat.cast_mul]
    have occ : (C.cap:ℝ)*C.addressSize = (4*2^ws.length:ℝ)*C.addressSize :=
      congrArg (fun a : ℝ => a*(C.addressSize:ℝ)) (by exact_mod_cast capacity)
    linarith only [mul_le_mul_of_nonneg_left realBound (by norm_num : (0:ℝ)≤4),occ]

theorem missed (x : Mask) (hx : x.length=(ws++os).length) :
    (plan C).tableLaw.mass (fun z => ¬((plan C).early z≠none ∨ ∃ a,
      (plan C).decode z ((plan C).label z (pivotKey (ws++os) x)) a=some x)) ≤ (1:ℝ)/100 := by
  rw [DenseAlgorithmRejection.mass_complement,
    IntegerLimitedTargets.coverage C.flatPlan (pivotKey (ws++os)) x]
  let a := x.take ws.length
  let b := x.drop ws.length
  have al : a.length=ws.length := by simp [a,hx]
  have bl : b.length=os.length := by simp [b,hx]
  have eq : merge (a,b)=x := List.take_append_drop ..
  have key := (merge_key ws os (a,b) al).symm
  rw [eq] at key
  have source := C.coverage (a,b) al bl
  suffices good : (99:ℝ)/100 ≤ C.flatPlan.tableLaw.mass (fun z => C.flatPlan.early z≠none ∨ ∃ r,
      C.flatPlan.decode z (C.flatPlan.label z (pivotKey (ws++os) x)) r=some x) by linarith
  apply source.trans
  apply DenseAlgorithmSampling.mass_mono
  intro z hit
  rcases hit with early | ⟨r,recover⟩
  · exact Or.inl (by simpa [flatPlan,ResidueFamily.Parameters.plan,primePlan] using early)
  · refine Or.inr ⟨r,?_⟩
    change (C.decode z (C.plan.label z (pivotKey (ws++os) x)) r).map merge=some x
    rw [←key,show C.decode z _ r=some (a,b) from recover, Option.map_some,eq]

theorem early (z : (plan C).Table) {ab : Mask × Mask} (hit : (plan C).early z=some ab) :
    ab.1 ∈ inputs (ws++os) ∧ ab.2 ∈ inputs (ws++os) ∧ ab.1 ≠ ab.2 ∧
    pivotKey (ws++os) ab.1=pivotKey (ws++os) ab.2 := by
  obtain ⟨xy,hit,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨al,ar,bl,br,neq,key⟩ := C.early_sound z hit
  subst ab
  refine ⟨by simp [mem_inputs,merge,al,ar],by simp [mem_inputs,merge,bl,br],merge_distinct al bl neq,?_⟩
  exact (merge_key ws os xy.1 al).trans (key.trans (merge_key ws os xy.2 bl).symm)

theorem member (z : (plan C).Table) (v : (plan C).Target) (a : (plan C).Address) {x : Mask}
    (h : (plan C).decode z v a=some x) : x ∈ inputs (ws++os) := by
  obtain ⟨raw,_⟩ := (decode_iff ..).mp h
  obtain ⟨pair,hit,rfl⟩ := Option.map_eq_some_iff.mp raw
  obtain ⟨hl,hr⟩ := C.decode_sound z v a hit
  simp [mem_inputs,merge,hl,hr]

end
end PESS.IntegerLimitedConcrete
