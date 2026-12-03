import Historical.ResidueFamily
import Historical.ResidueBounds

/-! Pointwise coverage of the concrete bounded decoder on the same
two-prime table law that supplies the product-hash collision bound. -/
namespace PESS.ResidueFamily.Parameters
open scoped BigOperators
open PivotAccess CorrectionAccess DictionaryWords PaperBirthday DenseBin PrimeHash

variable {ws os : List ℕ} (C : Parameters ws os)

noncomputable def plan : DensePlan MaskPair :=
  primePlan C.P C.R C.primeP C.primeR C.labels C.cap C.addressSize C.upper C.earlyPair C.decode

def firstHit (z : C.First) (x : MaskPair) : Prop :=
  letI := C.modulusNe z
  early (C.firstTable z) ≠ none ∨
    ∃ a : SmallAddress C.labels C.d os.length C.w, read (C.firstTable z) ws os C.corrections
      (fullKey ws os x) a.1.val a.2.val=some x

noncomputable def hit (z : C.Settings) (x : MaskPair) : Prop :=
  C.earlyPair z ≠ none ∨ ∃ a, C.decode z (productLabel C.primeP C.primeR C.upper z (fullKey ws os x)) a=some x

private theorem prime_fraction (R : Finset ℕ) [Nonempty R] (e : ℕ → Prop) [DecidablePred e] :
    ((R.filter e).card:ℝ)/R.card=(uniformLaw R).mass (fun r => e r.val) := by
  classical
  simp only [Law.mass, Law.restricted, Law.expect, uniformLaw, Fintype.card_coe, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort R (fun r => if e r then (1:ℝ) else 0), Finset.sum_boole]
  ring

private theorem conditioned (z : C.First) (x : MaskPair) (good : C.firstHit z x) :
    (999:ℝ)/1000 ≤ (uniformLaw C.R).mass (fun r => C.hit (z,r) x) := by
  classical
  let _ := C.modulusNe z
  let _ := C.emptyNe z
  rcases good with h | ⟨a,exactRun⟩
  · have hfull (r : C.R) : C.hit (z,r) x := Or.inl (by simpa [earlyPair] using h)
    rw [show (fun r : C.R => C.hit (z,r) x) = fun _ => True from
      funext fun r => propext ⟨fun _ => trivial,fun _ => hfull r⟩]
    norm_num [Law.mass,Law.restricted,Law.expect_const]
  · let p := z.1.val
    let s := fullKey ws os x
    let i := a.1
    let j := a.2
    let label := z.2 i
    let xs := enumerate (pivotBins ws p label) (pivotCap ws.length C.d C.w)
    let idx := index ws xs
    have hr : query ws os idx (bin ws os p C.d (s-(label.val:ℤ))) C.corrections j.val s=some x := by
      simpa only [firstTable,read_slot] using exactRun
    have hb (v : ℤ) (_hv : v∈idx.entries.keys) :
        1000*(ResidueBuckets.others idx v).card*ws.sum.size ≤ C.T*C.R.card := by
      have h0 := (ResidueBounds.population ws xs v).trans (enumeration_cap _ _)
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0)).trans C.second
    let ev (r : ℕ) := let Q := p*r; let v := s%(Q:ℤ)
      ∃ k : Fin C.T, ResidueQuery.read ws os idx (ResidueBuckets.build r idx.entries.keys)
        (bin ws os p C.d (v-(label.val:ℤ))) C.corrections j.val r C.T k.val Q v=some x
    have ht := ResidueQuery.from_exact ws os p C.d C.corrections j.val C.T ws.sum.size idx label.val s x
      C.R C.primeR C.nonemptyR C.Tpos hr (fun _ hv _ hu => ResidueBounds.bits ws xs hv hu) hb
    have frac : (999:ℝ)/1000 ≤ ((C.R.filter ev).card:ℝ)/C.R.card := ht
    rw [prime_fraction] at frac
    apply frac.trans
    apply DenseAlgorithmSampling.mass_mono
    intro r goodr
    obtain ⟨k,hk⟩ := goodr
    let v := productLabel C.primeP C.primeR C.upper (z,r) s
    have hv : (v.val:ℤ)=s%((p*r.val:ℕ):ℤ) := by
      change ((s%((p*r.val:ℕ):ℤ)).toNat:ℤ) = s%((p*r.val:ℕ):ℤ)
      apply Int.toNat_of_nonneg
      exact Int.emod_nonneg _ (by exact_mod_cast (Nat.mul_pos (C.primeP _ z.1.property).pos (C.primeR _ r.property).pos).ne')
    refine Or.inr ⟨C.coordinates ((i,j),k),?_⟩
    change C.decode (z,r) v _ = _
    rw [C.decode_slot,hv]
    exact hk

/-- The supplied masks alone specify the event: a certified early pair
or a bounded address at their own actual product-residue label. -/
theorem coverage (x : MaskPair) (hx : x.1.length=ws.length) (hy : x.2.length=os.length) :
    (99:ℝ)/100 ≤ C.plan.tableLaw.mass (fun z => C.plan.early z≠none ∨
      ∃ a,C.plan.decode z (C.plan.label z (fullKey ws os x)) a=some x) := by
  have raw := probabilistic_recovery ws os x.1 x.2 C.d C.w hx hy C.shortTest C.distance C.P
    C.primeP (hx ▸ C.short) (hx ▸ C.choosePos) (hx ▸ C.mult)
  have first : (999:ℝ)/1001 ≤ (firstPrimeLaw C.P C.primeP C.labels).mass (fun z => C.firstHit z x) := by
    apply raw.trans
    apply DenseAlgorithmSampling.mass_mono
    intro z h
    rcases h with ⟨ab,he,_⟩|ha
    · exact Or.inl (he ▸ Option.some_ne_none ab)
    · exact Or.inr ha
  have H := conditional_hit (firstPrimeLaw C.P C.primeP C.labels) (fun z => C.firstHit z x)
    (fun z r => C.hit (z,r) x) ((999:ℝ)/1001) ((999:ℝ)/1000) (by norm_num) first
    (fun z good => C.conditioned z x good)
  exact (by norm_num : (99:ℝ)/100 ≤ (999/1001)*(999/1000)).trans H

end PESS.ResidueFamily.Parameters
