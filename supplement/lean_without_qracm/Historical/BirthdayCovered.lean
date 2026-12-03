module

public import Historical.BirthdayTrial
public import Historical.BirthdayHash

@[expose] public section

/-! End-to-end probability of the birthday stage, conditional on the
pointwise dictionary and hash guarantees. All probabilities of groups,
covered pairs and successful scans are conclusions. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin DenseAlgorithmSampling

noncomputable section

variable {Ω T A W : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [DecidableEq T]
  [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq W]

/-- A full birthday trial on m distinct tier values with b designated inputs
each. The dictionary is tested at each input's own hashed target. It may
return an early witnessed collision. One independent padded target is drawn,
then two tapes of k independent addresses are scanned using ordinary memory.
All table success correlations are allowed. -/
theorem coverage_to_collision (p : Law Ω) {m b k : ℕ} (hm : 0 < m) (hb : 0 < b)
    (reps : Fin m → Fin b → W) (within : ∀ i, Function.Injective (reps i))
    (values : Fin m → Int) (different : Function.Injective values) (key : W → Int)
    (ownKey : ∀ i j, key (reps i j) = values i)
    (early : Ω → Option (W × W))
    (earlySound : ∀ w z, early w = some z → z.1 ≠ z.2 ∧ key z.1 = key z.2)
    (label : Ω → Fin m → T) (decode : Ω → T → A → Option W)
    (coverage : ∀ i j, p.mass (fun w => ¬(early w ≠ none ∨
      ∃ x, decode w (label w i) x = some (reps i j))) ≤ (1:ℝ)/100)
    (η : ℝ) (hη : 0 ≤ η)
    (hash : ∀ i j, i ≠ j → p.mass (fun w => label w i = label w j) ≤ η)
    (budget : (Fintype.card A : ℝ)^2 ≤
      ((m:ℝ)*((24:ℝ)/25/Fintype.card T)/2)*((k*(((3*b+3)/4)/2) : ℕ) : ℝ)^2) :
    let t := (Fintype.card T : ℝ)
    let p' := HashMoments.withUniformLabel (T:=T) p
    ((m:ℝ)*(24/25/t))^2/(20*((m:ℝ)*(1/t)+(m:ℝ)^2*(η/t))) ≤
      (HashMoments.withUniformLabel (T := (Fin k → A) × (Fin k → A)) p').mass
        (fun trial => ∃ z, ((early trial.1.1).orElse
          (fun _ => findWitnessPair key (decodedTapes (decode trial.1.1 trial.1.2) trial.2))) =
          some z ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2) := by
  classical
  let t : ℝ := Fintype.card T
  let u := (3*b+3)/4
  let c := fun w (i : Fin m) => Finset.univ.filter (fun j : Fin b => early w ≠ none ∨
    ∃ x, decode w (label w i) x = some (reps i j))
  let good := fun w => Finset.univ.filter (fun i : Fin m => 3*(b:ℝ)/4 ≤ ((c w i).card : ℝ))
  let sel := inBin good label
  let addr := fun w (i : Fin m) (j : Fin b) =>
    if h : ∃ x, decode w (label w i) x = some (reps i j)
    then Classical.choose h else Classical.choice (inferInstance : Nonempty A)
  let group := fun (z : Ω × T) (i : Fin m) => (c z.1 i).image (addr z.1 i)
  have valid (w : Ω) (he : early w = none) (i : Fin m) (j : Fin b) (hj : j ∈ c w i) :
      decode w (label w i) (addr w i j) = some (reps i j) := by
    have hx := (Finset.mem_filter.mp hj).2.resolve_left (by simp [he])
    simpa [addr,hx] using Classical.choose_spec hx
  have inj (w : Ω) (he : early w = none) (i : Fin m) : Set.InjOn (addr w i) (c w i) := by
    intro j hj l hl eq
    have h1 := valid w he i j hj
    rw [eq,valid w he i l hl] at h1
    exact within i (Option.some.inj h1).symm
  have hg (i : Fin m) : (24:ℝ)/25 ≤ p.mass (fun w => i ∈ good w) := by
    have h := covered_fraction p hb (fun w => c w i) ((1:ℝ)/100)
      (fun j => by simpa only [c, Finset.mem_filter, Finset.mem_univ, true_and] using coverage i j)
    simpa [good] using (show (24:ℝ)/25 ≤ p.mass
      (fun w => 3*(b:ℝ)/4 ≤ ((c w i).card : ℝ)) by linarith)
  have hs := bin_probabilities p good label η hash
  have ht : 0 < t := by dsimp [t]; exact_mod_cast Fintype.card_pos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsingle (i : Fin m) :
      ((24:ℝ)/25/t ≤ (HashMoments.withUniformLabel p).mass (fun w => i ∈ sel w)) ∧
      ((HashMoments.withUniformLabel p).mass (fun w => i ∈ sel w) ≤ 1/t) := by
    dsimp only [sel]
    rw [hs.1 i]
    refine ⟨div_le_div_of_nonneg_right (hg i) ht.le, div_le_div_of_nonneg_right ?_ ht.le⟩
    calc
      _ ≤ p.mass (fun _ => True) := mass_mono p _ _ (fun _ _ => trivial)
      _ = 1 := by simp [Law.mass, Law.restricted, Law.expect_const]
  have selected (w : Ω × T) (i : Fin m) (hi : i ∈ sel w) :
      3*(b:ℝ)/4 ≤ ((c w.1 i).card : ℝ) ∧ label w.1 i = w.2 := by
    obtain ⟨hg,hlabel⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp hg).2,hlabel⟩
  apply dense_trial (HashMoments.withUniformLabel (T:=T) p) sel (24/25/t) (1/t) (η/t)
    (by positivity) (by positivity) (by positivity)
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) hsingle hs.2 budget
    (fun w => early w.1) (fun w => decode w.1 w.2) key (fun w => earlySound w.1) group
  · intro z he i hi
    have hcard := (selected z i hi).1
    have hn : 3*b ≤ 4*(c z.1 i).card := by
      exact_mod_cast (show (3:ℝ)*b ≤ 4*(c z.1 i).card by linarith)
    unfold group
    rw [Finset.card_image_of_injOn (inj z.1 he i)]
    omega
  · intro z he i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,hs,hsx⟩ := Finset.mem_image.mp hx
    obtain ⟨r,hr,hrx⟩ := Finset.mem_image.mp hy
    have h1 := valid z.1 he i s hs
    have h2 := valid z.1 he j r hr
    rw [(selected z i hi).2,hsx] at h1
    rw [(selected z j hj).2,hrx,h1] at h2
    exact hij (different ((ownKey i s).symm.trans
      ((congrArg key (Option.some.inj h2)).trans (ownKey j r))))
  · intro z he i hi x hx y hy hne
    obtain ⟨s,hs,hsx⟩ := Finset.mem_image.mp hx
    obtain ⟨r,hr,hry⟩ := Finset.mem_image.mp hy
    refine ⟨reps i s,reps i r,?_,?_,?_,(ownKey i s).trans (ownKey i r).symm⟩
    · simpa only [(selected z i hi).2,hsx] using valid z.1 he i s hs
    · simpa only [(selected z i hi).2,hry] using valid z.1 he i r hr
    · intro heq
      have hh := within i heq
      exact hne (hsx.symm.trans ((congrArg (addr z.1 i) hh).trans hry))

end
end PESS.PaperBirthday
