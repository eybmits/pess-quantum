import Analysis.CarryDeficit

/-! Explicit witness recovery from modular collisions of the prefix. -/
namespace PESS.IntegerLift
open scoped BigOperators
open IntegerStructure CarryDeficit
variable {l k : ℕ}

def joined (s : Finset (Fin l)) (v : Finset (Fin k)) : Finset (Fin (l+k)) :=
  s.map (Fin.castAddEmb k) ∪ v.map (Fin.natAddEmb l)

private theorem separate (i : Fin l) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd l j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = l+j.val at hv
  omega

theorem joined_left (s : Finset (Fin l)) (v : Finset (Fin k)) (i : Fin l) :
    Fin.castAdd k i ∈ joined s v ↔ i ∈ s := by
  change (Fin.castAddEmb k) i ∈ joined s v ↔ i ∈ s
  rw [joined,Finset.mem_union,Finset.mem_map' (Fin.castAddEmb k)]
  constructor
  · rintro (hi|hv)
    · exact hi
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      exact False.elim (separate i j hj.symm)
  · exact Or.inl

theorem different {s t : Finset (Fin l)} (h : s ≠ t) (v w : Finset (Fin k)) :
    joined s v ≠ joined t w := by
  intro e; apply h; ext i
  rw [← joined_left s v i, ← joined_left t w i,e]

def input (a : Fin l → ℕ) (w : ℕ → ℕ) : Fin (l+k) → ℕ :=
  Fin.addCases a (fun j : Fin k => w j)

theorem joined_sum (a : Fin l → ℕ) (w : ℕ → ℕ) (s : Finset (Fin l)) (v : Finset (Fin k)) :
    value (input a w) (joined s v) = value a s + ∑ j ∈ v, w (j:ℕ) := by
  have hd : Disjoint (s.map (Fin.castAddEmb k)) (v.map (Fin.natAddEmb l)) := by
    apply Finset.disjoint_left.mpr
    rintro b hb hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
    exact separate i j hj.symm
  simp [value,joined,Finset.sum_union hd,Finset.sum_map,input]

theorem before_sum (w : ℕ → ℕ) (j : Fin k) :
    ((∑ i ∈ Finset.Iio j, w (i:ℕ) : ℕ):ℤ) = partialWeight w j := by
  unfold partialWeight
  rw [Nat.cast_sum]
  calc
    _ = ∑ i ∈ (Finset.Iio j).map Fin.valEmbedding, (w i:ℤ) :=
      (Finset.sum_map (Finset.Iio j) Fin.valEmbedding (fun i => (w i:ℤ))).symm
    _ = _ := by rw [Fin.map_valEmbedding_Iio,Nat.Iio_eq_range]

private theorem remainder_cases {u v q : ℕ} (hu : u < 2*q) (hv : v < 2*q)
    (h : u%q=v%q) : u=v ∨ u+q=v ∨ v+q=u := by
  have split (x : ℕ) (hx : x < 2*q) : x%q = if x<q then x else x-q := by
    split <;> rename_i H
    · exact Nat.mod_eq_of_lt H
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [split u hu, split v hv] at h
  split at h <;> split at h <;> omega

/-- Given one position attaining the minimum carry, this decoder uses the two
prefix masks and their weights. Its result is a pair of subsets of the original
l+k indices. -/
def recover (a : Fin l → ℕ) (j : Fin k) (s t : Finset (Fin l)) :
    Finset (Fin (l+k)) × Finset (Fin (l+k)) :=
  if value a s = value a t then (joined s ∅,joined t ∅)
  else if value a s < value a t then (joined s {j},joined t (Finset.Iio j))
  else (joined s (Finset.Iio j),joined t {j})

theorem recover_correct (a : Fin l → ℕ) (w : ℕ → ℕ) (q : ℕ) (j : Fin k)
    (hc : carry w j = (q:ℤ)) (htot : total a < 2*q)
    {s t : Finset (Fin l)} (hst : s ≠ t) (hmod : value a s % q = value a t % q) :
    let out := recover a j s t
    out.1 ≠ out.2 ∧ value (input a w) out.1 = value (input a w) out.2 := by
  have ub (p : Finset (Fin l)) : value a p < 2*q := lt_of_le_of_lt
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ p) (by simp)) htot
  have hf := remainder_cases (ub s) (ub t) hmod
  have hbefore := before_sum w j
  have carryEq : (w j:ℤ) - partialWeight w j = q := hc
  dsimp only [recover]
  split <;> rename_i h
  · exact ⟨different hst _ _,by simpa [joined_sum] using h⟩
  · split <;> rename_i hv
    · refine ⟨different hst _ _,?_⟩
      simp only [joined_sum, Finset.sum_singleton]
      omega
    · refine ⟨different hst _ _,?_⟩
      simp only [joined_sum, Finset.sum_singleton]
      omega

/-- Both branches of the small-distance reduction. The minimum-carry branch also
exposes the strengthened quantitative deficit bound used for the window sampler.
Every colliding pair for the selected modulus is transported to the original input. -/
theorem kernel {l k : ℕ} (a : Fin l → ℕ) (ha : Monotone a) (w : ℕ → ℕ)
    (hsmall : 8*(distance a + tailDistance (2^l) w k) ≤ 2^l)
    (hlarge : 2^l < 16*(distance a + tailDistance (2^l) w k))
    (hp : (total a:ℤ)+partialWeight w k+1 < (2:ℤ)^l*2^k) :
    ∃ (q : ℕ) (lift : Finset (Fin l) → Finset (Fin l) →
                      Finset (Fin (l+k)) × Finset (Fin (l+k))),
      0 < q ∧ q < 2^l ∧
      (0 ≤ spanError a → (2:ℤ)^l*(2^l) <
        48*((l:ℤ)+k)*((2:ℤ)^l*2^k)*(residueDeficit a q:ℤ)) ∧
      ∀ s t, s ≠ t → value a s % q = value a t % q →
        (lift s t).1 ≠ (lift s t).2 ∧ value (input a w) (lift s t).1 = value (input a w) (lift s t).2 := by
  by_cases he : spanError a < 0
  · let q := total a+1
    have hq : q < 2^l := by
      unfold spanError at he
      dsimp [q]; exact_mod_cast (show (total a:ℤ)+1 < (2:ℤ)^l by omega)
    refine ⟨q,(fun s t => (joined s ∅,joined t ∅)),by dsimp [q]; omega,hq,by omega,?_⟩
    intro s t hst hm
    have hb (v : Finset (Fin l)) : value a v < q :=
      Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ v) (by simp))
    rw [Nat.mod_eq_of_lt (hb s),Nat.mod_eq_of_lt (hb t)] at hm
    exact ⟨different hst _ _,by simpa [joined_sum] using hm⟩
  · have hk : 0 < k := by
      by_contra! hz
      obtain rfl := Nat.eq_zero_of_le_zero hz
      simp [partialWeight] at hp; unfold spanError at he; omega
    let q := (minCarry w k hk).toNat
    obtain ⟨hq,hqQ,hF⟩ := minimum_carry_deficit a ha w hk hsmall hlarge (by omega) hp
    obtain ⟨⟨j,hj,hc⟩,_⟩ := minCarry_spec w k hk
    have pos : 0 < q := hq
    have cast : (q:ℤ) = minCarry w k hk := by dsimp [q] at pos ⊢; omega
    have Hb := (abs_le.mp (abs_carry (Q:=(2:ℤ)^l) (w:=w) hj)).1
    rw [hc,← cast] at Hb
    have Habs := Finset.abs_sum_le_sum_abs (offset a) Finset.univ
    rw [sum_offset] at Habs
    change |spanError a| ≤ distance a at Habs
    have E := (abs_le.mp Habs).2
    unfold spanError at E
    have hd : 0 ≤ distance a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have ht : 0 ≤ tailDistance ((2:ℤ)^l) w k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have tot : total a < 2*q := by
      exact_mod_cast (show (total a:ℤ) < 2*q by omega)
    let j' : Fin k := ⟨j,hj⟩
    refine ⟨q,recover a j',hq,hqQ,fun _ => hF,?_⟩
    intro s t hst hm
    exact recover_correct a w q j' (hc.trans cast.symm) tot hst hm
end PESS.IntegerLift
