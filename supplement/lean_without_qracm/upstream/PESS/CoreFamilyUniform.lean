module

public import PESS.CoreFamilyConstruction

@[expose] public section

open scoped BigOperators

namespace PESS.CoreFamilyUniform

open PESS.CarryCore PESS.MixedRadix PESS.KernelStructure PESS.KernelDomain
open PESS.StabilityFourier PESS.StabilityProfile PESS.CorePartition

variable {m : ℕ}

inductive Plan (d : Fin m → ℕ) where
  | full
  | split (i : Fin m) (b : Scale d i)

def Good (d a : Fin m → ℕ) : Plan d → Prop
  | .full => (boxPopulation d : ℤ) < 32 * A d a
  | .split i b => 8 * A d a ≤ ((place d i * b.t : ℕ) : ℤ) ∧
      ((place d i * b.t : ℕ) : ℤ) < 16 * A d a ∧ 2 ≤ blockCount d i b

/-- The actual visible-arithmetic family plan. The full-box fallback handles
both small input populations and the exact one-block corner case. -/
def construct (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h) (hA : 1 ≤ A d a) :
    {p : Plan d // Good d a p} := by
  let E := (A d a).toNat
  have hEcast : (E : ℤ) = A d a := Int.toNat_of_nonneg (by omega)
  have hE : 1 ≤ E := by omega
  by_cases hs : boxPopulation d < 8 * E
  · refine ⟨.full, ?_⟩
    change (boxPopulation d : ℤ) < 32 * A d a
    have hz : (boxPopulation d : ℤ) < 8 * (E : ℤ) := by exact_mod_cast hs
    rw [hEcast] at hz
    omega
  · cases m with
    | zero =>
        have hN : boxPopulation d = 1 := by simp [boxPopulation]
        omega
    | succ n =>
        have hN : 8 * E ≤ boxPopulation d := by omega
        let i := firstCrossing d (8 * E) hN
        have hP : 0 < place d i := place_positive d (fun h => le_trans (by decide) (hd h)) i
        have hbefore := firstCrossing_before d (8 * E) hN (by omega)
        have hreach := firstCrossing_reaches d (8 * E) hN
        change place d i < 8 * E at hbefore
        change 8 * E ≤ place d i * d i at hreach
        let t := crossingDigits (8 * E) (place d i)
        obtain ⟨ht2, htd, hLlo, hLhi⟩ := crossingDigits_bounds (8 * E) (place d i) (d i) hP hbefore hreach
        change 2 ≤ t at ht2
        change t ≤ d i at htd
        change 8 * E ≤ place d i * t at hLlo
        change place d i * t < 8 * E + place d i at hLhi
        let b := scale d i t (by omega) htd
        have hlo : 8 * A d a ≤ ((place d i * b.t : ℕ) : ℤ) := by
          change 8 * A d a ≤ ((place d i * t : ℕ) : ℤ)
          have hz : 8 * (E : ℤ) ≤ ((place d i * t : ℕ) : ℤ) := by exact_mod_cast hLlo
          rwa [hEcast] at hz
        have hhi : ((place d i * b.t : ℕ) : ℤ) < 16 * A d a := by
          change ((place d i * t : ℕ) : ℤ) < 16 * A d a
          have hn : place d i * t < 16 * E := by omega
          have hz : ((place d i * t : ℕ) : ℤ) < 16 * (E : ℤ) := by exact_mod_cast hn
          rwa [hEcast] at hz
        by_cases hk : blockCount d i b = 1
        · refine ⟨.full, ?_⟩
          change (boxPopulation d : ℤ) < 32 * A d a
          have hsmall := PESS.CoreFamilyConstruction.one_block_size d
            (fun h => le_trans (by decide) (hd h)) i b hk
          have hz : (boxPopulation d : ℤ) < 2 * ((place d i * b.t : ℕ) : ℤ) := by exact_mod_cast hsmall
          omega
        · refine ⟨.split i b, hlo, hhi, ?_⟩
          have hp := PESS.CoreFamilyConstruction.blockCount_pos d (fun h => le_trans (by decide) (hd h)) i b
          omega

abbrev Tag {d : Fin m → ℕ} (p : Plan d) :=
  match p with
  | .full => Unit
  | .split _ _ => PESS.CoreFamilyConstruction.Tag m

instance tagFintype {d : Fin m → ℕ} (p : Plan d) : Fintype (Tag p) := by
  cases p <;> infer_instance

instance tagDecidableEq {d : Fin m → ℕ} (p : Plan d) : DecidableEq (Tag p) := by
  cases p <;> infer_instance

def tags {d : Fin m → ℕ} (p : Plan d) : Finset (Tag p) :=
  match p with
  | .full => Finset.univ
  | .split i b => PESS.CoreFamilyConstruction.tags d i b

abbrev Input {d : Fin m → ℕ} (p : Plan d) (tag : Tag p) :=
  match p with
  | .full => DigitBox d
  | .split i b => PESS.CoreFamilyConstruction.Input d i b tag

instance inputFintype {d : Fin m → ℕ} (p : Plan d) (tag : Tag p) : Fintype (Input p tag) := by
  cases p <;> infer_instance

instance inputDecidableEq {d : Fin m → ℕ} (p : Plan d) (tag : Tag p) : DecidableEq (Input p tag) := by
  cases p with
  | full => infer_instance
  | split i b => cases tag <;> infer_instance

def key (d a : Fin m → ℕ) (p : Plan d) (tag : Tag p) : Input p tag → ℤ :=
  match p with
  | .full => fun x => weightedSum (fun h => (a h : ℤ)) x.val
  | .split i b => PESS.CoreFamilyConstruction.key d (fun h => (a h : ℤ)) i b tag

def lift (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h) (p : Plan d) (tag : Tag p)
    (htag : tag ∈ tags p) : Input p tag → DigitBox d :=
  match p with
  | .full => id
  | .split i b => PESS.CoreFamilyConstruction.lift d hd i b tag htag

theorem collision_lifts (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (p : Plan d) (tag : Tag p) (htag : tag ∈ tags p)
    (u v : Input p tag) (hne : u ≠ v) (heq : key d a p tag u = key d a p tag v) :
    lift d hd p tag htag u ≠ lift d hd p tag htag v ∧
      weightedSum (fun h => (a h : ℤ)) (lift d hd p tag htag u).val =
        weightedSum (fun h => (a h : ℤ)) (lift d hd p tag htag v).val := by
  cases p with
  | full => exact ⟨hne, heq⟩
  | split i b => exact PESS.CoreFamilyConstruction.collision_lifts d (fun h => (a h : ℤ)) hd i b tag htag u v hne heq

theorem family_card_bound (d : Fin m → ℕ) (p : Plan d) : (tags p).card ≤ m + 1 := by
  cases p with
  | full => simp [tags]
  | split i b => exact PESS.CoreFamilyConstruction.family_card_bound d i b

theorem all_populations_small (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (_hA : 1 ≤ A d a) (p : Plan d) (hp : Good d a p) (tag : Tag p) :
    (Fintype.card (Input p tag) : ℤ) < 64 * A d a := by
  cases p with
  | full =>
      change (Fintype.card (DigitBox d) : ℤ) < _
      rw [PESS.KernelDomain.digitBox_card]
      change (boxPopulation d : ℤ) < 32 * A d a at hp
      omega
  | split i b =>
      obtain ⟨hlo, hhi, hK⟩ := hp
      have hsmall := PESS.CoreFamilyConstruction.input_card_lt_four_blocks d
        (fun h => le_trans (by decide) (hd h)) i b tag
      have hz : (Fintype.card (Input (.split i b) tag) : ℤ) <
          4 * ((place d i * b.t : ℕ) : ℤ) := by exact_mod_cast hsmall
      omega

theorem full_density (AA N F : ℤ) (hA : 1 ≤ AA) (hAF : AA < 34 * F)
    (hFN : F ≤ N) : AA ^ 2 < 34 ^ 2 * N * F := by
  have hF : 0 < F := by omega
  have hN : 0 < N := by omega
  have hAN : AA < 34 * N := by omega
  have h1 := mul_lt_mul_of_pos_left hAN (show 0 < AA by omega)
  have h2 := mul_lt_mul_of_pos_left hAF (show 0 < 34 * N by omega)
  nlinarith

/-- A complete family theorem for the actual, uniformly constructed plan:
at least one returned product core has the required strict excess. -/
theorem exists_dense_core (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (hA : 1 ≤ A d a)
    (hF : A d a < 34 *
      (totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) : ℤ))
    (p : Plan d) (hp : Good d a p) :
    ∃ tag ∈ tags p,
      (A d a) ^ 2 < 34 ^ 2 * (boxPopulation d : ℤ) *
        (totalExcess (key d a p tag) : ℤ) := by
  cases p with
  | full =>
      refine ⟨(), Finset.mem_univ _, ?_⟩
      apply full_density _ _ _ hA hF
      have hh : totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) ≤ boxPopulation d := by
        unfold totalExcess excess
        rw [Finset.card_univ, PESS.KernelDomain.digitBox_card]
        exact Nat.sub_le _ _
      exact_mod_cast hh
  | split i b =>
      obtain ⟨hlo, hhi, hK⟩ := hp
      exact PESS.CoreFamilyConstruction.local_density_guarantee d a hd i b hA hF (by omega) hK

/-- Public endpoint: the computed family has at most `m+1` candidate
products, every population is `<64A`, every collision lifts, and one
candidate has excess strictly above `A²/(34²N)`. -/
theorem construct_specification (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (hA : 1 ≤ A d a)
    (hF : A d a < 34 *
      (totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) : ℤ)) :
    let p := (construct d a hd hA).val
    (tags p).card ≤ m + 1 ∧
    (∀ tag : Tag p, (Fintype.card (Input p tag) : ℤ) < 64 * A d a) ∧
    (∀ tag : Tag p, ∀ ht : tag ∈ tags p, ∀ u v : Input p tag,
      u ≠ v → key d a p tag u = key d a p tag v →
      lift d hd p tag ht u ≠ lift d hd p tag ht v ∧
      weightedSum (fun h => (a h : ℤ)) (lift d hd p tag ht u).val =
        weightedSum (fun h => (a h : ℤ)) (lift d hd p tag ht v).val) ∧
    ∃ tag ∈ tags p,
      (A d a) ^ 2 < 34 ^ 2 * (boxPopulation d : ℤ) * (totalExcess (key d a p tag) : ℤ) := by
  dsimp only
  refine ⟨family_card_bound d _, all_populations_small d a hd hA _ (construct d a hd hA).property,
    collision_lifts d a hd _, ?_⟩
  exact exists_dense_core d a hd hA hF _ (construct d a hd hA).property


/-- Every candidate domain is nonempty, including fallback and ragged cases. -/
theorem input_population_pos (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (p : Plan d) (tag : Tag p) : 0 < Fintype.card (Input p tag) := by
  cases p with
  | full =>
      change 0 < Fintype.card (DigitBox d)
      rw [PESS.KernelDomain.digitBox_card]
      exact PESS.StabilityOrdering.population_positive d (fun h => lt_of_lt_of_le (by decide) (hd h))
  | split i b =>
      change 0 < Fintype.card (PESS.CoreFamilyConstruction.Input d i b tag)
      rw [PESS.CoreFamilyConstruction.input_card]
      have hP := place_positive d hd i
      have hs := PESS.CorePartition.scale_sizes b
      have ht : 0 < b.t := b.t_pos
      have hsp : 0 < b.s := by omega
      cases tag <;> dsimp only <;> positivity

theorem excess_lt_population (d a : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (p : Plan d) (tag : Tag p) :
    totalExcess (key d a p tag) < Fintype.card (Input p tag) := by
  have hpop := input_population_pos d hd p tag
  have hex : (Finset.univ : Finset (Input p tag)).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ] using hpop
  have himage : 0 < (Finset.univ.image (key d a p tag)).card :=
    Finset.card_pos.mpr (hex.image _)
  unfold totalExcess excess
  rw [Finset.card_univ]
  omega

theorem lift_injective (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (p : Plan d) (tag : Tag p) (htag : tag ∈ tags p) :
    Function.Injective (lift d hd p tag htag) := by
  cases p with
  | full => exact Function.injective_id
  | split i b => exact PESS.CoreFamilyConstruction.lift_injective d hd i b tag htag

end PESS.CoreFamilyUniform
