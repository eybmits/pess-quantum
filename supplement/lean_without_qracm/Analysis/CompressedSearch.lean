import PESS.SearchBudget

/-! Searching compressed addresses with an exclusion. Certificates concern
the ideal marking predicate. Each half of the two-search experiment returns
an address and is checked against the original key. -/
namespace PESS.CompressedSearch
open scoped BigOperators
open SearchExecution SearchBudget
variable {X Y A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq Y]
variable (key : X → Y) (rd : Y → Option X → A → Option X)

def valid (v : Y) (skip : Option X) (i : A) : Bool :=
  ((rd v skip i).filter (fun x => decide (key x=v ∧ some x≠skip))).isSome

omit [Fintype X] [Fintype A] in
theorem valid_iff (v : Y) (skip : Option X) (i : A) :
    valid key rd v skip i = true ↔ ∃ x, rd v skip i=some x ∧ key x=v ∧ some x≠skip := by
  cases h : rd v skip i with
  | none => simp [valid,h]
  | some x => by_cases e : key x=v ∧ some x≠skip <;> simp [valid,h,e]

/-- Completeness allows returning a different allowed witness from the
one whose address was encoded. -/
def Covers := ∀ v skip, (∃ x, key x=v ∧ some x≠skip) → ∃ i, valid key rd v skip i=true

def colliding (x : X) := ∃ y, y≠x ∧ key y=key x

noncomputable def repeated : Finset X := by classical exact Finset.univ.filter (colliding key)

theorem excess_le_repeated :
    Fintype.card X - (Finset.univ.image key).card ≤ (repeated key).card := by
  classical
  let s := repeated key
  have unique : Set.InjOn key (↑sᶜ : Set X) := by
    intro x hx y _ e
    by_contra ne
    have hx' : x ∉ s := Finset.mem_compl.mp hx
    exact hx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y,Ne.symm ne,e.symm⟩)
  have h := Finset.card_image_of_injOn unique
  have sub : sᶜ.image key ⊆ Finset.univ.image key := Finset.image_subset_image (Finset.subset_univ _)
  have hle := Finset.card_le_card sub
  rw [h, Finset.card_compl] at hle
  change _ ≤ s.card
  omega

def pairMark (z : X × A) := valid key rd (key z.1) (some z.1) z.2

theorem excess_le_pairs (cover : Covers key rd) :
    Fintype.card X - (Finset.univ.image key).card ≤ markedCount (pairMark key rd) := by
  classical
  apply (excess_le_repeated key).trans
  have ex (x : {x // x ∈ repeated key}) : ∃ a, valid key rd (key x.val) (some x.val) a=true := by
    obtain ⟨y,ne,e⟩ := (Finset.mem_filter.mp x.property).2
    exact cover _ _ ⟨y,e,by simpa using ne⟩
  let f (x : {x // x ∈ repeated key}) : X × A := (x.val,(ex x).choose)
  have hf (x : {x // x ∈ repeated key}) : pairMark key rd (f x)=true := (ex x).choose_spec
  let g (x : {x // x ∈ repeated key}) : {z // z ∈ Finset.univ.filter (fun z => pairMark key rd z=true)} :=
    ⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf x⟩⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun z => z.val.1) h)
  simpa only [Fintype.card_coe,markedCount] using Fintype.card_le_of_injective g hg

variable [Nonempty X] [Nonempty A]

/-- Large-deficit branch with the executable integer-square-root cap. Covers
are the only input-sensitive hypothesis. Invalid results have weight zero. -/
theorem large (cover : Covers key rd) (F : ℕ) (hF : 0<F)
    (h : F ≤ Fintype.card X - (Finset.univ.image key).card) :
    let M := Fintype.card X * Fintype.card A
    let cap := rationalCap M F 1
    let w := cappedOutputWeight (pairMark key rd) cap
    (1:ℝ)/4 ≤ ∑ z, w z ∧ (cap:ℝ) ≤ 8*Real.sqrt ((M:ℝ)/F) ∧
      ∀ z, w z ≠ 0 → ∃ y, rd (key z.1) (some z.1) z.2=some y ∧ key y=key z.1 ∧ y≠z.1 := by
  classical
  let M := Fintype.card X * Fintype.card A
  have hm := h.trans (excess_le_pairs key rd cover)
  have hn : F≤M := by simpa [M] using hm.trans (markedCount_le _)
  have hx := rational_search_success (pairMark key rd) M F 1 (by simp [M]) hF (by decide)
    (by simpa using hn) (by simpa using (show (F:ℝ) ≤ markedCount (pairMark key rd) by exact_mod_cast hm))
  refine ⟨hx,by simpa only [mul_one] using (rationalCap_bounds M F 1 hF (by simpa using hn)).2,?_⟩
  intro z nz
  have hv : pairMark key rd z=true := Bool.eq_true_of_not_eq_false (fun hf => nz (cappedOutputWeight_invalid _ _ _ hf))
  obtain ⟨y,hy,hk,he⟩ := (valid_iff ..).mp hv
  exact ⟨y,hy,hk,by simpa using he⟩
end PESS.CompressedSearch
