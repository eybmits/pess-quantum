import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
For a pair of representations, A and B send row coefficients to their
linear combinations of the two matrices. The vector e sums all rows.
Every block level E contains e. All dimensions below are over the same field.
-/

namespace PESS.SparseProjection

open Module Submodule
noncomputable section

variable {K U W : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

/-- First projection of the pairs (x, x + c • e) with A x = B (x + c • e). -/
def constraints (A B : U →ₗ[K] W) (e : U) : Submodule K U :=
  (K ∙ B e).comap (A - B)

/-- The two rows on which exact equality is imposed. -/
def exactSpace (A B : U →ₗ[K] W) (e : U) : Submodule K W :=
  (K ∙ A e) ⊔ (K ∙ B e)

theorem mem_constraints (A B : U →ₗ[K] W) (e x : U) :
    x ∈ constraints A B e ↔ ∃ c : K, A x = B (x + c • e) := by
  rw [constraints, mem_comap, mem_span_singleton]
  simp only [LinearMap.sub_apply, map_add, map_smul, eq_sub_iff_add_eq]
  simp only [add_comm (B x), eq_comm]

theorem unique_lift (A B : U →ₗ[K] W) (e x : U) (hne : B e ≠ 0)
    (hx : x ∈ constraints A B e) :
    ∃! c : K, A x = B (x + c • e) := by
  obtain ⟨c, hc⟩ := (mem_constraints A B e x).mp hx
  refine ⟨c, hc, ?_⟩
  intro b hb
  simp only [map_add, map_smul] at hc hb
  exact smul_left_injective K hne (add_left_cancel (hb.symm.trans hc))

variable [FiniteDimensional K U] [FiniteDimensional K W]

/-- Dimension of the projected dependencies at this level. -/
def r (A B : U →ₗ[K] W) (e : U) (E : Submodule K U) : ℕ :=
  finrank K (E ⊓ constraints A B e : Submodule K U)

/-- Rank contributed by this level after imposing the two exact rows. -/
def levelRank (A B : U →ₗ[K] W) (e : U) (E : Submodule K U) : ℕ :=
  finrank K ((E.map (A - B)).map (exactSpace A B e).mkQ)

omit [FiniteDimensional K W] in
private theorem restricted (f : U →ₗ[K] W) (E : Submodule K U) :
    finrank K (E.map f) + finrank K (E ⊓ f.ker : Submodule K U) = finrank K E := by
  have h := (f.domRestrict E).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq E (comap E.subtype f.ker), map_comap_subtype] at h
  exact h

private theorem combined (f : U →ₗ[K] W) (E : Submodule K U) (L : Submodule K W) :
    finrank K (E.map f ⊔ L : Submodule K W) + finrank K (E ⊓ L.comap f : Submodule K U)
      = finrank K E + finrank K L := by
  have h := (E.map f).finrank_sup_add_finrank_inf_eq L
  rw [map_inf_eq_map_inf_comap] at h
  have a := restricted f E
  have c := restricted f (E ⊓ L.comap f)
  rw [inf_assoc, inf_eq_right.mpr (LinearMap.ker_le_comap f)] at c
  omega

private theorem modulo (D L : Submodule K W) :
    finrank K (D.map L.mkQ) + finrank K L = finrank K (D ⊔ L : Submodule K W) := by
  have a := restricted L.mkQ D
  rw [ker_mkQ] at a
  have h := D.finrank_sup_add_finrank_inf_eq L
  omega

omit [FiniteDimensional K U] [FiniteDimensional K W] in
private theorem insert_exact (A B : U →ₗ[K] W) (e : U) (E : Submodule K U)
    (he : e ∈ E) :
    E.map (A - B) ⊔ exactSpace A B e = E.map (A - B) ⊔ (K ∙ B e) := by
  unfold exactSpace
  apply le_antisymm
  · apply sup_le le_sup_left
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr ?_) le_sup_right
    exact mem_sup.mpr ⟨(A - B) e, mem_map.mpr ⟨e, he, rfl⟩,
      B e, mem_span_singleton_self _, by simp⟩
  · exact sup_le le_sup_left (le_trans le_sup_right le_sup_right)

/-- With nonzero second total, that total and the level span k + 1 - r
dimensions in all. This identity includes both dependent and independent totals. -/
theorem rank_identity (A B : U →ₗ[K] W) (e : U) (E : Submodule K U)
    (hne : B e ≠ 0) (he : e ∈ E) :
    levelRank A B e E + finrank K (exactSpace A B e) + r A B e E =
      finrank K E + 1 := by
  have h := combined (A - B) E (K ∙ B e)
  rw [finrank_span_singleton hne] at h
  have k := modulo (E.map (A - B)) (exactSpace A B e)
  rw [insert_exact A B e E he] at k
  unfold r levelRank constraints
  rw [k]
  exact h

/-- The root contributes no new row after the two exact rows. -/
theorem root_identity (A B : U →ₗ[K] W) (e : U) (hne : B e ≠ 0) :
    r A B e (K ∙ e) + finrank K (exactSpace A B e) = 2 := by
  have he : e ≠ 0 := by
    intro h
    apply hne
    rw [h, map_zero]
  have sub : (K ∙ e).map (A - B) ≤ exactSpace A B e := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, LinearMap.sub_apply]
    apply Submodule.smul_mem
    exact Submodule.sub_mem _
      ((show K ∙ A e ≤ exactSpace A B e from le_sup_left) (mem_span_singleton_self _))
      ((show K ∙ B e ≤ exactSpace A B e from le_sup_right) (mem_span_singleton_self _))
  have a := rank_identity A B e (K ∙ e) hne (mem_span_singleton_self _)
  rw [finrank_span_singleton he, levelRank] at a
  have h := modulo ((K ∙ e).map (A - B)) (exactSpace A B e)
  rw [sup_eq_right.mpr sub] at h
  omega

/-- Additive form of the congruence rank formula k - 1 - r + b. -/
theorem level_identity (A B : U →ₗ[K] W) (e : U) (E : Submodule K U)
    (hne : B e ≠ 0) (he : e ∈ E) :
    levelRank A B e E + r A B e E + 1 = finrank K E + r A B e (K ∙ e) := by
  have a := rank_identity A B e E hne he
  have b := root_identity A B e hne
  omega

omit [FiniteDimensional K W] in
theorem r_bounds (A B : U →ₗ[K] W) (e : U) (E : Submodule K U) :
    r A B e E ≤ finrank K E := by
  exact Submodule.finrank_mono inf_le_left

omit [FiniteDimensional K W] in
/-- Each increment is between zero and the difference in block counts. -/
theorem increment (A B : U →ₗ[K] W) (e : U) {P E : Submodule K U} (hp : P ≤ E) :
    r A B e P ≤ r A B e E ∧
      r A B e E + finrank K P ≤ r A B e P + finrank K E := by
  unfold r
  refine ⟨Submodule.finrank_mono (inf_le_inf hp le_rfl), ?_⟩
  have h := (E ⊓ constraints A B e : Submodule K U).finrank_sup_add_finrank_inf_eq P
  rw [inf_right_comm, inf_eq_right.mpr hp] at h
  have g : (E ⊓ constraints A B e : Submodule K U) ⊔ P ≤ E := sup_le inf_le_left hp
  have k := Submodule.finrank_mono g
  omega

omit [FiniteDimensional K W] in
/-- If the sibling-difference map has kernel P, its restricted rank is the
increment from P to E. The same proof covers any parent and child levels. -/
theorem sibling_rank {Z : Type} [AddCommGroup Z] [Module K Z]
    (A B : U →ₗ[K] W) (e : U) {P E : Submodule K U} (hp : P ≤ E)
    (f : U →ₗ[K] Z) (hf : f.ker = P) :
    finrank K ((E ⊓ constraints A B e : Submodule K U).map f) + r A B e P =
      r A B e E := by
  have h := restricted f (E ⊓ constraints A B e)
  rw [hf, inf_right_comm, inf_eq_right.mpr hp] at h
  exact h

/-- Every sixteen-row profile fits the five finite ranges enumerated by
`SixteenBudget.all_ranks`. The hypotheses specify the ranks and nesting of
the four levels below the root. -/
theorem rank_profile (A B : U →ₗ[K] W) (e : U) (hne : B e ≠ 0)
    (E₀ E₁ E₂ E₃ : Submodule K U)
    (h₁ : E₁ ≤ E₀) (h₂ : E₂ ≤ E₁) (h₃ : E₃ ≤ E₂) (h₄ : e ∈ E₃)
    (d₀ : finrank K E₀ = 16) (d₁ : finrank K E₁ = 8)
    (d₂ : finrank K E₂ = 4) (d₃ : finrank K E₃ = 2) :
    ∃ (b i : Fin 2) (l : Fin 3) (m : Fin 5) (n : Fin 9),
      b.val + finrank K (exactSpace A B e) = 2 ∧
      r A B e (K ∙ e) = b.val ∧
      r A B e E₃ = b.val + i.val ∧
      r A B e E₂ = b.val + i.val + l.val ∧
      r A B e E₁ = b.val + i.val + l.val + m.val ∧
      r A B e E₀ = b.val + i.val + l.val + m.val + n.val := by
  have he : e ≠ 0 := by
    intro h
    apply hne
    rw [h, map_zero]
  have d₄ : finrank K (K ∙ e) = 1 := finrank_span_singleton he
  have rb := r_bounds A B e (K ∙ e)
  have i₄ := increment A B e ((span_singleton_le_iff_mem _ _).mpr h₄)
  have i₃ := increment A B e h₃
  have i₂ := increment A B e h₂
  have i₁ := increment A B e h₁
  refine ⟨⟨r A B e (K ∙ e), by omega⟩,
    ⟨r A B e E₃ - r A B e (K ∙ e), by omega⟩,
    ⟨r A B e E₂ - r A B e E₃, by omega⟩,
    ⟨r A B e E₁ - r A B e E₂, by omega⟩,
    ⟨r A B e E₀ - r A B e E₁, by omega⟩,
    root_identity A B e hne, rfl, ?_⟩
  simp only
  omega

section Blocks

variable (K)
variable {t d : ℕ}

private theorem positive_width (h : t * d = 16) : 0 < d := by
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h', Nat.mul_zero] at h
  contradiction

/-- Block containing a zero-based row index. -/
def blockIndex (h : t * d = 16) (j : Fin 16) : Fin t :=
  ⟨j.val / d, (Nat.div_lt_iff_lt_mul (positive_width h)).mpr (h.symm ▸ j.isLt)⟩

/-- First row of a block. -/
def firstRow (h : t * d = 16) (i : Fin t) : Fin 16 :=
  ⟨i.val * d, by rw [← h]; exact Nat.mul_lt_mul_of_pos_right i.isLt (positive_width h)⟩

@[simp] theorem index_first (h : t * d = 16) (i : Fin t) :
    blockIndex h (firstRow h i) = i :=
  Fin.ext (Nat.mul_div_cancel i.val (positive_width h))

def repeatBlocks (h : t * d = 16) : (Fin t → K) →ₗ[K] (Fin 16 → K) where
  toFun x j := x (blockIndex h j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coefficients constant on each of t successive blocks of width d. -/
def blocks (t d : ℕ) (h : t * d = 16) : Submodule K (Fin 16 → K) :=
  (repeatBlocks K h).range

theorem block_dimension (h : t * d = 16) : finrank K (blocks K t d h) = t := by
  have inj : Function.Injective (repeatBlocks K h) := by
    intro x y he
    funext i
    have e : x (blockIndex h (firstRow h i)) = y (blockIndex h (firstRow h i)) :=
      congrFun he (firstRow h i)
    simpa using e
  rw [blocks, LinearMap.finrank_range_of_inj inj, finrank_pi, Fintype.card_fin]

theorem ones_mem (h : t * d = 16) : (fun _ => (1 : K)) ∈ blocks K t d h :=
  ⟨fun _ => 1, rfl⟩

theorem parent_le (h : 2 * t * d = 16) (p : t * (d * 2) = 16) :
    blocks K t (d * 2) p ≤ blocks K (2 * t) d h := by
  rintro _ ⟨x, rfl⟩
  let halve (i : Fin (2 * t)) : Fin t :=
    ⟨i.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
  refine ⟨fun i => x (halve i), ?_⟩
  funext j
  exact congrArg x (Fin.ext (Nat.div_div_eq_div_mul j.val d 2))

/-- Subtract each parent's first coefficient throughout the parent. For
coefficients constant on children, this gives zero in the first child and
repeats the sibling difference in the second. -/
def differences (h : t * d = 16) : (Fin 16 → K) →ₗ[K] (Fin 16 → K) where
  toFun x j := x j - x (firstRow h (blockIndex h j))
  map_add' x y := by funext j; simp only [Pi.add_apply, add_sub_add_comm]
  map_smul' c x := by funext j; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem kernel_differences (h : t * d = 16) :
    (differences K h).ker = blocks K t d h := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    refine ⟨fun i => x (firstRow h i), ?_⟩
    funext j
    exact (sub_eq_zero.mp (show x j - x (firstRow h (blockIndex h j)) = 0 from
      congrFun hx j)).symm
  · rintro ⟨y, rfl⟩
    funext j
    change y (blockIndex h j) - y (blockIndex h (firstRow h (blockIndex h j))) = 0
    rw [index_first, sub_self]

variable {K} (A B : (Fin 16 → K) →ₗ[K] W)

omit [FiniteDimensional K W] in
theorem block_sibling_rank (h : 2 * t * d = 16) (p : t * (d * 2) = 16) :
    finrank K ((blocks K (2 * t) d h ⊓ constraints A B 1 :
        Submodule K (Fin 16 → K)).map (differences K p)) +
      r A B 1 (blocks K t (d * 2) p) = r A B 1 (blocks K (2 * t) d h) :=
  sibling_rank A B 1 (parent_le K h p) (differences K p) (kernel_differences K p)

/-- The actual block spaces satisfy all hypotheses of the profile theorem. -/
theorem sixteen_ranks (hne : B 1 ≠ 0) :
    ∃ (b i : Fin 2) (l : Fin 3) (m : Fin 5) (n : Fin 9),
      b.val + finrank K (exactSpace A B 1) = 2 ∧
      r A B 1 (K ∙ (1 : Fin 16 → K)) = b.val ∧
      r A B 1 (blocks K 2 8 rfl) = b.val + i.val ∧
      r A B 1 (blocks K 4 4 rfl) = b.val + i.val + l.val ∧
      r A B 1 (blocks K 8 2 rfl) = b.val + i.val + l.val + m.val ∧
      r A B 1 (blocks K 16 1 rfl) = b.val + i.val + l.val + m.val + n.val := by
  apply rank_profile A B 1 hne (blocks K 16 1 rfl) (blocks K 8 2 rfl)
    (blocks K 4 4 rfl) (blocks K 2 8 rfl)
  · exact parent_le K (t := 8) (d := 1) rfl rfl
  · exact parent_le K (t := 4) (d := 2) rfl rfl
  · exact parent_le K (t := 2) (d := 4) rfl rfl
  · exact ones_mem K (t := 2) (d := 8) rfl
  all_goals exact block_dimension K _

end Blocks

section Lifts

/-- The full lift data are retained when fixing a projection for counting. -/
def lifts (A B : U →ₗ[K] W) (e : U) : Set (U × K) :=
  {p | A p.1 = B (p.1 + p.2 • e)}

omit [FiniteDimensional K U] [FiniteDimensional K W] in
theorem fixed_fibre (A A' B : U →ₗ[K] W) (e x : U)
    (h : lifts A B e = lifts A' B e) (hx : x ∈ constraints A B e) : A x = A' x := by
  obtain ⟨c, hc⟩ := (mem_constraints A B e x).mp hx
  have hc' : (x, c) ∈ lifts A' B e := h ▸ (show (x, c) ∈ lifts A B e from hc)
  exact hc.trans (Eq.symm hc')

omit [FiniteDimensional K U] in
/-- Each paired column imposes one equation. The set of column types present
determines the relation, independently of the number and order of columns. -/
theorem finite_lifts {C : Type} [Finite C] (a b : C → U → K) (e : U) :
    ∃ F : Set (Set (U × K)), F.Finite ∧
      ∀ {ι : Type} (A B : U →ₗ[K] (ι → K)) (col : ι → C),
        (∀ x i, A x i = a (col i) x) → (∀ x i, B x i = b (col i) x) → lifts A B e ∈ F := by
  classical
  let relation (T : Set C) : Set (U × K) :=
    {p | ∀ c ∈ T, a c p.1 = b c (p.1 + p.2 • e)}
  refine ⟨Set.range relation, Set.finite_range _, ?_⟩
  intro ι A B col ha hb
  refine ⟨Set.range col, ?_⟩
  ext p
  constructor
  · intro h
    funext i
    rw [ha, hb]
    exact h (col i) (Set.mem_range_self i)
  · intro h c hc
    obtain ⟨i, rfl⟩ := hc
    rw [← ha, ← hb]
    exact congrFun h i

end Lifts

/-- Add free block coordinates one at a time until they span E modulo T. -/
theorem choose_free {ι : Type} (v : ι → U)
    (E T : Submodule K U) (hv : span K (Set.range v) = E) (hle : T ≤ E) :
    ∃ I : Finset ι, I.card + finrank K T ≤ finrank K E ∧
      ∀ D : Submodule K U, T ≤ D → (∀ i ∈ I, v i ∈ D) → E ≤ D := by
  classical
  by_cases he : T = E
  · subst T
    exact ⟨∅, by simp, fun _ h _ => h⟩
  have hex : ∃ i, v i ∉ T := by
    by_contra! h
    apply he
    apply le_antisymm hle
    rw [← hv, span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  obtain ⟨i, hi⟩ := hex
  let T' := T ⊔ (K ∙ v i)
  have ht : T' ≤ E := by
    refine sup_le hle ((span_singleton_le_iff_mem _ _).mpr ?_)
    rw [← hv]
    exact subset_span (Set.mem_range_self i)
  have hg : T < T' := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    exact hi ((span_singleton_le_iff_mem _ _).mp (le_trans le_sup_right h))
  have hd := Submodule.finrank_lt_finrank_of_lt hg
  obtain ⟨I, hc, h⟩ := choose_free v E T' hv ht
  refine ⟨insert i I, ?_, ?_⟩
  · have := Finset.card_insert_le i I
    omega
  · intro D hD hI
    exact h D (sup_le hD ((span_singleton_le_iff_mem _ _).mpr
      (hI i (Finset.mem_insert_self _ _))))
      (fun j hj => hI j (Finset.mem_insert_of_mem hj))
termination_by finrank K E - finrank K T
decreasing_by
  change finrank K E - finrank K T' < finrank K E - finrank K T
  have := Submodule.finrank_mono ht
  omega

omit [FiniteDimensional K W] in
/-- At a cut take P = ⊥. Below the cut take P to be the parent level.
Agreement on P and the selected free coordinates determines every child
sum for any pair in the same fibre. -/
theorem recover {ι : Type} (v : ι → U)
    (A B : U →ₗ[K] W) (e : U) (E P : Submodule K U)
    (hv : span K (Set.range v) = E) (hp : P ≤ E) :
    ∃ I : Finset ι, I.card + r A B e E + finrank K P ≤ finrank K E + r A B e P ∧
      ∀ A' : U →ₗ[K] W, lifts A B e = lifts A' B e →
        (∀ x ∈ P, A x = A' x) → (∀ i ∈ I, A (v i) = A' (v i)) →
        ∀ x ∈ E, A x = A' x := by
  obtain ⟨I, hc, h⟩ := choose_free v E ((E ⊓ constraints A B e) ⊔ P) hv (sup_le inf_le_left hp)
  refine ⟨I, ?_, ?_⟩
  · have a := (E ⊓ constraints A B e : Submodule K U).finrank_sup_add_finrank_inf_eq P
    rw [inf_right_comm, inf_eq_right.mpr hp] at a
    unfold r
    omega
  · intro A' hl hP hI x hx
    have le : E ⊓ constraints A B e ≤ A.eqLocus A' :=
      fun y hy => fixed_fibre A A' B e y hl hy.2
    exact h (A.eqLocus A') (sup_le le (fun y hy => hP y hy)) hI hx

/-- The block indicators give precisely the needed spanning family. -/
theorem indicator_span (K : Type) [Field K] {t d : ℕ} (h : t * d = 16) :
    span K (Set.range ((repeatBlocks K h) ∘ (Pi.basisFun K (Fin t)))) = blocks K t d h := by
  rw [Set.range_comp, ← map_span, Basis.span_eq, Submodule.map_top, blocks]

#print axioms unique_lift
#print axioms fixed_fibre
#print axioms finite_lifts
#print axioms level_identity
#print axioms block_sibling_rank
#print axioms sixteen_ranks
#print axioms recover
#print axioms indicator_span
end
end PESS.SparseProjection
