import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Exact uniform-assignment probabilities from Appendix B. These statements
count finite fibers. The odd modulus can be composite. -/
namespace PESSAnalysis.RandomModularLaw
open scoped BigOperators

private def fiberEquivKer {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : G) :
    {z : G // f z = f x} ≃ f.ker where
  toFun z := ⟨z.val - x, by simp [AddMonoidHom.mem_ker, z.property]⟩
  invFun y := ⟨y.val + x, by simp [AddMonoidHom.mem_ker.mp y.property]⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp

/-- The uniform probability of an event is its number of assignments divided
by the number of all assignments. -/
noncomputable def fiberMass {G H : Type*} (f : G → H) (y : H) : ℚ :=
  (Nat.card {g : G // f g = y} : ℚ) / Nat.card G

private theorem fiber_mass_range {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (f : G →+ H) (y : H) (hy : y ∈ Set.range f) :
    fiberMass f y = 1/(Nat.card f.range : ℚ) := by
  obtain ⟨x,rfl⟩ := hy
  have h := AddSubgroup.card_ker_mul_card_range f
  have hcard := Nat.card_congr (fiberEquivKer f x)
  have hp : 0 < Nat.card G := Nat.card_pos
  have hp' : 0 < Nat.card f.range := Nat.card_pos
  unfold fiberMass
  rw [hcard]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  exact_mod_cast (by simpa using h : Nat.card f.ker * Nat.card f.range = 1*Nat.card G)

private theorem fiber_mass_surjective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    fiberMass f y = 1/(Nat.card H : ℚ) := by
  rw [fiber_mass_range f _ (hf y)]
  congr 2
  rw [f.range_eq_top_of_surjective hf]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

open Classical in
/-- Over a prime field, the attained fibers have exact probability p^(-rank).
This applies to any number of linear filters and to prescribed inconsistent
right hand sides, whose mass is zero. -/
theorem prime_filter_probability (p : ℕ) [Fact p.Prime] {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Module (ZMod p) G] [Module (ZMod p) H] [Finite G] [Finite H]
    (f : G →ₗ[ZMod p] H) (y : H) :
    fiberMass f y = if y ∈ Set.range f then 1/(p : ℚ)^(Module.finrank (ZMod p) f.range) else 0 := by
  classical
  by_cases h : y ∈ Set.range f
  · rw [ite_eq_left h]
    have he := fiber_mass_range f.toAddMonoidHom y h
    change fiberMass f y = 1/(Nat.card f.range : ℚ) at he
    rw [he, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Nat.cast_pow]
  · rw [ite_eq_right h]
    have : IsEmpty {g : G // f g = y} := ⟨fun z => h ⟨z.1,z.2⟩⟩
    simp [fiberMass]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def row (q : ℕ) (c : ι → ℤ) : (ι → ZMod q) →+ ZMod q where
  toFun w := ∑ i, (c i : ZMod q)*w i
  map_zero' := by simp
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]

private theorem row_single (q : ℕ) (c : ι → ℤ) (i : ι) (v : ZMod q) :
    row q c (Pi.single i v) = (c i : ZMod q)*v := by
  change ∑ j, (c j : ZMod q)*(Pi.single (M := fun _ : ι => ZMod q) i v j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

def paired (q : ℕ) (c d : ι → ℤ) := (row q c).prod (row q d)

def ternary (c : ι → ℤ) : Prop := ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1

/-- Integer relation formulation, equivalent to rational independence after
clearing denominators. -/
def independentRows (c d : ι → ℤ) : Prop :=
  ∀ a b : ℤ, (∀ i, a*c i + b*d i = 0) → a=0 ∧ b=0

omit [DecidableEq ι] in
private theorem supporting_minor (c d : ι → ℤ) (hi : independentRows c d) :
    ∃ i j, c i*d j - c j*d i ≠ 0 := by
  classical
  have hnon : ∃ i, c i ≠ 0 := by
    by_contra! h
    have := (hi 1 0 (by intro i; simp [h])).1
    omega
  obtain ⟨i,hc⟩ := hnon
  by_contra! h
  apply hc
  apply (hi (-(d i)) (c i) ?_).2
  intro j; have hj := h i j
  calc -(d i)*c j + c i*d j = c i*d j - c j*d i := by ring
       _ = 0 := hj

omit [Fintype ι] [DecidableEq ι] in
private theorem unit_minor (q : ℕ) (ho : Odd q) (c d : ι → ℤ) (hc : ternary c) (hd : ternary d)
    (i j : ι) (hij : c i*d j-c j*d i ≠ 0) :
    IsUnit ((c i : ZMod q)*(d j : ZMod q) - (c j : ZMod q)*(d i : ZMod q)) := by
  have h2 : IsUnit (2 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.mpr ho)
  have bound (a b : ℤ) (ha : a= -1 ∨ a=0 ∨ a=1) (hb : b= -1 ∨ b=0 ∨ b=1) :
      -1 ≤ a*b ∧ a*b ≤ 1 := by
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide
  have h₁ := bound _ _ (hc i) (hd j)
  have h₂ := bound _ _ (hc j) (hd i)
  have D : c i*d j-c j*d i = -2 ∨ c i*d j-c j*d i = -1 ∨
      c i*d j-c j*d i = 1 ∨ c i*d j-c j*d i = 2 := by omega
  have eqD : ((c i*d j-c j*d i : ℤ) : ZMod q) = (c i : ZMod q)*(d j : ZMod q) - (c j : ZMod q)*(d i : ZMod q) := by push_cast; rfl
  rw [← eqD]
  rcases D with h|h|h|h <;> rw [h] <;> norm_num <;> exact h2

theorem paired_surjective (q : ℕ) (ho : Odd q) (c d : ι → ℤ) (hc : ternary c) (hd : ternary d)
    (hi : independentRows c d) : Function.Surjective (paired q c d) := by
  obtain ⟨i,j,hij⟩ := supporting_minor c d hi
  obtain ⟨u,hu⟩ := unit_minor q ho c d hc hd i j hij
  let a : ZMod q := c i; let b : ZMod q := c j
  let e : ZMod q := d i; let f : ZMod q := d j
  have hunit : (a*f-b*e)*(↑u⁻¹ : ZMod q) = 1 := by rw [← hu]; exact u.mul_inv
  rintro ⟨x,y⟩
  let r := (↑u⁻¹ : ZMod q)*(f*x-b*y)
  let s := (↑u⁻¹ : ZMod q)*(a*y-e*x)
  refine ⟨Pi.single i r + Pi.single j s, ?_⟩
  apply Prod.ext
  · change row q c _ = x
    rw [map_add, row_single, row_single]
    change a*r+b*s = x
    calc a*r+b*s = ((a*f-b*e)*(↑u⁻¹ : ZMod q))*x := by dsimp [r,s]; ring
         _ = x := by rw [hunit,one_mul]
  · change row q d _ = y
    rw [map_add, row_single, row_single]
    change e*r+f*s = y
    calc e*r+f*s = ((a*f-b*e)*(↑u⁻¹ : ZMod q))*y := by dsimp [r,s]; ring
         _ = y := by rw [hunit,one_mul]

/-- The exact joint probability used in the high-digit and CRT second-moment
argument, including composite odd moduli. No modular uniformity is assumed. -/
theorem double_ternary_probability (q : ℕ) [NeZero q] (ho : Odd q) (c d : ι → ℤ)
    (hc : ternary c) (hd : ternary d) (hi : independentRows c d) (x y : ZMod q) :
    fiberMass (paired q c d) (x,y) = 1/(q : ℚ)^2 := by
  rw [fiber_mass_surjective _ (paired_surjective q ho c d hc hd hi)]
  simp [pow_two]

theorem single_ternary_probability (q : ℕ) [NeZero q] (c : ι → ℤ) (hc : ternary c)
    (hn : ∃ i, c i ≠ 0) (x : ZMod q) : fiberMass (row q c) x = 1/(q : ℚ) := by
  have onto : Function.Surjective (row q c) := by
    obtain ⟨i,hi⟩ := hn
    intro y
    rcases hc i with h|h|h
    · refine ⟨Pi.single i (-y), ?_⟩; rw [row_single,h]; simp
    · contradiction
    · refine ⟨Pi.single i y, ?_⟩; rw [row_single,h]; simp
  rw [fiber_mass_surjective _ onto, Nat.card_zmod]

omit [Fintype ι] [DecidableEq ι] in
/-- Two rows independent over the rationals are independent in the
integer-relation formulation used above. -/
theorem independentRows_of_rat (c d : ι → ℤ)
    (h : ∀ a b : ℚ, (∀ i, a*(c i : ℚ) + b*(d i : ℚ) = 0) → a=0 ∧ b=0) :
    independentRows c d := by
  intro a b hab
  have hh := h a b (by intro i; exact_mod_cast hab i)
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

private theorem mass_reindex {A B H : Type*} (e : A ≃ B) (f : B → H) (y : H) :
    fiberMass (fun a => f (e a)) y = fiberMass f y := by
  unfold fiberMass
  rw [Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := fun b => f b = y) e), Nat.card_congr e]

private theorem mass_prod {A B H K : Type*} (f : A → H) (g : B → K) (x : H) (y : K) :
    fiberMass (fun z : A × B => (f z.1, g z.2)) (x,y) = fiberMass f x * fiberMass g y := by
  let e : {z : A × B // (f z.1,g z.2)=(x,y)} ≃ {a : A // f a=x} × {b : B // g b=y} :=
    (Equiv.subtypeEquiv (Equiv.refl (A×B)) (fun z => Prod.ext_iff)).trans Equiv.subtypeProdEquivProd
  unfold fiberMass
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Split a single uniform assignment over a product modulus into its two
vectors of actual residues. -/
def splitCoordinates (ι : Type*) {m n : ℕ} (hc : m.Coprime n) :
    (ι → ZMod (m*n)) ≃ (ι → ZMod m) × (ι → ZMod n) :=
  (Equiv.piCongrRight (fun _ => (ZMod.chineseRemainder hc).toEquiv)).trans
    (Equiv.arrowProdEquivProdArrow ι _ _)

/-- Zero-based input addresses enumerate the manuscript's positive integers
1,...,pqr by adding one before taking all three residues. -/
def positiveCRT (ι : Type*) {p q r : ℕ} [NeZero (p*q*r)] (hpq : p.Coprime q)
    (hr : (p*q).Coprime r) :
    (ι → Fin (p*q*r)) ≃ ((ι → ZMod p) × (ι → ZMod q)) × (ι → ZMod r) :=
  (Equiv.piCongrRight (fun _ => (ZMod.finEquiv (p*q*r)).toEquiv.trans (Equiv.addRight 1))).trans
    ((splitCoordinates ι hr).trans ((splitCoordinates ι hpq).prodCongr (Equiv.refl _)))

/-- Any prescribed events on the three sets of CRT residues, including
non-surjective linear filters, are exactly independent on this input interval. -/
theorem positive_crt_mass {ι A B C : Type*} {p q r : ℕ} [NeZero (p*q*r)]
    (hpq : p.Coprime q) (hr : (p*q).Coprime r)
    (f : (ι → ZMod p) → A) (g : (ι → ZMod q) → B) (k : (ι → ZMod r) → C)
    (a : A) (b : B) (c : C) :
    fiberMass (fun w => let t := positiveCRT ι hpq hr w
                        ((f t.1.1,g t.1.2),k t.2)) ((a,b),c)
      = fiberMass f a * fiberMass g b * fiberMass k c := by
  let fp := fun t : (ι → ZMod p) × (ι → ZMod q) => (f t.1,g t.2)
  let fk := fun t : ((ι → ZMod p) × (ι → ZMod q)) × (ι → ZMod r) => (fp t.1,k t.2)
  change fiberMass (fun w => fk (positiveCRT ι hpq hr w)) ((a,b),c) = _
  rw [mass_reindex]
  dsimp only [fk]
  rw [mass_prod]
  dsimp only [fp]
  rw [mass_prod]

/-- Full-rank difference case of the Appendix B collision bound. The probability
is evaluated on one common vector of positive integer weights, not on
postulated independent residue vectors. The ranks are those of the two
prime-field filter maps, allowing any prescribed right-hand sides. -/
theorem double_collision_filter_bound {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero r]
    (hpq : p.Coprime q) (hr : (p*q).Coprime r) (ho : Odd r)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module (ZMod p) A] [Module (ZMod q) B]
    [Finite A] [Finite B] (f : (ι → ZMod p) →ₗ[ZMod p] A) (g : (ι → ZMod q) →ₗ[ZMod q] B)
    (d e : ι → ℤ) (hd : ternary d) (he : ternary e) (hi : independentRows d e)
    (a : A) (b : B) (u v : ZMod r) :
    fiberMass (fun w => let t := positiveCRT ι hpq hr w
                        ((f t.1.1,g t.1.2),paired r d e t.2)) ((a,b),(u,v))
      ≤ 1 / (p : ℚ)^(Module.finrank (ZMod p) f.range) *
        (1 / (q : ℚ)^(Module.finrank (ZMod q) g.range)) * (1/(r : ℚ)^2) := by
  classical
  rw [positive_crt_mass, double_ternary_probability _ ho d e hd he hi,
    prime_filter_probability, prime_filter_probability]
  split <;> split <;> simp_all <;>
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))) (inv_nonneg.mpr (sq_nonneg _))


/-- The two ordered masks in a block meet the exact nonemptiness and
distinctness conditions imposed by Algorithm 1. -/
structure BlockMasks {I : Type*} (c d : I → ℤ) : Prop where
  xc : ∀ i, c i = 0 ∨ c i = 1
  yc : ∀ i, d i = 0 ∨ d i = 1
  xused : ∃ i, c i = 1
  yused : ∃ i, d i = 1
  differ : ∃ i, c i ≠ d i

private theorem BlockMasks.indep {I : Type*} {c d : I → ℤ} (h : BlockMasks c d) : independentRows c d := by
  intro a b hr
  obtain ⟨i,hi⟩ := h.differ
  obtain ⟨ix,hx⟩ := h.xused
  obtain ⟨iy,hy⟩ := h.yused
  rcases h.xc i with hc|hc <;> rcases h.yc i with hd|hd
  · exact False.elim (hi (hc.trans hd.symm))
  · have hb : b=0 := by simpa [hc,hd] using hr i
    exact ⟨by simpa [hb,hx] using hr ix, hb⟩
  · have ha : a=0 := by simpa [hc,hd] using hr i
    exact ⟨ha, by simpa [ha,hy] using hr iy⟩
  · exact False.elim (hi (hc.trans hd.symm))

private theorem BlockMasks.xtern {I : Type*} {c d : I → ℤ} (h : BlockMasks c d) : ternary c :=
  fun i => Or.inr (h.xc i)

private theorem BlockMasks.ytern {I : Type*} {c d : I → ℤ} (h : BlockMasks c d) : ternary d :=
  fun i => Or.inr (h.yc i)

private theorem BlockMasks.sum {I J : Type*} {c d : I → ℤ} {e f : J → ℤ}
    (hl : BlockMasks c d) (hr : BlockMasks e f) : BlockMasks (Sum.elim c e) (Sum.elim d f) where
  xc i := by cases i with | inl i => exact hl.xc i | inr i => exact hr.xc i
  yc i := by cases i with | inl i => exact hl.yc i | inr i => exact hr.yc i
  xused := by obtain ⟨i,hi⟩ := hl.xused; exact ⟨Sum.inl i,hi⟩
  yused := by obtain ⟨i,hi⟩ := hl.yused; exact ⟨Sum.inl i,hi⟩
  differ := by obtain ⟨i,hi⟩ := hl.differ; exact ⟨Sum.inl i,hi⟩

/-- Actual evaluations of the four block residues and the two total residues,
with a seventh equality (modulo r) for the difference of the total weights. -/
def onePairFilters {I J : Type*} [Fintype I] [Fintype J] {p q r : ℕ} [NeZero (p*q*r)]
    (hpq : p.Coprime q) (hr : (p*q).Coprime r)
    (xL yL : I → ℤ) (xR yR : J → ℤ) (w : I ⊕ J → Fin (p*q*r)) :=
  let t := positiveCRT (I ⊕ J) hpq hr w
  let l := Equiv.sumArrowEquivProdArrow I J (ZMod p) t.1.1
  let x := Sum.elim xL xR
  let y := Sum.elim yL yR
  ((((paired p xL yL) l.1,(paired p xR yR) l.2),paired q x y t.1.2),
    row r (fun i => x i-y i) t.2)

/-- Appendix B's one-pair congruence probability, on a single common uniform
vector of the positive integer weights. The congruence mod r is a proxy for
integer equality. No independence or filter rank is assumed. -/
theorem admissible_pair_probability {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hpq : p.Coprime q) (hr : (p*q).Coprime r)
    (hpo : Odd p) (hqo : Odd q) (xL yL : I → ℤ) (xR yR : J → ℤ)
    (hL : BlockMasks xL yL) (hR : BlockMasks xR yR) :
    fiberMass (onePairFilters hpq hr xL yL xR yR) ((((1,1),(1,1)),(0,0)),0)
      = 1 / ((p : ℚ)^4 * (q : ℚ)^2 * (r : ℚ)) := by
  let x := Sum.elim xL xR
  let y := Sum.elim yL yR
  have hall : BlockMasks x y := hL.sum hR
  let lp := Equiv.sumArrowEquivProdArrow I J (ZMod p)
  let f := fun l : (I → ZMod p) × (J → ZMod p) => (paired p xL yL l.1,paired p xR yR l.2)
  change fiberMass (fun w => let t := positiveCRT (I ⊕ J) hpq hr w
                             ((f (lp t.1.1),paired q x y t.1.2),row r (fun i => x i-y i) t.2)) _ = _
  rw [positive_crt_mass hpq hr (fun w => f (lp w)) (paired q x y)
    (row r (fun i => x i-y i)) ((1,1),(1,1)) (0,0) 0, mass_reindex lp]
  dsimp only [f]
  rw [mass_prod, double_ternary_probability _ hpo _ _ hL.xtern hL.ytern hL.indep,
    double_ternary_probability _ hpo _ _ hR.xtern hR.ytern hR.indep,
    double_ternary_probability _ hqo _ _ hall.xtern hall.ytern hall.indep,
    single_ternary_probability]
  · ring
  · intro i
    rcases hall.xc i with hx|hx <;> rcases hall.yc i with hy|hy <;> simp [hx,hy]
  · obtain ⟨i,hi⟩ := hall.differ
    exact ⟨i,sub_ne_zero.mpr hi⟩

end PESSAnalysis.RandomModularLaw
