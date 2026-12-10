import Analysis.IntegerVisibleWidths
import Historical.IntegerHeadlineMasks
import Analysis.QRACMConcreteSurplusDraw
import Analysis.QRACMFarBudget

/-! The visible family of positive-weight lists for the far PESS branch.
All lists inherit an explicit lift to original subset indices. One list
has the measured draw's required population and surplus. -/
namespace PESS.QRACMFarList

open scoped BigOperators
open CarryCore CoreFamilyUniform CorePartition KernelStructure IntegerHeadlineCore IntegerHeadlineStructure
open IntegerPermutation IntegerStructure IntegerKey DenseBin PivotAccess ResidueFamily
open QRACMConcreteTable

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ)

abbrev Visible := tags (visiblePlan a)
abbrev Tag := Visible a

def core (t : Tag a) : SignedCore n
    (CoreFamilyUniform.key (two n) (weights (sorted a) n) (visiblePlan a) t.val) :=
  signedCore _ _ _ t.property

abbrev candidate (t : Tag a) := IntegerVisibleFamily.candidate a (visiblePlan a) t.val t.property

def absWeights (t : Tag a) (i : Fin (core a t).dimension) : ℕ :=
  (candidate a t).weight i

def list (t : Tag a) : List ℕ := List.ofFn (absWeights a t)

def firstBlock (t : Tag a) : List ℕ := (list a t).take (QRACMFarBudget.block n)
def remaining (t : Tag a) : List ℕ := (list a t).drop (QRACMFarBudget.block n)

private theorem list_eq (t : Tag a) : firstBlock a t ++ remaining a t = list a t :=
  List.take_append_drop ..

private theorem list_length (t : Tag a) : (list a t).length=(core a t).dimension := by
  simp [list]

private theorem population (t : Tag a) :
    Population (firstBlock a t) (remaining a t) = Fintype.card (CoreFamilyUniform.Input (visiblePlan a) t.val) := by
  have he := Fintype.card_congr (core a t).encode
  simp only [Fintype.card_finset,Fintype.card_fin] at he
  have len := congrArg List.length (list_eq a t)
  rw [List.length_append,list_length] at len
  simpa only [Population,len] using he.symm

def lift (t : Tag a) (x : QRACMConcreteTable.Input (firstBlock a t) (remaining a t)) : Finset (Fin n) :=
  (candidate a t).decode
    (IntegerHeadlineMasks.positions (core a t).dimension (inputMask _ _ x))

private theorem key_agrees (t : Tag a) (x : QRACMConcreteTable.Input (firstBlock a t) (remaining a t)) :
    QRACMConcreteTable.key _ _ x=pivotKey (list a t) (inputMask _ _ x) := by
  rw [key_eq,list_eq]

private theorem mask_valid (t : Tag a) (x : QRACMConcreteTable.Input (firstBlock a t) (remaining a t)) :
    inputMask _ _ x∈inputs (list a t) := by
  apply mem_inputs.mpr
  rw [← list_eq,List.length_append]
  exact PaddedDense.digits_length ..

private theorem mask_injective (t : Tag a) :
    Function.Injective (inputMask (firstBlock a t) (remaining a t)) := by
  intro x y he
  apply Fin.ext
  exact (PaddedDense.code_digits _ _ x.isLt).symm.trans
    ((congrArg PaddedDense.code he).trans (PaddedDense.code_digits _ _ y.isLt))

/-- The measured draw's concrete binary outputs lift to original indices. -/
theorem lift_sound (t : Tag a) (x y : QRACMConcreteTable.Input (firstBlock a t) (remaining a t))
    (ne : x≠y) (eq : QRACMConcreteTable.key _ _ x=QRACMConcreteTable.key _ _ y) :
    lift a t x≠lift a t y ∧ value a (lift a t x)=value a (lift a t y) := by
  have he := IntegerHeadlineMasks.mask_collision (absWeights a t)
    (mask_valid a t x) (mask_valid a t y) (fun h => ne (mask_injective a t h))
    ((key_agrees a t x).symm.trans (eq.trans (key_agrees a t y)))
  exact IntegerVisibleFamily.candidate_lifts a (visiblePlan a) t.val t.property _ _ he.1 he.2

private theorem mask_image (t : Tag a) :
    (Finset.univ.image (inputMask (firstBlock a t) (remaining a t))) = inputs (list a t) := by
  ext m
  constructor
  · intro hm
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hm
    exact mask_valid a t x
  · intro hm
    let xy := (m.take (firstBlock a t).length,m.drop (firstBlock a t).length)
    have len : m.length=(firstBlock a t).length+(remaining a t).length := by
      rw [← List.length_append,list_eq]
      exact mem_inputs.mp hm
    have fstlen : xy.1.length=(firstBlock a t).length := by simp [xy,len]
    have sndlen : xy.2.length=(remaining a t).length := by simp [xy,len]
    obtain ⟨x,hx⟩ := encode_exists _ _ xy fstlen sndlen
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(encode_sound _ _ xy x hx).symm.trans (List.take_append_drop ..)⟩

private theorem core_excess (t : Tag a) :
    QRACMConcreteSurplusDraw.surplus (firstBlock a t) (remaining a t) =
      totalExcess (CoreFamilyUniform.key (two n) (weights (sorted a) n) (visiblePlan a) t.val) := by
  have masks := excess_image_of_commuting
    (f:=QRACMConcreteTable.key (firstBlock a t) (remaining a t)) (g:=pivotKey (list a t))
    (φ:=inputMask (firstBlock a t) (remaining a t)) (τ:=id) Finset.univ
    (mask_injective a t) Function.injective_id (fun _ => (key_agrees a t _).symm)
  rw [mask_image] at masks
  have hz : QRACMConcreteSurplusDraw.surplus (firstBlock a t) (remaining a t) =
      excess (QRACMConcreteTable.key (firstBlock a t) (remaining a t)) Finset.univ := by
    simp [QRACMConcreteSurplusDraw.surplus,excess]
  rw [hz,← masks]
  change ((inputs (List.ofFn (absWeights a t))).card -
    ((inputs (List.ofFn (absWeights a t))).image (pivotKey (List.ofFn (absWeights a t)))).card) = _
  rw [← IntegerHeadlineMasks.excess_ofFn (absWeights a t)]
  exact (IntegerVisibleFamily.candidate_excess a (visiblePlan a) t.val t.property).symm

theorem list_width (t : Tag a) : (list a t).length ≤ n+1 := by
  rw [list_length]
  exact (core a t).dimension_le

theorem list_bits (t : Tag a) (promise : total a+1<2^n) : (list a t).sum.size ≤ 2*n := by
  apply Nat.size_le.mpr
  have span : (list a t).sum ≤ (n+1)*total a := by
    rw [list,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin (core a t).dimension, total a := Finset.sum_le_sum
        (fun i _ => IntegerVisibleWidths.candidate_weight a (visiblePlan a) t.val t.property i)
      _ = _ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (core a t).dimension_le
  calc
    _ ≤ (n+1)*total a := span
    _ ≤ 2^n*total a := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ < 2^n*2^n := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by rw [two_mul,pow_add]

def zeta (n : ℕ) := 64^2*(2*n+1)^2

private theorem population_lower
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (p : Plan (two n)) (good : Good (two n) (weights (sorted a) n) p)
    (t : CoreFamilyUniform.Tag p) :
    2^(4*(n/5))≤Fintype.card (CoreFamilyUniform.Input p t) := by
    cases p with
    | full =>
      change 2^(4*(n/5))≤Fintype.card (DigitBox (two n))
      rw [PESS.KernelDomain.digitBox_card]
      have pop : StabilityProfile.boxPopulation (two n) = 2^n := by
        simp [two,StabilityProfile.boxPopulation]
      rw [pop]
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    | split i scale =>
      have g := good.1
      rw [binary_distance] at g
      have lower : (2^(4*(n/5)):ℕ) ≤ place (two n) i*scale.t := by
        have hI : ((2^(4*(n/5)):ℕ):ℤ)≤((place (two n) i*scale.t:ℕ):ℤ) := by omega
        exact_mod_cast hI
      apply lower.trans
      change _ ≤ Fintype.card (CoreFamilyConstruction.Input (two n) i scale t)
      rw [CoreFamilyConstruction.input_card]
      have ht := (scale_sizes scale).2.1
      cases t with
      | internal => exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
      | carry j =>
        change place (two n) i*scale.t≤2*(place (two n) i*scale.s)
        exact (Nat.mul_le_mul_left _ ht).trans (by omega)

/-- The population lower bound holds for every scheduled list. -/
theorem all_populations_lower (promise : total a+1 < 2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) (t : Tag a) :
    2^(4*(n/5)) ≤ Population (firstBlock a t) (remaining a t) := by
  let b := weights (sorted a) n
  have pos : 0<distance b := lt_of_lt_of_le (by positivity) far
  have large : (0:ℤ)^2*2^n<distance b^2 := by norm_num; positivity
  obtain ⟨p,hp,good,_,_,_,_,_,_,_,_⟩ := large_canonical a promise 0 large
  subst p
  rw [population]
  exact population_lower a far (visiblePlan a) good t.val

/-- The visible far family contains a list with enough inputs and enough
surplus for the QRACM draw budget. -/
theorem useful (promise : total a+1 < 2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    ∃ t : Tag a, 2^(4*(n/5)) ≤ Population (firstBlock a t) (remaining a t) ∧
      (Population (firstBlock a t) (remaining a t))^2 ≤
        QRACMConcreteSurplusDraw.surplus (firstBlock a t) (remaining a t) * (zeta n*2^n) := by
  let b := weights (sorted a) n
  have pos : 0<distance b := lt_of_lt_of_le (by positivity) far
  have large : (0:ℤ)^2*2^n<distance b^2 := by norm_num; positivity
  obtain ⟨p,hp,good,_,_,_,t,ht,_,hn,_⟩ := large_canonical a promise 0 large
  subst p
  let tag : Tag a := ⟨t,ht⟩
  have low := population_lower a far (visiblePlan a) good t
  refine ⟨tag,by rw [population]; exact low,?_⟩
  rw [population,core_excess]
  have hI : (Fintype.card (CoreFamilyUniform.Input (visiblePlan a) t):ℤ)^2 ≤
      (totalExcess (CoreFamilyUniform.key (two n) b (visiblePlan a) t):ℤ)*((zeta n:ℤ)*2^n) := by
    simpa [zeta,mul_assoc,mul_comm,mul_left_comm] using hn
  exact_mod_cast hI

end
end PESS.QRACMFarList
