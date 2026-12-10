import Analysis.QRACMFarList

/-! The far integer branch tries every visible lifted list. The promised
surplus is computed from its population and the original size, and the
loop never tests which list has enough collisions. -/
namespace PESS.QRACMFarRun

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver
open QRACMConcreteTable QRACMConcretePolynomialDraw QRACMFarList
open IntegerStructure IntegerKey IntegerPermutation

set_option maxHeartbeats 1500000

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ)

abbrev Answer (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def valid (xy : Answer n) := xy.1≠xy.2 ∧ value a xy.1=value a xy.2

abbrev M (t : Tag a) := Population (firstBlock a t) (remaining a t)
abbrev P (t : Tag a) := overhead (firstBlock a t) (remaining a t)

def chi (t : Tag a) : ℕ := 4096*(P a t)^2

/-- Ceiling of the required surplus ratio, computed without inspecting any
collision count. -/
def threshold (t : Tag a) : ℕ := ((M a t)^2-1)/(zeta n*2^n)+1

def drawCount (t : Tag a) : ℕ := QRACMFarBudget.draws (chi a t) (zeta n) n

private def radius (t : Tag a) := (firstBlock a t).length/10

def trial (t : Tag a) : Law (Option (Answer n)) :=
  let ws := firstBlock a t
  let os := remaining a t
  let d := radius a t
  let output := QRACMConcreteSurplusDraw.draw ws os d (Nat.div_le_self _ _)
    (drawCount a t) (threshold a t)
  mapLaw output (Option.map (fun x => (QRACMFarList.lift a t x.1,QRACMFarList.lift a t x.2)))

theorem trial_sound (t : Tag a) (xy : Answer n) (bad : ¬valid a xy) :
    (trial a t).weight (some xy)=0 := by
  apply map_weight_zero_of_support
  intro o h
  cases o with
  | none => cases h
  | some z =>
    have eq : (QRACMFarList.lift a t z.1,QRACMFarList.lift a t z.2)=xy := Option.some.inj h
    apply QRACMConcreteSurplusDraw.draw_sound
    intro hz
    exact bad (eq ▸ lift_sound a t z.1 z.2 hz.1 hz.2)

private theorem some_map_success {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : Law (Option A)) (f : A → B) :
    success (mapLaw p (Option.map f)) = success p := by
  rw [show Option.map f = fun o : Option A => o.bind (fun x => some (f x)) by
    funext o
    cases o <;> rfl]
  exact mapOption_success p (fun x => some (f x)) (by simp)

private theorem pure_trial_success (t : Tag a) :
    success (trial a t) =
      success (QRACMConcreteSurplusDraw.draw (firstBlock a t) (remaining a t)
        (radius a t) (Nat.div_le_self _ _) (drawCount a t) (threshold a t)) := by
  dsimp only [trial]
  exact some_map_success _ _

private theorem threshold_bounds (t : Tag a) (F : ℕ)
    (h : (M a t)^2≤F*(zeta n*2^n)) :
    0<threshold a t ∧ threshold a t≤F ∧ (M a t)^2≤threshold a t*(zeta n*2^n) := by
  have denom : 0<zeta n*2^n := by unfold zeta; positivity
  have pos : 0<(M a t)^2 := by unfold M Population; positivity
  have low := Nat.lt_mul_div_succ ((M a t)^2-1) denom
  have hi := (Nat.div_lt_iff_lt_mul denom).mpr (show (M a t)^2-1<F*(zeta n*2^n) by omega)
  refine ⟨by unfold threshold; positivity,?_ ,?_⟩
  · unfold threshold
    omega
  · unfold threshold
    rw [Nat.mul_comm]
    omega

/-- The computed threshold satisfies the rounding inequality for every tag. -/
theorem threshold_density (t : Tag a) : (M a t)^2≤threshold a t*(zeta n*2^n) := by
  have denom : 0<zeta n*2^n := by unfold zeta; positivity
  have pos : 0<(M a t)^2 := by unfold M Population; positivity
  have low := Nat.lt_mul_div_succ ((M a t)^2-1) denom
  unfold threshold
  rw [Nat.mul_comm]
  omega

private theorem hchi (t : Tag a) : 0<chi a t := by unfold chi P overhead; positivity

/-- A useful list meets the actual draw's numerical constraints. The stated
cutoff depends only on the visible list parameters. -/
theorem trial_success (t : Tag a)
    (pop : 2^(4*(n/5))≤M a t)
    (surplus : (M a t)^2≤QRACMConcreteSurplusDraw.surplus (firstBlock a t) (remaining a t)*(zeta n*2^n))
    (cutoff : 32*chi a t*zeta n≤2^(n/5)) :
    (5:ℝ)/(72*P a t)≤success (trial a t) := by
  have Mpos : 0<M a t := by unfold M Population; positivity
  obtain ⟨Δpos,deficit,dense⟩ := threshold_bounds a t _ surplus
  have draw := QRACMFarBudget.draw_bounds (hchi a t) Mpos pop dense cutoff
  have nlarge : 5≤n := by
    by_contra h
    have div : n/5=0 := by omega
    rw [div,pow_zero] at cutoff
    have zPos : 0<zeta n := by unfold zeta; positivity
    have prod : 0<chi a t*zeta n := Nat.mul_pos (hchi a t) zPos
    have impossible : 32*(chi a t*zeta n)≤1 := by simpa [Nat.mul_assoc] using cutoff
    omega
  have enough : QRACMFarBudget.block n≤(list a t).length := by
    have hr : QRACMFarBudget.block n≤4*(n/5) := by unfold QRACMFarBudget.block; omega
    apply hr.trans
    have len : (firstBlock a t).length+(remaining a t).length=(list a t).length := by
      simpa only [firstBlock,remaining,List.length_append] using
        congrArg List.length (List.take_append_drop (QRACMFarBudget.block n) (list a t))
    unfold M Population at pop
    rw [len] at pop
    exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp pop
  have K : BlockSize (firstBlock a t)=2^QRACMFarBudget.block n := by
    unfold BlockSize firstBlock
    rw [List.length_take,min_eq_left enough]
  rw [pure_trial_success]
  exact QRACMConcreteSurplusDraw.draw_success _ _ _ _ _ _ Δpos deficit
    (by simpa only [K,drawCount] using draw.2.1) (by simpa only [chi,drawCount] using draw.1)

def repeated (t : Tag a) : Law (Option (Answer n)) := retryLaw (trial a t) (30*P a t)

private theorem repeated_sound (t : Tag a) (xy : Answer n) (invalid : ¬valid a xy) :
    (repeated a t).weight (some xy)=0 :=
  retry_preserves_support (trial a t) (valid a) (trial_sound a t) _ xy invalid

private theorem repeated_success (t : Tag a) (h : (5:ℝ)/(72*P a t)≤success (trial a t)) :
    (2:ℝ)/3≤success (repeated a t) := by
  apply retry_two_thirds
  unfold success at h
  rw [attempt_sum_some] at h
  have pos : (0:ℝ)<P a t := by unfold P overhead; positivity
  have h := (div_le_iff₀ (by positivity : 0<72*(P a t:ℝ))).mp h
  push_cast
  nlinarith only [h]

private def loop : List (Tag a) → Law (Option (Answer n))
  | [] => failLaw
  | t::ts => thenLaw (repeated a t) (loop ts)

private theorem loop_sound (ts : List (Tag a)) :
    ∀ xy, ¬valid a xy → (loop a ts).weight (some xy)=0 := by
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih => exact thenLaw_support _ _ _ (repeated_sound a t) ih

private theorem loop_dominates (t : Tag a) (ts : List (Tag a)) (mem : t∈ts) :
    (loop a ts).weight none ≤ (repeated a t).weight none := by
  induction ts with
  | nil => contradiction
  | cons s ts ih =>
    rcases List.mem_cons.mp mem with rfl|hs
    · exact thenLaw_failure_le_first ..
    · exact (thenLaw_failure_le_second ..).trans (ih hs)

def schedule : List (Tag a) :=
  let p := IntegerHeadlineStructure.visiblePlan a
  (IntegerVisibleFamily.visit p).attach.map fun t =>
    ⟨t.val,(IntegerVisibleFamily.visit_mem p t.val).mp t.property⟩

theorem mem_schedule (t : Tag a) : t∈schedule a := by
  unfold schedule
  apply List.mem_map.mpr
  let s : {x // x∈IntegerVisibleFamily.visit (IntegerHeadlineStructure.visiblePlan a)} := ⟨t.val,(IntegerVisibleFamily.visit_mem (IntegerHeadlineStructure.visiblePlan a) t.val).mpr t.property⟩
  exact ⟨s,List.mem_attach ..,Subtype.ext rfl⟩

theorem schedule_length : (schedule a).length≤n+1 := by
  simpa [schedule] using IntegerVisibleFamily.visit_length (IntegerHeadlineStructure.visiblePlan a)

def run : Law (Option (Answer n)) := loop a (schedule a)

theorem run_sound (xy : Answer n) (invalid : ¬valid a xy) :
    (run a).weight (some xy)=0 := loop_sound a _ xy invalid

/-- At the explicit large-input cutoff, the visible far-branch schedule
returns a collision on the original indices with probability at least 2/3. -/
theorem run_success (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : ∀ t : Tag a, 32*chi a t*zeta n≤2^(n/5)) :
    (2:ℝ)/3≤success (run a) := by
  obtain ⟨t,pop,surplus⟩ := useful a promise far
  have hi := repeated_success a t (trial_success a t pop surplus (cutoff t))
  have final := loop_dominates a t (schedule a) (mem_schedule a t)
  unfold success run at *
  rw [attempt_sum_some] at hi ⊢
  linarith

end
end PESS.QRACMFarRun
