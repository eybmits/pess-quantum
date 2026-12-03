import Historical.WindowCappedThirds
import Historical.WindowCappedTarget

/-! Uniform resources of the native QRACM target search on ternary
half-words. Both the moduli and the coefficients may depend on the larger
original instance. -/
namespace PESS.WindowCappedTestBudget
open WindowCappedSigns WindowCappedThirds WindowCappedTarget CompactBoxSplit
open KernelStructure StabilityProfile CompactExecutionBounds CompactWordPredicateResources
open CarryCore HybridExecution

def width {R : Type*} [CommSemiring R] (m b : R) := 43*m+4*b+120
def queryFactor {R : Type*} [CommSemiring R] (m b : R) :=
  let z := width m b
  2*(2*m+6)+2*(2*m+3)+52*z+(150*(2*m+4)+30)+524288*z^3+104*z
def timeFactor {R : Type*} [CommSemiring R] (m b : R) :=
  200*(m+1)^2*(2*m+1)+64*queryFactor m b+
    (10*(m+1)^2+50*(m+1)*(2*m+1)+1)
def bitFactor {R : Type*} [CommSemiring R] (m b : R) :=
  2*m+6+(16*(2*m+4)+4)+32768*(width m b)^3
def cellFactor {R : Type*} [CommSemiring R] (m : R) :=
  2*((2*m+2)+1)+1+2*m+16*(m+1)+20*(m+1)+1

variable {m q : ℕ} [NeZero q] (a : Fin m → ZMod q) (k : Fin m)
abbrev d := radix k
abbrev i := index k
local instance rightNonempty : Nonempty (Right (radix k) (index k) 1) :=
  ⟨zeroRight _ (positive k) _ _⟩

private theorem size_eq : (tab (d k) a (i k)).data.size = place (d k) (i k) := by
  change (CompactPreprocessing.prepareWithCost _ _ _ 1).1.data.size=_
  rw [CompactPreprocessing.prepare_output _ _ _ _ (by decide),CompactDictionary.prepared,
    SortedDictionary.prepare_size,leftInputs_length,Nat.mul_one]

private theorem bounds :
    let t := tab (d k) a (i k)
    t.data.size ≤ scale m ∧ t.data.size.log2 ≤ 2*m ∧
    querySize (q:=q) (d k) (i k) 1 t ≤ width m q.size ∧
    workScale (q:=q) (d k) (i k) 1 t ≤ queryFactor m q.size ∧
    activeCap (q:=q) (d k) (i k) 1 t ≤ bitFactor m q.size := by
  intro t
  obtain ⟨leftCard,_,pop,leftPop⟩ := populations k
  have sz : t.data.size≤boxPopulation (d k) := (size_eq a k).le.trans leftPop
  have log := CoreResourceExecution.log2_le_of_le_power _ _ (sz.trans pop)
  have small := (querySize_from_population_bound (d k) (i k) 1 t (positive k) (positive _ _) (2*m) q.size
    sz pop (Nat.lt_size_self q).le)
  have B : querySize (q:=q) (d k) (i k) 1 t ≤ width m q.size := by dsimp only [width]; omega
  obtain ⟨bits,tickets⟩ := KernelCompactExecutionBounds.search_bits_of_population (d k) (positive k) (i k) 1 (2*m) pop
  have reflect := NativeSearchReflection.reflectionEvents_bound (Right (d k) (i k) 1)
  have active := NativeSearchReflection.activeBits_bound (Right (d k) (i k) 1)
  have b3 := Nat.pow_le_pow_left B 3
  refine ⟨(size_eq a k).le.trans leftCard,log,B,?_,?_⟩
  · dsimp only [workScale,queryFactor]; omega
  · dsimp only [activeCap,bitFactor]; omega

/-- Work per forced coordinate, on every history, with the actual prepared
left table and no promises on its keys. -/
theorem time (target : ZMod q) :
    (search (d k) a (positive k) (i k) target).WorkBound
       ((timeFactor m q.size*scale m:ℕ):ℝ) := by
  apply Execution.workBound_mono _ (work_bound _ _ _ _ _) 
  apply Nat.cast_le.mpr
  let t := tab (d k) a (i k)
  obtain ⟨leftCard,lg,_,qs,_⟩ := bounds a k
  have prep := CompactPreprocessing.prepare_cost (d k) a (i k) 1
  rw [Nat.mul_one,←size_eq a k] at prep
  have p : (CompactPreprocessing.prepareWithCost (d k) a (i k) 1).2 ≤
      (200*(m+1)^2*(2*m+1))*scale m := prep.trans (by gcongr)
  have quantum := Nat.mul_le_mul (cap k) qs
  have post : postCap (d k) a (i k) ≤ 10*(m+1)^2+50*(m+1)*(2*m+1)+1 := by dsimp only [postCap]; gcongr
  have scaleOne : 1 ≤ scale m := Nat.one_le_pow _ _ (by decide)
  let postMax := 10*(m+1)^2+50*(m+1)*(2*m+1)+1
  have post' : postCap (d k) a (i k) ≤ postMax*scale m :=
    post.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left postMax scaleOne)
  dsimp only [postMax] at post' 
  dsimp only [work,timeFactor]
  nlinarith only [p,quantum,post']

theorem space (target : ZMod q) :
    (search (d k) a (positive k) (i k) target).SpaceBound (bitFactor m q.size)
      (cellFactor m*scale m) := by
  let t := tab (d k) a (i k)
  let S := scale m
  have one : 1≤S := Nat.one_le_pow _ _ (by decide)
  obtain ⟨size,lg,_,_,bits⟩ := bounds a k
  change t.data.size≤S at size
  change t.data.size.log2≤2*m at lg
  have hrec := Nat.mul_le_mul size (Nat.add_le_add_right lg 2)
  have poly := Nat.mul_le_mul_left (20*(m+1)+2+2*m+16*(m+1)) one
  rw [Nat.mul_one] at poly
  have raw : recordsCap (d k) (i k) 1 t ≤ cellFactor m*S := by
    unfold recordsCap cellFactor
    nlinarith only [hrec,size,poly,one]
  have after : t.data.size+16*(m+1) ≤ cellFactor m*S := by
    unfold cellFactor
    nlinarith only [size,poly,one]
  have init : 10*(m+1)*(t.data.size+1) ≤ cellFactor m*S := by
    have h := Nat.mul_le_mul_left (10*(m+1)) (Nat.add_le_add size one)
    unfold cellFactor
    nlinarith only [h,one]
  let E := CompactSearchExecution.search (d k) a (positive k) (i k) 1 (by decide) t target none
  have base := CompactExecutionBounds.search_space (d k) a (positive k) (i k) 1 (by decide) t target none
  have proc := Execution.processed_space E (post (d k) a (i k) target) _ _ (t.data.size+16*(m+1)) base
  apply Execution.prepend_space
  · exact Execution.space_mono _ proc bits (max_le raw after)
  · exact ⟨Nat.zero_le _,init⟩

end PESS.WindowCappedTestBudget
