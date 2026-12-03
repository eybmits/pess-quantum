import Historical.ModularPrefix
import PESS.NativeKernelDense

/-! Executed large-excess branch on a general binary modular input.
The integer lifting digit is projected away by a counted decoding
routine; two distinct outputs survive projection by the cyclic solver's
collision theorem. -/
namespace PESS.PaperWindowDense
open scoped BigOperators
open CountingCyclic CountingEncoding CountingDigits CountingBitAdditive
open CarryCore StabilityProfile CoreProductEncoding DenseBin DenseAlgorithmLaw HybridExecution
open ClassicalCoordinates ClassicalKernelTransport PaperTradeoff
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000
set_option linter.style.haveILetI false

variable {m q : ℕ} [NeZero q]
abbrev bin (m : ℕ) := fun _ : Fin m => 2
def desc (a : Fin m → ℤ) := fullDescription (bin m) a (fun _ => by exact Nat.le_succ 1)
def ds (a : Fin m → ℤ) := ModularProductSolver.digits (q:=q) (desc a)
def prog (a : Fin m → ℤ) := augmentedProgram (ds (q:=q) a) (paddingHeight (ds (q:=q) a))

theorem card (a : Fin m → ℤ) : Fintype.card (DenseAlgorithmCyclic.Original (ds (q:=q) a)) = 2^m := by
  rw [ds,ModularProductSolver.cyclic_card,KernelDomain.digitBox_card]
  exact BinaryResourceBounds.binary_population m

private def decode (a : Fin m → ℤ) (x : InputBox (prog (q:=q) a)) : Run (Mask m) :=
  let projected := projectRun (ds (q:=q) a) _ (DenseAlgorithmCyclic.paddingHeight_pos _) x
  let back := cyclicDecode (desc a) projected.value
  ⟨back.value,projected.trace++back.trace⟩

private theorem decode_value (a : Fin m → ℤ) (x : InputBox (prog (q:=q) a)) :
    (decode a x).value = (ModularProductSolver.cyclicEquiv (q:=q) (desc a)).symm
      (project (ds (q:=q) a) _ (DenseAlgorithmCyclic.paddingHeight_pos _) x) := by
  rfl

private theorem decode_cost (a : Fin m → ℤ) (x : InputBox (prog (q:=q) a)) : (decode a x).cost = 6*m := by
  have hp := projectRun_cost (ds (q:=q) a) _ (DenseAlgorithmCyclic.paddingHeight_pos _) x
  have hb := cyclicDecode_cost (desc a) (projectRun (ds (q:=q) a) _ (DenseAlgorithmCyclic.paddingHeight_pos _) x).value
  rw [show (ds (q:=q) a).length=m from ClassicalCyclicProgram.digits_length _] at hp
  change _ = 4*m at hb
  simp only [decode,Run.cost,List.length_append] at *; omega

private def decodePair (a : Fin m → ℤ) : Option (InputBox (prog (q:=q) a) × InputBox (prog (q:=q) a)) →
    Run (Option (Mask m × Mask m))
  | none => ⟨none,[.compare]⟩
  | some (x,y) => ⟨some ((decode a x).value,(decode a y).value),
      [.compare]++(decode a x).trace++(decode a y).trace⟩

private theorem decodePair_cost (a : Fin m → ℤ) (o) : (decodePair (q:=q) a o).cost ≤ 12*m+1 := by
  cases o with
  | none => simp [decodePair,Run.cost]
  | some xy =>
    have hx := decode_cost a xy.1
    have hy := decode_cost a xy.2
    simp only [decodePair,Run.cost,List.length_append,List.length_cons,List.length_nil] at *; omega

private noncomputable def base (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) :=
  let d := ds (q:=q) a
  let D := ModularBoxSchedule.threshold (2^m) S
  DenseHybridRun.run (prog (q:=q) a) (2*S) (paddingExcess d D) (by omega)
    (DenseAlgorithmCyclic.padded_budget_lt d S (by rw [card]; exact hM))

noncomputable def run (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) : Execution (Option (Mask m × Mask m)) :=
  let cost := (ClassicalCyclicProgram.construct (q:=q) (desc a)).2
  ((base (q:=q) a S hS hM).processed (decodePair (q:=q) a) (12*m+1)).prepend []
    {classicalOps:=cost,retainedRecords:=cost}

theorem setup_program (a : Fin m → ℤ) : (ClassicalCyclicProgram.construct (q:=q) (desc a)).1 =
    prog (q:=q) a := ClassicalCyclicProgram.construct_value _

theorem output (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) :
    (run (q:=q) a S hS hM).output = ModularProductSolver.dense (q:=q) (desc a) S
      (ModularBoxSchedule.threshold (2^m) S) hS (by rw [KernelDomain.digitBox_card,show boxPopulation (bin m)=_ from BinaryResourceBounds.binary_population m]; exact hM) := by
  rw [run,Execution.prepend_output,Execution.processed_output]
  unfold base
  erw [DenseHybridRun.run_output]
  unfold ModularProductSolver.dense DenseAlgorithmCyclic.solver AlgorithmComposition.push
  apply DenseAlgorithmTape.law_eq_of_expect
  intro g
  simp only [DenseAlgorithmLaw.map_expect]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some pair => simp only [decodePair,decode_value]; rfl

def W (m : ℕ) := 20*(m+2)
def setup (m : ℕ) := 512*(3*m+3)^3+12*m+1
def time (m : ℕ) := 68719476736*(W m)^3 * (4398046511104*(4*m+2)*(W m)^6)
def bits (m : ℕ) := 1099511627776*(W m)^3
def records (m S : ℕ) := 1152921504606846976*(2*S)*(W m)^6+setup m

private theorem widths (a : Fin m → ℤ) (hq : q≤2^m) :
    DenseHybridResources.width (prog (q:=q) a) ≤ W m ∧
    DenseWholeCost.inputWidth (prog (q:=q) a) ≤ W m ∧
    paddingHeight (ds (q:=q) a) ≤ 4*m+2 ∧
    (ClassicalCyclicProgram.construct (q:=q) (desc a)).2 ≤ 512*(3*m+3)^3 := by
  have hb := CyclicResourceWidths.description_bits_le (q:=q) (desc a)
  change bitLength (ds (q:=q) a) ≤ (boxPopulation (bin m)).log2 + m at hb
  rw [show boxPopulation (bin m) = 2^m from BinaryResourceBounds.binary_population m,Nat.log2_two_pow] at hb
  have hw := CyclicResourceWidths.padded_inputWidth (ds (q:=q) a) m hq
  have hl : (prog (q:=q) a).length=m+1 := by
    simp only [prog,augmentedProgram,representative,List.length_append,List.length_cons,List.length_nil,
      List.length_map,ds,ClassicalCyclicProgram.digits_length]; rfl
  have hc := ClassicalCyclicProgram.construct_cost (q:=q) (desc a)
  change _ ≤ 512*(bitLength (ds (q:=q) a)+m+3)^3 at hc
  change DenseWholeCost.inputWidth (prog (q:=q) a) ≤ _ at hw
  refine ⟨?_,?_,?_,?_⟩
  · change DenseWholeCost.inputWidth (prog (q:=q) a)+(prog (q:=q) a).length ≤ _
    unfold W; omega
  · unfold W; omega
  · change 2*(bitLength (ds (q:=q) a)+1) ≤ _; omega
  · apply hc.trans; gcongr; omega

theorem bounds (a : Fin m → ℤ) (hq : q≤2^m) (S : ℕ) (hS : 1≤S) (hM : S<2^m) :
    let E := run (q:=q) a S hS hM
    E.WorkBound ((setup m:ℝ)+(time m:ℝ)*((S:ℝ)+Real.sqrt ((2^m:ℕ)/ (S:ℝ)))) ∧
    E.SpaceBound (bits m) (records m S) := by
  dsimp only
  let d := ds (q:=q) a
  let D := ModularBoxSchedule.threshold (2^m) S
  have hsn : S < Fintype.card (DenseAlgorithmCyclic.Original d) := by rw [card]; exact hM
  have hD : 0<D := ModularBoxSchedule.threshold_pos _ _ (by positivity) (by omega)
  have hden : 2^m ≤ S*D := (ceilDiv_le_iff_le_mul (by omega : 0<S)).mp le_rfl
  have wr := widths a hq
  have hfac : DenseHybridResources.factor (prog (q:=q) a) ≤ 68719476736*(W m)^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wr.1 3)
  have hsu : (ClassicalCyclicProgram.construct (q:=q) (desc a)).2+(12*m+1) ≤ setup m := by
    unfold setup; omega
  constructor
  · have hb := NativeCyclicResources.cyclicRun_workBound d S D hS hsn hD (by rw [card]; exact hden)
    change (base (q:=q) a S hS hM).WorkBound _ at hb
    have hs := KernelDenseResources.dense_scale (2^m) S D (by omega) hD hden
    have hw : (base (q:=q) a S hS hM).WorkBound
        ((time m:ℝ)*((S:ℝ)+Real.sqrt ((2^m:ℕ)/(S:ℝ)))) := by
      apply Execution.workBound_mono _ hb
      rw [card]
      change (DenseHybridResources.factor (prog (q:=q) a):ℝ)*
        (4398046511104*(paddingHeight d:ℝ)*(DenseWholeCost.inputWidth (prog (q:=q) a):ℝ)^6*
          ((S:ℝ)+(2^m:ℕ)/((S:ℝ)*Real.sqrt D))) ≤ _
      calc _ ≤ (68719476736*(W m:ℝ)^3)*(4398046511104*((4*m+2:ℕ):ℝ)*(W m:ℝ)^6*
          ((S:ℝ)+Real.sqrt ((2^m:ℕ)/(S:ℝ)))) := by
            gcongr <;> first | exact_mod_cast hfac | exact_mod_cast wr.2.2.1 | exact_mod_cast wr.2.1
           _ = _ := by unfold time; push_cast; ring
    have hc := Execution.processed_workBound (base (q:=q) a S hS hM) (decodePair (q:=q) a)
      (12*m+1) (12*m+1) _ hw (decodePair_cost a)
    apply Execution.workBound_mono _ (Execution.prepend_workBound _ [] _ _ hc)
    have hsr : ((ClassicalCyclicProgram.construct (q:=q) (desc a)).2 :ℝ)+((12*m+1:ℕ):ℝ) ≤ (setup m:ℝ) :=
      by exact_mod_cast hsu
    change ((ClassicalCyclicProgram.construct (q:=q) (desc a)).2:ℝ)+(_+_) ≤ _
    linarith
  · have hr := NativeCyclicResources.cyclicRun_space d S D hS hsn
    change (base (q:=q) a S hS hM).SpaceBound _ _ at hr
    have rb : DenseHybridSpace.bits (prog (q:=q) a) ≤ bits m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wr.1 3)
    have rr : DenseHybridSpace.records (prog (q:=q) a) (2*S) ≤ 1152921504606846976*(2*S)*(W m)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wr.1 6)
    apply Execution.prepend_space
    · apply Execution.space_mono _ (Execution.processed_space _ _ _ _ _ hr) rb
      change max (DenseHybridSpace.records (prog (q:=q) a) (2*S)) (12*m+1) ≤ records m S
      unfold records; apply max_le <;> omega
    · exact ⟨Nat.zero_le _,by change (ClassicalCyclicProgram.construct (q:=q) (desc a)).2 ≤ records m S; unfold records; omega⟩

end PESS.PaperWindowDense
