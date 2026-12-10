import Analysis.FiniteAbelianDigitProgram
import Analysis.FiniteAbelianCompiledCoefficient
import PESS.RawLoaderSafeTrace

/-! A one-input integer program for the rounded amplitude. The public
constants are the input lists; the only run-time value is the frequency rank. -/
namespace PESS.FiniteAbelianLoaderProgram
open scoped BigOperators
open RawProgram RawNumeric RawNumericProgram CoefficientProgramSafe RawWordLowering NumericSafeTrace
open FiniteAbelianDigitProgram FiniteAbelianCompiledCoefficient FiniteAbelianArithmetic
open FiniteAbelianCoefficients FiniteAbelianUniform
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k m n : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def dc : Pair := ⟨((List.ofFn d).prod:ℤ)-(List.ofFn q).prod,0,1,by decide⟩

def insertDC (z : Pair) (index : Fin n) (x : PairRegs n) : Build n PairRegs :=
  let c := pairConstant n z
  let t := RawCoefficientProgram.zeroTest (Fin.castLE c.code.le index)
  c.append (t.append (RawCoefficientProgram.selectPair t.result (c.result.lift t.code) (x.lift (c.code.append t.code))))

theorem insertDC_correct (z : Pair) (index : Fin n) (x : PairRegs n) (v : Fin n → ℤ)
    (j : ℕ) (hj : v index=j) (u : Pair) (hu : x.Represents v u) :
    (insertDC z index x).result.Represents ((insertDC z index x).code.eval v) (if j=0 then z else u) := by
  let c := pairConstant n z
  let idx := Fin.castLE c.code.le index
  let t := RawCoefficientProgram.zeroTest idx
  have ht := RawCoefficientProgram.zeroTest_correct idx (c.code.eval v) j ((c.code.eval_prefix ..).trans hj)
  have hc := c.result.lift_represents t.code (c.code.eval v) z (pairConstant_correct n z v)
  have hx := x.lift_represents (c.code.append t.code) v u hu
  rw [Program.eval_append] at hx
  have sel := RawCoefficientProgram.selectPair_correct t.result (c.result.lift t.code)
    (x.lift (c.code.append t.code)) (t.code.eval (c.code.eval v)) z u hc hx
  dsimp only [t] at sel ht
  rw [ht] at sel
  by_cases h : j=0 <;> simpa [insertDC,c,t,idx,Build.append,Program.eval_append,h] using sel

def coefficient (p : ℕ) (index : Fin n) : Build n PairRegs :=
  let ds := collect q (List.finRange k) index (fun _ => index)
  let c := (branch q d a p false).compile ds.result
  ds.append (c.append (insertDC (dc q d) (Fin.castLE (ds.code.append c.code).le index) c.result))

def rawValue (p j : ℕ) : Pair :=
  if j=0 then dc q d else (branch q d a p false).eval (digit q j)

theorem coefficient_correct (p : ℕ) (index : Fin n) (v : Fin n → ℤ) (j : ℕ) (hj : v index=j) :
    (coefficient q d a p index).result.Represents ((coefficient q d a p index).code.eval v)
      (rawValue q d a p j) := by
  let ds := collect q (List.finRange k) index (fun _ => index)
  let c := (branch q d a p false).compile ds.result
  have hds (i : Fin k) : ds.code.eval v (ds.result i) = digit q j i := by
    simpa [ds] using collect_correct q (List.finRange k) index (fun _ => index) v j hj i
  have hc := (branch q d a p false).correct ds.result (ds.code.eval v) (digit q j) hds
  let prog := ds.code.append c.code
  have hidx : c.code.eval (ds.code.eval v) (Fin.castLE prog.le index)=j := by
    rw [←Program.eval_append]
    exact (prog.eval_prefix ..).trans hj
  have H := insertDC_correct (dc q d) (Fin.castLE prog.le index) c.result
    (c.code.eval (ds.code.eval v)) j hidx _ hc
  simpa only [coefficient,Build.append,Program.eval_append,rawValue,ds,c,prog] using H

private theorem zero_digits (j : Fin (∏ i,q i)) : digits q j=0 ↔ j.val=0 := by
  let z : Fin (∏ i,q i) := ⟨0,Finset.prod_pos (fun i _ => NeZero.pos (q i))⟩
  have hz : digits q z=0 := by
    funext i
    apply ZMod.val_injective
    simp [digits_val,digit,z]
  rw [← hz,(digits q).injective.eq_iff]
  exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

theorem raw_value (p : ℕ) (j : Fin (∏ i,q i)) :
    (rawValue q d a p j.val).value = FiniteAbelianCoefficients.coefficient q d a p (digits q j) := by
  have h := branch_value q d a p (digits q j)
  simp_rw [digits_val,zero_digits] at h
  by_cases hz : j.val=0
  · simpa [rawValue,hz,branch,Expr.eval,dc] using h
  · simpa [rawValue,hz] using h

/-- Add scale, clipping and the range test with its zero fallback. -/
def entry (p B : ℕ) (index : Fin n) : Build n PairRegs :=
  let c := coefficient q d a p index
  let scaled := pairScaleConstant (Scalar.constant (mkRat 1 (4*B))) c.result
  let clipped := RawCoefficientProgram.clip scaled.result
  let before := c.code.append (scaled.code.append clipped.code)
  let check := RawCoefficientProgram.inside (List.ofFn q).prod (Fin.castLE before.le index)
  let z := pairConstant check.out Pair.zero
  c.append (scaled.append (clipped.append (check.append (z.append (RawCoefficientProgram.selectPair
    (Fin.castLE z.code.le check.result) (clipped.result.lift (check.code.append z.code)) z.result)))))

def entryValue (p B j : ℕ) : Pair :=
  if j<(List.ofFn q).prod then
    RawNumericCoefficient.clip (Pair.scale (Scalar.constant (mkRat 1 (4*B))) (rawValue q d a p j))
  else Pair.zero

theorem entry_correct (p B : ℕ) (index : Fin n) (v : Fin n → ℤ) (j : ℕ) (hj : v index=j) :
    (entry q d a p B index).result.Represents ((entry q d a p B index).code.eval v) (entryValue q d a p B j) := by
  let c := coefficient q d a p index
  let scaled := pairScaleConstant (Scalar.constant (mkRat 1 (4*B))) c.result
  let clipped := RawCoefficientProgram.clip scaled.result
  let before := c.code.append (scaled.code.append clipped.code)
  let idx := Fin.castLE before.le index
  let check := RawCoefficientProgram.inside (List.ofFn q).prod idx
  let z := pairConstant check.out Pair.zero
  let v' := before.eval v
  have hc := coefficient_correct q d a p index v j hj
  have hs := pairScaleConstant_correct (Scalar.constant (mkRat 1 (4*B))) c.result (c.code.eval v) _ hc
  have hclip := RawCoefficientProgram.clip_correct scaled.result (scaled.code.eval (c.code.eval v)) _ hs
  have ht := RawCoefficientProgram.inside_correct (List.ofFn q).prod idx v' j ((before.eval_prefix ..).trans hj)
  have hz := pairConstant_correct check.out Pair.zero (check.code.eval v')
  have hx := clipped.result.lift_represents (check.code.append z.code) v' _ (by
    dsimp only [v',before]; rw [Program.eval_append,Program.eval_append]; exact hclip)
  rw [Program.eval_append] at hx
  have sel := RawCoefficientProgram.selectPair_correct (Fin.castLE z.code.le check.result)
    (clipped.result.lift (check.code.append z.code)) z.result (z.code.eval (check.code.eval v')) _ _ hx hz
  rw [Program.eval_prefix,show check.code.eval v' check.result = _ from ht] at sel
  by_cases inRange : j<(List.ofFn q).prod <;>
    simpa only [entry,entryValue,Build.append,Program.eval_append,c,scaled,clipped,z,check,idx,before,v',
      inRange,ite_true,ite_false,Int.one_emod_two,Int.zero_emod,zero_ne_one] using sel

end PESS.FiniteAbelianLoaderProgram
