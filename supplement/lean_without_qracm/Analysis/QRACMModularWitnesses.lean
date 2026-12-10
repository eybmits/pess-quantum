import Analysis.QRACMModularSearch
import Analysis.QRACMModularReadout
import Analysis.QRACMPreparedRecovery

/-! Full measured recovery. Both capped native searches share one first-prime
table, and a successful measurement reads the mask from the actual output
registers of its circuit. -/
namespace PESS.QRACMModularWitnesses
open QRACMModularReaderLayout QRACMModularReaderSpace QRACMModularReader
open DenseBin DenseAlgorithmLaw SearchExecution PESSProof.Dictionary PivotAccess
open QRACMRecovery WindowCappedPivot
noncomputable section
open Classical
variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d) (q : ℕ) [NeZero q] (red : ∀ a∈ws++os,a<q)
variable (hq : q≤QRACMConcreteTable.Population ws os) (r : ZMod q)

local notation "A₀" => domain ws os d q
local notation "rd₀" => QRACMModularReader.read ws os d hd ok z q r
local notation "c₀" => C ws os d hd ok

def find (skip : Option (Input ws os)) : Law (Option (Input ws os)) :=
  letI : NeZero (searchCap A₀) := ⟨searchCap_pos.ne'⟩
  mapLaw (QRACMModularSearch.search hd ok z q red hq r skip (searchCap A₀))
    (fun o => o.bind (QRACMModularReadout.measured ws os d hd ok z q r skip))

theorem find_eq (skip : Option (Input ws os)) :
    find ws os d hd ok z q red hq r skip=QRACMRecovery.find rd₀ skip := by
  let _ : NeZero (searchCap A₀) := ⟨searchCap_pos.ne'⟩
  unfold find QRACMRecovery.find
  rw [QRACMModularSearch.search_eq]
  have f := funext (QRACMModularReadout.measured_eq ws os d hd ok z q red hq r skip)
  rw [f]

def pair : Law (Option (Witnesses ws os)) := bindLaw (find ws os d hd ok z q red hq r none) fun
  | none => pureLaw none
  | some x => mapLaw (find ws os d hd ok z q red hq r (some x)) (Option.map (Prod.mk x))

theorem pair_eq : pair ws os d hd ok z q red hq r=searchPair rd₀ := by
  simp only [pair,searchPair,find_eq]
  congr 1; funext o; cases o <;> rfl

def seeded : Law (Option (Witnesses ws os)) :=
  match early ((c₀).firstTable z) with
  | some ab => pureLaw (packPair ws os (liftEarly os ab))
  | none => pair ws os d hd ok z q red hq r

theorem seeded_eq : seeded ws os d hd ok z q red hq r=fromSeed ws os d q r.val z := by
  simp only [seeded,pair_eq]
  rfl

def recover : Law (Option (Witnesses ws os)) :=
  if h : balancedTest ws d=none then bindLaw (seeds ws d hd) (fun v=>seeded ws os d hd h v q red hq r)
  else pureLaw (packPair ws os (liftEarly os (pos ((balancedTest ws d).getD []),neg ((balancedTest ws d).getD []))))

theorem recover_eq : recover ws os d hd q red hq r=QRACMRecovery.recover ws os d q hd r.val := by
  unfold recover QRACMRecovery.recover
  by_cases yes : balancedTest ws d=none
  · rw [dite_eq_left yes]
    simp only [seeded_eq]
    rw [yes]
  · rw [dite_eq_right yes]
    cases h : balancedTest ws d with
    | none => exact (yes h).elim
    | some xy => rfl

def original := ModularBranchLaw.push (ws++os) q (recover ws os d hd q red hq r)
    (Option.map (ModularBranchLaw.mergePair ∘ witnessMasks ws os))

theorem original_eq : original ws os d hd q red hq r=recoverOriginal ws os d q hd r.val := by
  rw [original,recover_eq]; rfl

def sampled (p : Law (Option (ZMod q))) := bindLaw p (fun
  | none => pureLaw none
  | some v => original ws os d hd q red hq v)

theorem sampled_eq (p : Law (Option (ZMod q))) :
    sampled ws os d hd q red hq p=QRACMPrepared.sampledRecovery ws os d hd p := by
  unfold sampled QRACMPrepared.sampledRecovery
  congr 1; funext o
  cases o with
  | none => rfl
  | some v => exact original_eq ws os d hd q red hq v

end
end PESS.QRACMModularWitnesses
