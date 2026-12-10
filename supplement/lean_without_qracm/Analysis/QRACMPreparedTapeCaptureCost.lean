import Analysis.QRACMPreparedCaptureSetup
import Analysis.QRACMPreparedTapedMarker

/-! Cost of building both retained half banks for the whole classical tape. -/
namespace PESS.QRACMPrepared

open WindowCappedTables WindowCappedCoverage WindowCappedPivot DenseAlgorithmTape PivotAccess
open scoped BigOperators

noncomputable section

variable (left right : List ℕ) (dl dr t : ℕ)

/-- The captured records are built once and reused by every search stage. -/
def tapeCaptureWork (seeds : Tape (Seeds left right dl dr) t) : ℕ :=
  ∑ i : Fin t, (QRACMPreparedCaptureSetup.physicalWork left dl (select seeds i).1 +
    QRACMPreparedCaptureSetup.physicalWork right dr (select seeds i).2)

def halfCaptureBound (ws : List ℕ) (d : ℕ) : ℕ :=
  let t := 4000*SmallSchedule.w ws d
  let b := pivotCap ws.length d (SmallSchedule.w ws d)
  t*((8*ws.length+2*ws.sum.size+5*(b.log2+1)+31)*b+ws.length+ws.sum.size+6)+2

theorem tapeCaptureWork_bound (seeds : Tape (Seeds left right dl dr) t) :
    tapeCaptureWork left right dl dr t seeds ≤ t*(halfCaptureBound left dl + halfCaptureBound right dr) := by
  calc
    _ ≤ ∑ _ : Fin t, (halfCaptureBound left dl + halfCaptureBound right dr) :=
      Finset.sum_le_sum (fun i _ => Nat.add_le_add (QRACMPreparedCaptureSetup.physical_work_bound left dl (select seeds i).1)
        (QRACMPreparedCaptureSetup.physical_work_bound right dr (select seeds i).2))
    _ = _ := by simp

end
end PESS.QRACMPrepared
