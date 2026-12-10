import Historical.PaddedDenseEncoding
import PESS.ClassicalCoordinates

namespace PESS.QRACMMeasuredPacking
open ClassicalCoordinates

/-- Count the numeric name used by the second specialized predicate. -/
def pack : List Bool → Run ℕ
  | [] => ⟨0,[.write]⟩
  | b::bs =>
    let t := pack bs
    ⟨b.toNat+2*t.value,.read::.multiply::.add::.write::t.trace⟩

theorem pack_spec (xs : List Bool) :
    (pack xs).value=PaddedDense.code xs ∧ (pack xs).cost=4*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    constructor
    · simp [pack,PaddedDense.code,ih.1]
    · change (pack bs).cost+4=_; rw [ih.2,List.length_cons]; omega

@[simp] theorem pack_value (xs : List Bool) : (pack xs).value=PaddedDense.code xs := (pack_spec xs).1
end PESS.QRACMMeasuredPacking
