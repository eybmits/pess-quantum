import Analysis.QRACMPreparedCoefficientAngle
import Analysis.QRACMPreparedPaddedLoad

/-! Native counters for the compiled arithmetic and rotation bodies. -/
namespace PESS.QRACMPrepared

open QuantumAngleEncoding QuantumAlg RawNumeric

noncomputable section

set_option maxHeartbeats 1500000

attribute [local irreducible] nativeCoefficientAngle coefficientAngleWidth

variable {q : ℕ} [NeZero q]

theorem width_in_coefficientAngle (p s r : ℕ) (left right : List ℕ) :
    width r≤coefficientAngleWidth q p s r left right := by
  unfold coefficientAngleWidth anglePairWidth
  exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

/-- The arithmetic XOR word runs twice per rotation, with the first
angle used for both outer rotations. -/
def coefficientRotationEvents (S : Scalar) (r w : ℕ) [NeZero w] (h : width r≤w) : ℕ :=
  let g := fun beta => (nativeCoefficientAngle S r w beta h).eventCost.card
  4*g false + 2*g true + ((angleCode r false).length + (angleCode r true).length + (angleCode r false).length)

theorem coefficientRotationEvents_bound (S : Scalar) (r w : ℕ) [NeZero w] (h : width r≤w) :
    coefficientRotationEvents S r w h ≤
      6*(12*(4*w+1+559*(w+1)^2*(2*r^2+32*r+55))+2*width r) + 24*(r+5)+3 := by
  let ev := 12*(4*w+1+559*(w+1)^2*(2*r^2+32*r+55))+2*width r
  let a := (nativeCoefficientAngle S r w false h).eventCost.card
  let b := (nativeCoefficientAngle S r w true h).eventCost.card
  have ha : a≤ev := nativeCoefficientAngle_events S r w false h
  have hb : b≤ev := nativeCoefficientAngle_events S r w true h
  change 4*a+2*b+((angleCode r false).length + (angleCode r true).length + (angleCode r false).length) ≤
    6*ev+24*(r+5)+3
  rw [preparedAngleCode_gates]
  calc
    _ ≤ 4*ev+2*ev+(24*(r+5)+3) :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 ha) (Nat.mul_le_mul_left 2 hb)) _
    _ = _ := by ring

def nativeCoefficientLoadEvents (p s B r : ℕ) (left right : List ℕ) : ℕ :=
  coefficientRotationEvents (rawReciprocalScale s B) r (coefficientAngleWidth q p s r left right)
    (width_in_coefficientAngle (q:=q) p s r left right)

theorem nativeCoefficientLoadEvents_bound (p s B r : ℕ) (left right : List ℕ) :
    let w := coefficientAngleWidth q p s r left right
    nativeCoefficientLoadEvents (q:=q) p s B r left right ≤
      6*(12*(4*w+1+559*(w+1)^2*(2*r^2+32*r+55))+2*width r) + 24*(r+5)+3 :=
  coefficientRotationEvents_bound (rawReciprocalScale s B) r (coefficientAngleWidth q p s r left right)
    (width_in_coefficientAngle (q:=q) p s r left right)

end
end PESS.QRACMPrepared
