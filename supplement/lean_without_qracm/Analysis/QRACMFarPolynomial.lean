import Analysis.QRACMFarScheduleWork
import Analysis.FiniteAbelianPolynomial

/-! Polynomial closure for every explicit coefficient in the physical far
branch's time and space theorem. -/
namespace PESS.QRACMFarPolynomial

open FiniteAbelianPolynomial QRACMFarMetadataWork QRACMFarSpaceWork QRACMFarScheduleWork
open QRACMConcreteSearchWork

private theorem mono {f g : ℕ → ℕ} (h : Bounded g) (fits : ∀ n,f n≤g n) : Bounded f := by
  obtain ⟨C,d,cap⟩ := h
  exact ⟨C,d,fun n => (fits n).trans (cap n)⟩

private theorem size {f : ℕ → ℕ} (h : Bounded f) : Bounded (fun n => (f n).size) :=
  mono h (fun n => Nat.size_le.mpr (Nat.lt_two_pow_self ..))

private theorem maximum {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun n => max (f n) (g n)) :=
  mono (add hf hg) (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

private theorem zeta_bounded : Bounded QRACMFarList.zeta :=
  bound_of% 64^2*(2*variable_bound+1)^2

theorem width_parameter : Bounded W := bound_of% 1000*(1+3*(variable_bound+1+1)*(2*variable_bound))

theorem bucket_parameter : Bounded T :=
  bound_of% 1+1000*(16*width_parameter)*(3*(variable_bound+1+1))*(2*variable_bound)

private theorem hash_parameter : Bounded (fun n => ConcreteDense.hashLoss (n+1) (2*n)) :=
  bound_of% 18*(variable_bound+1+1)^2*(2*variable_bound)^2

theorem overhead_parameter : Bounded Pmax :=
  bound_of% 1024*(hash_parameter+2)+32000*width_parameter^2*bucket_parameter+8000*width_parameter^2

theorem width_bounded : Bounded widthEnvelope :=
  bound_of% 80+5*width_parameter+6*(variable_bound+1)+2*bucket_parameter+5*(variable_bound+4)+4*variable_bound

theorem steps_bounded : Bounded stepsEnvelope := bound_of% 102*(variable_bound+1)+640+52*width_parameter

theorem ticket_bounded : Bounded ticketEnvelope :=
  bound_of% 52+3*variable_bound+2*width_parameter+bucket_parameter+2*overhead_parameter

theorem rounds_bounded : Bounded roundsEnvelope :=
  bound_of% (32*overhead_parameter+4)*(16*(4096*overhead_parameter^2)*zeta_bounded)+256*overhead_parameter^3+8

private theorem finite_gates {f : ℕ → ℕ} (h : Bounded f) :
    Bounded (fun n => FiniteAbelianUniformExecution.gateBound (f n)) :=
  bound_of% 3*(h+2*(12*((h+1+1)+86*(h+1+1)^2)+2)+8)+120*(h+1)+30

private theorem finite_bits {f : ℕ → ℕ} (h : Bounded f) :
    Bounded (fun n => FiniteAbelianUniformExecution.bitBound (f n)) :=
  bound_of% (h+1)+3*((h+1+1)+86*(h+1+1)^2)+2+(h+1)+16*(h+1)+4

private theorem rank_events {f : ℕ → ℕ} (h : Bounded f) :
    Bounded (fun n => QRACMNativeRanks.eventBound (f n)) := by
  have gates := finite_gates h
  exact bound_of% gates+h+1

theorem search_bounded : Bounded searchEnvelope := by
  have ranks := rank_events ticket_bounded
  exact bound_of% ranks+2*(width_bounded+2)+
    (4000*(2+steps_bounded+1)*(width_bounded+1)^2*(steps_bounded+1)+393+(150*(width_bounded+3)+30))

theorem seed_bounded : Bounded seedEnvelope := by
  have h : Bounded (fun n => n+6) := bound_of% variable_bound+6
  have ranks := rank_events h
  exact bound_of% 3*(4000*width_parameter+3)*ranks

private theorem short_bounded : Bounded (fun n => QRACMFarShortWork.shortCoeff (n+1) (2*n)) :=
  bound_of% (variable_bound+1+1)*(4*(7*(variable_bound+1)+2*variable_bound+18)+8*(variable_bound+1)+17)+
    (variable_bound+1)+3

private theorem table_bounded : Bounded (fun n => QRACMConcreteTableWork.tableCoeff (n+1) (n+1) (2*n) (W n)) := by
  have dim : Bounded (fun n => n+1) := bound_of% variable_bound+1
  have someBits : Bounded (fun n => (W n).size) := size width_parameter
  have p : Bounded (fun n => QRACMConcreteTableWork.primeFactor (n+1)) := bound_of% 40*(dim+1)+19
  have r : Bounded (fun n => QRACMConcreteTableWork.radiusFactor (n+1) (n+1)) := by
    have choices : Bounded (fun n => 2*(n+1)+(n+1)) := bound_of% 2*dim+dim
    exact bound_of% 28*dim+8+dim+28*choices*(dim+1)+8*(dim+1)+choices
  have row : Bounded (fun n => QRACMConcreteTableWork.rowPrepFactor (n+1) (2*n) (W n)) :=
    bound_of% (4000*width_parameter)*(15*dim+10+
      (4*dim+2*(2*variable_bound)+(dim+2)+5*(3+someBits+dim+1)+18))*(16*width_parameter)
  exact bound_of% (p+r)*2^30+(p+row)*2^9*(dim+1)+4000*width_parameter*(dim+2*variable_bound+5)

theorem classical_bounded : Bounded ordinaryEnvelope := bound_of% 2*short_bounded+3*table_bounded

private theorem records_bounded : Bounded recordFactorEnvelope := by
  have logs : Bounded recordLogEnvelope := bound_of% 6+width_parameter+(variable_bound+1)
  exact bound_of% 8*(variable_bound+1)+4*variable_bound+10*logs+2*(variable_bound+4)+2*bucket_parameter+39

theorem capture_bounded : Bounded captureEnvelope :=
  bound_of% records_bounded*(4000*width_parameter)*(16*width_parameter)*2^9*(variable_bound+1+1)+
    (4000*width_parameter)*(variable_bound+1+2*variable_bound+7)+2

theorem sort_bounded : Bounded sortEnvelope :=
  bound_of% 15*(20+2*overhead_parameter+zeta_bounded+variable_bound)

theorem workspace_bounded : Bounded workspaceEnvelope := by
  have h : Bounded (fun n => n+6) := bound_of% variable_bound+6
  have seeds := finite_bits h
  have ticket := finite_bits ticket_bounded
  have phase : Bounded (fun n => QRACMConcretePhaseWork.bitBound 2 (widthEnvelope n) (stepsEnvelope n)) :=
    bound_of% 200*(2+steps_bounded+1)*(width_bounded+1)^2*(steps_bounded+1)+54
  have diffusion : Bounded (fun n => 16*(widthEnvelope n+3)+4) := bound_of% 16*(width_bounded+3)+4
  exact maximum seeds (maximum ticket (maximum phase diffusion))

private theorem table_cells_bounded : Bounded tableEnvelope :=
  bound_of% (6*(variable_bound+1)+2)*4*(variable_bound+2)*2^30+
    (4000*width_parameter)*(16*width_parameter)*(19+2*width_parameter+(variable_bound+1))*2^9*(variable_bound+2)+
    (4000*width_parameter+(6*(variable_bound+1)+2)+1)

theorem cells_bounded : Bounded cellsEnvelope :=
  bound_of% 4*table_cells_bounded+2*(variable_bound+4)*rounds_bounded+2

theorem trial_bounded : Bounded trialEnvelope :=
  bound_of% (classical_bounded+2*capture_bounded+sort_bounded*rounds_bounded)+
    rounds_bounded*search_bounded+seed_bounded+cells_bounded

theorem schedule_bounded : Bounded scheduleEnvelope :=
  bound_of% (variable_bound+1)*(30*overhead_parameter)*trial_bounded

end PESS.QRACMFarPolynomial
