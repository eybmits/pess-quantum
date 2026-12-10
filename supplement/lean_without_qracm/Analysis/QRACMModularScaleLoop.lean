import Analysis.QRACMModularRunRecovery
import PESS.NativeCoreExecution

/-! The public guess loop writes each scale and doubles it for the next
iteration. The same list supplies the stopping schedule and its cost. -/
namespace PESS.QRACMModularScaleLoop
open QuantumUniformSolver

def make : ℕ → ℕ → List ℕ × ℕ
  | 0,_ => ([],1)
  | n+1,v => let t := make n (2*v); (v::t.1,t.2+4)

theorem words (n v : ℕ) : (make n v).1=(List.range n).map (fun i=>2^i*v) ∧ (make n v).2=4*n+1 := by
  induction n generalizing v with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have H := ih (2*v)
    constructor
    · simp only [make,H.1,List.range_succ_eq_map,List.map_cons,List.map_map,pow_zero,one_mul]
      congr 1; apply List.map_congr_left; intro i _
      simp [pow_succ]; ring
    · change (make n (2*v)).2+4=4*(n+1)+1; rw [H.2]; omega

theorem schedule (n : ℕ) : (make (n+2) 1).1=guessSchedule (2^n) ∧ (make (n+2) 1).2=4*(n+2)+1 := by
  have H := words (n+2) 1
  simpa only [guessSchedule,Nat.log2_two_pow,mul_one] using H

theorem member {n B : ℕ} (h : B∈(make (n+2) 1).1) : 1≤B ∧ B≤2*2^n := by
  rw [(schedule n).1,guessSchedule,Nat.log2_two_pow] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have j := List.mem_range.mp hi
  exact ⟨Nat.one_le_pow _ _ (by decide), (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤n+1)).trans_eq (by ring)⟩

end PESS.QRACMModularScaleLoop
