import Analysis.QRACMSectorSource
import Analysis.FiniteAbelianPolynomial

/-! Native rank preparation and modular key evaluation use polynomially many
gates and qubits on the actual reduced prefix. -/
namespace PESS.QRACMSectorBudget
open QRACMSectorExecution QRACMSectorKey FiniteAbelianPolynomial
open FiniteAbelianUniformExecution QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 650000

theorem sum_le (ws : List ℕ) {q : ℕ} (h : ∀ a∈ws,a<q) : ws.sum≤ws.length*q := by
  induction ws with
  | nil => simp
  | cons a xs ih =>
    have v := h a (by simp)
    have t := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega

theorem span {l r : List ℕ} {q : ℕ} (red : ∀a∈l++r,a<q) (hq : q<2^(l.length+r.length)) :
    (l.sum+r.sum).size≤2*(l.length+r.length) := by
  let n := l.length+r.length
  have H := sum_le (l++r) red
  simp only [List.sum_append,List.length_append] at H
  apply Nat.size_le.mpr
  calc _ ≤ n*q := H
       _ ≤ 2^n*q := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
       _ < 2^n*2^n := Nat.mul_lt_mul_of_pos_left hq (by positivity)
       _ = _ := by rw [←pow_add]; congr 1; dsimp only [n]; omega

def words (n : ℕ) := 4*n+2
def nodes (n : ℕ) := 2*words n+1+43*(words n+1)^2*(7*n+5)
def gateCap (n : ℕ) := gateBound (n+1)+12*nodes n+2*words n+2
def bitCap (n : ℕ) := bitBound (n+1)+2*words n+3*nodes n+words n+2

theorem polynomials : Bounded gateCap ∧ Bounded bitCap := by
  let V := variable_bound
  have W : Bounded words := bound_of% 4*V+2
  have N : Bounded nodes := bound_of% 2*W+1+43*(W+1)^2*(7*V+5)
  have L : Bounded (fun n => n+1) := bound_of% V+1
  have g : Bounded (fun n=>gateBound (n+1)) :=
    bound_of% 3*(L+2*(12*((L+1)+1+86*((L+1)+1)^2)+2)+8)+120*(L+1)+30
  have b : Bounded (fun n=>bitBound (n+1)) :=
    bound_of% (L+1)+3*((L+1)+1+86*((L+1)+1)^2)+2+(L+1)+16*(L+1)+4
  exact ⟨bound_of% g+12*N+2*W+2,bound_of% b+2*W+3*N+W+2⟩

private theorem mono_caps {b c : ℕ} (h : b ≤ c) : gateBound b ≤ gateBound c ∧ bitBound b ≤ bitBound c := by
  constructor
  · unfold gateBound; gcongr
  · unfold bitBound; gcongr

/-- Two single-wire flips clear the deterministic success flag and complement
the high rank bit. Zero extension uses the reserved wires of the key loader. -/
theorem bounds (l r : List ℕ) (q : ℕ) [NeZero q] (red : ∀ a∈l++r,a<q) (balance : l.length≤r.length)
    (hq : q<2^(l.length+r.length)) (inverse : Bool) :
    let n := l.length+r.length
    cost (QRACMSectorRank.count l r) inverse+events l r q+2≤gateCap n ∧
    bits (QRACMSectorRank.count l r)+qubits l r q+2≤bitCap n := by
  intro n
  have sm := span red hq
  have qb := Nat.size_le.mpr hq
  have widthFit : W l r q≤words n := by unfold W width words; dsimp only [n]; omega
  have graph : QRACMSectorExecution.nodes l r q≤nodes n := by
    unfold nodes QRACMSectorExecution.nodes; dsimp only [n]; gcongr
  have key := load_cost l r q
  obtain ⟨gate,space⟩ := costs (QRACMSectorRank.count l r) inverse
  rw [QRACMSectorRank.width l r balance] at gate space
  have rlen : r.length+1≤n+1 := by dsimp only [n]; omega
  obtain ⟨gates,live⟩ := mono_caps rlen
  constructor
  · unfold gateCap
    rw [show gateBound (n+1)+12*nodes n+2*words n=gateBound (n+1)+(12*nodes n+2*words n) by omega]
    exact Nat.add_le_add_right ((Nat.add_le_add (gate.trans gates) key.1).trans
      (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left 12 graph) (Nat.mul_le_mul_left 2 widthFit)) _)) 2
  · have K := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 widthFit) (Nat.mul_le_mul_left 3 graph)) widthFit
    unfold bitCap
    rw [show bitBound (n+1)+2*words n+3*nodes n+words n=bitBound (n+1)+(2*words n+3*nodes n+words n) by omega]
    exact Nat.add_le_add_right (Nat.add_le_add (space.trans live) (key.2.trans K)) 2

end
end PESS.QRACMSectorBudget
