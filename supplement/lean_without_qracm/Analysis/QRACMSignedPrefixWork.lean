import Analysis.QRACMSignedPrefixExecution

/-! Outside the supplied sampler, every stage of the signed modular
solver is counted, including its finite fallback and original-index output. -/
namespace PESS.QRACMSignedPrefixWork
open HybridExecution QRACMExecutionBudget QRACMSignedPrefixExecution
open Classical PaperModular ModularBranchLaw FiniteAbelianPolynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def smallFee (m : ℕ) := 5*PaperWindowModular.polynomial m+8*m+3+
  PaperWindowModular.bits m+m+PaperWindowModular.records m 1
def smallCap := ∑i : Fin 4,smallFee i.val
def decodeFee (m : ℕ) := 2*((2*m+8)*m+1)+2*(m+1)^2+1
def prepareFee (m : ℕ) := 5*m+1+32*(m+1)^2
def runtime (t : ℕ → ℕ) (m : ℕ) := prepareFee m+(2*m+4)+(smallCap+QRACMModularController.totalTime t m+decodeFee m)
def qubits (b : ℕ → ℕ) (m : ℕ) := smallCap+QRACMModularController.space b m

theorem polynomials {t b : ℕ → ℕ} (ht : Bounded t) (hb : Bounded b) : Bounded (runtime t) ∧ Bounded (qubits b) := by
  let V := variable_bound
  have C : Bounded (fun _=>smallCap) := ⟨smallCap,0,by simp⟩
  let T := (QRACMModularController.polynomials ht hb).1
  let B := (QRACMModularController.polynomials ht hb).2
  have P : Bounded prepareFee := bound_of% 5*V+1+32*(V+1)^2
  have D : Bounded decodeFee := bound_of% 2*((2*V+8)*V+1)+2*(V+1)^2+1
  exact ⟨bound_of% P+(2*V+4)+(C+T+D),bound_of% C+B⟩

private theorem inside (f : Fin 4 → ℕ) (i : Fin 4) : f i≤∑ j,f j :=
  Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
private theorem finite (m : ℕ) (s : m<4) : smallFee m≤smallCap :=
  inside (fun i=>smallFee i.val) ⟨m,s⟩

variable (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length)
local notation "m₀" => prefixLength q
local notation "S" => ((q:ℝ)^((11:ℝ)/40))
local notation "prep" => (QRACMModularPrefix.prepare q a.get)
local notation "l₀" => (prep).1.1
local notation "r₀" => (prep).1.2

private theorem pay (n : ℕ) : (n:ℝ)≤n*S := by
  have one : (1:ℝ)≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left one (Nat.cast_nonneg n)

theorem small_fit (s : m₀<4) :
    Fits (QRACMSmallModular.run q a.get hp) ((smallCap:ℝ)*S) smallCap := by
  have H := QRACMSmallModular.resources q a.get hp
  have K := finite m₀ s
  have Q : PaperWindowModular.bits m₀≤smallCap := (by unfold smallFee; omega : PaperWindowModular.bits m₀≤smallFee m₀).trans K
  have R : max (m₀+PaperWindowModular.records m₀ 1) (8*m₀+3)≤smallCap :=
    (by unfold smallFee; omega : max (m₀+PaperWindowModular.records m₀ 1) (8*m₀+3)≤smallFee m₀).trans K
  have D : 5*PaperWindowModular.polynomial m₀+(8*m₀+3)≤smallCap :=
    (by unfold smallFee; omega : 5*PaperWindowModular.polynomial m₀+(8*m₀+3)≤smallFee m₀).trans K
  have powBound : (2:ℕ)^m₀≤2^3 := Nat.pow_le_pow_right (by decide) (by omega)
  have sq : Real.sqrt (((2:ℕ)^m₀:ℕ):ℝ)≤4 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by exact_mod_cast (show (2:ℕ)^m₀≤4^2 by omega)⟩
  apply of_path; intro i
  have c := (by exact_mod_cast D : (5*PaperWindowModular.polynomial m₀+(8*m₀+3):ℝ)≤smallCap).trans (pay q smallCap)
  have k := mul_le_mul_of_nonneg_left (add_le_add_left sq 1) (Nat.cast_nonneg (PaperWindowModular.polynomial m₀))
  have C := H.1 i
  refine ⟨?_,(H.2 i).1.trans Q,(by exact_mod_cast ((H.2 i).2.trans R) : (((QRACMSmallModular.run q a.get hp).usage i).retainedRecords:ℝ)≤smallCap).trans (pay q _)⟩
  apply C.trans; apply le_trans _ c
  push_cast at k ⊢; linarith only [k]

theorem decode_fit {ws : List ℕ} (x : Option (Witness ws)) (b : ℕ) :
    Fits (decode q a hp x) ((decodeFee m₀:ℝ)*S) b := by
  apply of_path; intro i
  cases x with
  | none =>
    have h : 1≤decodeFee m₀ := by unfold decodeFee; omega
    have w := (by exact_mod_cast h : ((1:ℕ):ℝ)≤decodeFee m₀).trans (pay q _)
    exact ⟨w,Nat.zero_le _,(by exact_mod_cast Nat.zero_le (decodeFee m₀) : ((0:ℕ):ℝ)≤decodeFee m₀).trans (pay q _)⟩
  | some p =>
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    have H := (QRACMModularPrefix.unpack_spec hm p.1.val p.2.val).2
    have C := (by exact_mod_cast H : ((QRACMModularPrefix.unpack hm p.1.val p.2.val).2:ℝ)≤decodeFee m₀).trans (pay q _)
    exact ⟨C,Nat.zero_le _,C⟩

variable (draw : ℕ → Execution (Option (ZMod q))) (t b : ℕ → ℕ)

theorem all_paths (H : ∀ G∈(QRACMModularScaleLoop.make (((l₀).length+(r₀).length)+2) 1).1,
    Fits (draw G) ((t m₀:ℝ)*S) (b m₀)) :
    Fits (solve q a hp draw) ((runtime t m₀:ℝ)*S) (qubits b m₀) := by
  let Q := qubits b m₀
  let B := ((smallCap+QRACMModularController.totalTime t m₀+decodeFee m₀:ℕ):ℝ)*S
  have bpos : 0≤B := by dsimp only [B]; positivity
  have pre := (QRACMModularPrefix.prepare_spec q a.get).2
  have w : ((prep).2:ℝ)≤(prepareFee m₀:ℝ)*S := (by exact_mod_cast pre : ((prep).2:ℝ)≤prepareFee m₀).trans (pay q _)
  let k := 2*m₀+4
  let h := halves q a hp
  let e := if m₀<4 then QRACMSmallModular.run q a.get hp else
    (QRACMModularController.solve l₀ r₀ q h.2.2.2.2.2 h.2.2.2.1 draw).bind (decode q a hp)
  have E : Fits e B Q := by
    dsimp only [e]
    split
    · rename_i s
      apply mono (small_fit q a hp s)
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show smallCap≤smallCap+QRACMModularController.totalTime t m₀+decodeFee m₀ by omega)
      · exact Nat.le_add_right ..
    · have X := QRACMModularController.solve_fit l₀ r₀ q h.2.2.2.2.2 h.2.2.2.1 draw t b h.2.1 h.2.2.1 h.2.2.2.2.1
          (by simpa only [h.1] using H)
      rw [congrArg (QRACMModularController.totalTime t) h.1,congrArg (QRACMModularController.space b) h.1] at X
      have root := QRACMExecutionBudget.bind _ (mono X le_rfl (show QRACMModularController.space b m₀≤Q from Nat.le_add_left ..))
        (fun a'=>decode_fit q a hp a' Q) (by positivity) (by positivity)
      apply mono root _ le_rfl
      dsimp only [B]; push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg smallCap) (show 0≤S by positivity)]
  have live := QRACMExecutionBudget.retain E bpos k (pay q k)
  let head : Usage := {classicalOps:=(prep).2,retainedRecords:=(prep).2}
  have T := QRACMExecutionBudget.prepend live (add_nonneg (by positivity) bpos) head w (Nat.zero_le Q) w
  apply mono T _ le_rfl
  dsimp only [runtime,k,B]; push_cast; ring_nf; rfl

end
end PESS.QRACMSignedPrefixWork
