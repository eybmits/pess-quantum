import Historical.IntegerFairBits

/-! A dyadic ticket assembled from independent ordinary fair bits.
The finite word arithmetic counts read/branch, doubling, addition and loop
overhead. A rejected rank consumes its work before the next ticket. -/
namespace PESS.IntegerRankTickets
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape PrimeHash IntegerFairProgram
open DenseAlgorithmRejection IntegerRankControl IntegerRankDraw

def extend (w : ℕ) : Fin 2 × Fin (2^w) ≃ Fin (2^(w+1)) :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (pow_succ 2 w).symm)

def word : (w : ℕ) → Tape (Fin 2) w → Fin (2^w) × ℕ
  | 0,_ => (0,1)
  | w+1,(b,t) =>
    let prev := word w t
    (extend w (b,prev.1),prev.2+5)

theorem word_value (w : ℕ) (b : Fin 2) (t : Tape (Fin 2) w) :
    (word (w+1) (b,t)).1.val=b.val+2*(word w t).1.val := rfl

theorem word_work (w : ℕ) (t : Tape (Fin 2) w) : (word w t).2=5*w+1 := by
  induction w with
  | zero => rfl
  | succ w ih => obtain ⟨b,tail⟩ := t; simp [word,ih,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]

theorem word_mean (w : ℕ) (f : Fin (2^w) → ℝ) :
    (tapeLaw (uniformLaw (Fin 2)) w).expect (fun t => f (word w t).1) =
      (uniformLaw (Fin (2^w))).expect f := by
  induction w with
  | zero =>
    rw [tapeLaw,pure_expect]
    simp [word,Law.expect,uniformLaw]
  | succ w ih =>
    rw [tape_expect_succ]
    change (uniformLaw (Fin 2)).expect (fun b => (tapeLaw (uniformLaw (Fin 2)) w).expect
      (fun t => f (extend w (b,(word w t).1))))=_
    have each (b : Fin 2) := ih (fun x => f (extend w (b,x)))
    simp only [each]
    exact (uniform_prod (fun z => f (extend w z))).symm.trans (uniform_equiv (extend w) f)

noncomputable def wordLaw (w : ℕ) := mapLaw (tapeLaw (uniformLaw (Fin 2)) w) (fun t => (word w t).1)
theorem word_law (w : ℕ) : wordLaw w=SearchTrace.fairBitsLaw w := by
  rw [SearchTrace.fairBitsLaw_uniform]
  apply law_eq_of_expect
  intro f
  rw [wordLaw,DenseAlgorithmLaw.map_expect,word_mean]

def scan (m : ℕ) : {t : ℕ} → Tape (Rank m) t → Option (Fin m) × ℕ
  | 0,_ => (none,1)
  | _+1,(x,xs) => if h : x.val<m then (some ⟨x.val,h⟩,4)
                   else let rest := scan m xs
                        (rest.1,rest.2+4)

theorem scan_value (m t : ℕ) (h : Tape (Rank m) t) :
    (scan m h).1=narrow m (tapeRead m t h) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨x,xs⟩ := h
    by_cases b : x.val<m <;> simp [scan,tapeRead,reject,accept,b,narrow,ih]

theorem scan_cost (m t : ℕ) (h : Tape (Rank m) t) : (scan m h).2 ≤ 4*t+1 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    obtain ⟨x,xs⟩ := h
    have H := ih xs
    simp only [scan]
    split <;> dsimp only <;> omega

/-- An eager pass builds every word. One scan then performs finite comparisons
and builds the accepted rank. The bound includes one write per tape entry. -/
theorem controls (m calls : ℕ) (hm : 0<m) :
    rejectionCap calls * (5*m.size+2) + (4*rejectionCap calls+1) ≤ 12*(rejectionCap calls*m.size) := by
  have w := Nat.size_pos.mpr hm
  have t : 0<rejectionCap calls := by unfold rejectionCap; positivity
  have H := Nat.le_mul_of_pos_right (rejectionCap calls) w
  nlinarith

def extraCap {A : Type} (calls : ℕ) : {d : ℕ} → Program A d → ℕ
  | _,.ret _ => 0
  | _,.rank m _ next => rejectionCap calls*(5*m.size+2)+(4*rejectionCap calls+1)+
      Finset.univ.sup (fun i => extraCap calls (next i))

theorem program_controls {A : Type} (calls : ℕ) {d : ℕ} (p : Program A d) :
    extraCap calls p ≤ 12*bitCap calls p := by
  induction p with
  | ret => simp [extraCap,bitCap]
  | rank m pos next ih =>
    simp only [extraCap,bitCap]
    rw [Nat.mul_add 12]
    apply Nat.add_le_add (controls m calls pos)
    apply Finset.sup_le
    intro i _
    exact (ih i).trans (Nat.mul_le_mul_left 12 (Finset.le_sup (f:=fun j => bitCap calls (next j)) (Finset.mem_univ i)))

end PESS.IntegerRankTickets
