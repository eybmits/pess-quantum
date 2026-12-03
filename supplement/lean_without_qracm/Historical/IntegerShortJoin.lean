import Historical.IntegerHeadlineBuckets
import Analysis.IntegerHeadlineBudget

/-! One ordinary radix-trie lookup per candidate, at the bit width of twice
the sum of the left weights. Insertion processes the left list from right to
left, preserving exactly the representative chosen by the balanced tree. -/
namespace PESS.IntegerShortWork
open PESSProof.Dictionary IntegerHeadlineBuckets

abbrev Word := List Sign

/-- Keep the tight recurrence for signed sums, charging every pair of cells. -/
def signed : List ℕ → Word → ℤ × ℕ
  | w::ws, s::ss =>
    let rest := signed ws ss
    (term w s + rest.1,rest.2+1)
  | _, _ => (0,1)

theorem signed_spec (ws : List ℕ) (x : Word) :
    (signed ws x).1 = value ws x ∧ (signed ws x).2 ≤ ws.length+1 := by
  induction ws generalizing x with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons w ws ih => cases x with
    | nil => simp [signed,value]
    | cons s x =>
      obtain ⟨a,b⟩ := ih x
      exact ⟨congrArg (term w s + ·) a, by simpa only [signed,List.length_cons] using Nat.add_le_add_right b 1⟩

private theorem value_range (ws : List ℕ) (x : Word) :
    -(ws.sum:ℤ) ≤ value ws x ∧ value ws x ≤ (ws.sum:ℤ) := by
  rw [value_as_difference]
  have l := PESSProof.Integer.selectedSum_le ws (pos x)
  have r := PESSProof.Integer.selectedSum_le ws (neg x)
  omega

/-- Signed values in [-s,s] are stored at natural addresses 0 through 2s. -/
def key (s : ℕ) (v : ℤ) := (v+(s:ℤ)).toNat

def read (s : ℕ) (t : Trie) (data : Array Word) (v : ℤ) : Option Word × ℕ :=
  if -(s:ℤ) ≤ v ∧ v ≤ (s:ℤ) then
    let node := follow (2*s).size (key s v) t
    (node.1.2.head?.bind (fun i => data[i.toNat]?),node.2+6)
  else (none,2)

private theorem read_insert (s : ℕ) (u : ℤ) (range : -(s:ℤ) ≤ u ∧ u ≤ (s:ℤ))
    (off : ℕ) (t : Trie) (data : Array Word) (v : ℤ) :
    (read s (insert (2*s).size (key s u) (off:ℤ) t).1 data v).1 =
      if u=v then data[off]? else (read s t data v).1 := by
  unfold read
  by_cases hv : -(s:ℤ) ≤ v ∧ v ≤ (s:ℤ)
  · rw [ite_eq_left hv,ite_eq_left hv]
    have bound (w : ℤ) (h : -(s:ℤ) ≤ w ∧ w ≤ (s:ℤ)) : key s w < 2^(2*s).size :=
      lt_of_le_of_lt (by unfold key; omega) (Nat.lt_size_self (2*s))
    dsimp only
    rw [follow_insert _ _ _ (bound _ range) (bound _ hv)]
    by_cases eq : u=v
    · simp [eq,add]
    · have neq : key s u ≠ key s v := by unfold key; omega
      simp [eq,neq]
  · simp [hv,show u≠v by rintro rfl; exact hv range]

def build (ws : List ℕ) (s : ℕ) : ℕ → List Word → Trie × ℕ
  | _, [] => (.empty,0)
  | off, x::xs =>
    let sub := build ws s (off+1) xs
    let k := signed ws x
    let out := insert (2*s).size (key s k.1) (off:ℤ) sub.1
    (out.1,sub.2+k.2+out.2+4)

theorem read_build (ws : List ℕ) (xs : List Word) (off : ℕ) (data : Array Word)
    (loc : ∀ i<xs.length, data[off+i]? = xs[i]?) (v : ℤ) :
    (read ws.sum (build ws ws.sum off xs).1 data v).1 = (sumIndex (value ws) xs)[v]? := by
  induction xs generalizing off with
  | nil => simp only [build,read,follow_empty,sumIndex]; split <;> rfl
  | cons x xs ih =>
    have hd : data[off]? = some x := by simpa using loc 0 (by simp)
    have next : ∀ i < xs.length, data[off+1+i]? = xs[i]? := by
      intro i hi
      simpa [show off+1+i = off+(i+1) by omega] using loc (i+1) (by simp [hi])
    simp only [build,(signed_spec _ _).1,sumIndex,Std.TreeMap.getElem?_insert]
    rw [read_insert _ _ (value_range _ _),ih _ next]
    by_cases eq : value ws x=v
    · simp [eq,hd]
    · have ne : compare (value ws x) v ≠ .eq := by simpa using eq
      simp [eq,ne]

def first {A B : Type} (act : A → Option B × ℕ) : List A → Option B × ℕ
  | [] => (none,1)
  | x::xs =>
    let r := act x
    match r.1 with
    | some y => (some y,r.2+1)
    | none => let sub := first act xs; (sub.1,sub.2+r.2+1)

theorem first_value {A B : Type} (act : A → Option B × ℕ) (ls : List A) :
    (first act ls).1 = ls.findSome? (fun x => (act x).1) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases h : (act x).1 <;> simp [first,h,List.findSome?,ih]

theorem first_cost {A B : Type} (act : A → Option B × ℕ) (ls : List A) (K : ℕ)
    (bound : ∀ x∈ls, (act x).2 ≤ K) : (first act ls).2 ≤ (K+1)*ls.length+1 := by
  induction ls with
  | nil => simp [first]
  | cons x xs ih =>
    have hx := bound x (by simp)
    have ht := ih (fun y hy => bound y (by simp [hy]))
    simp only [first,List.length_cons,Nat.mul_succ]
    split <;> omega

def trieJoin (lw rw : List ℕ) (ls rs : List Word) : Option (Word × Word) × ℕ :=
  let s := lw.sum
  let t := build lw s 0 ls
  let data := ls.toArray
  let out := first (fun r =>
    let k := signed rw r
    let y := read s t.1 data (-k.1)
    (y.1.map (fun l => (l,r)), k.2+y.2+1)) rs
  (out.1,out.2+t.2+ls.length+lw.length+3)

theorem trieJoin_value (lw rw : List ℕ) (ls rs : List Word) :
    (trieJoin lw rw ls rs).1 = join lw rw ls rs := by
  simp only [trieJoin,first_value,join,(signed_spec _ _).1]
  apply congrArg (fun f => rs.findSome? f)
  funext r
  rw [read_build lw ls 0 ls.toArray (by simp)]

theorem trieJoin_work (lw rw : List ℕ) (ls rs : List Word) :
    (trieJoin lw rw ls rs).2 ≤ (lw.length+rw.length+(2*lw.sum).size+12)*
       (ls.length+rs.length)+lw.length+4 := by
  let s := lw.sum
  have hb (off : ℕ) : (build lw s off ls).2 ≤ (lw.length+(2*s).size+6)*ls.length := by
    induction ls generalizing off with
    | nil => simp [build]
    | cons x xs ih =>
      have sub := ih (off+1)
      have sk := (signed_spec lw x).2
      simp only [build,insert_work,List.length_cons,Nat.mul_succ]
      omega
  have hr (t : Trie) (data : Array Word) (v : ℤ) : (read s t data v).2 ≤ (2*s).size+7 := by
    simp only [read]
    split <;> simp [follow_work]
  let act (r : Word) := let k := signed rw r
                        let y := read s (build lw s 0 ls).1 ls.toArray (-k.1)
                        (y.1.map (fun l => (l,r)),k.2+y.2+1)
  have ha (r : Word) : (act r).2 ≤ rw.length+(2*s).size+9 := by
    have h₁ := (signed_spec rw r).2
    have h₂ := hr (build lw s 0 ls).1 ls.toArray (-(signed rw r).1)
    dsimp only [act]
    omega
  have h₃ := first_cost act rs _ (fun r _ => ha r)
  have h₄ := hb 0
  change (first act rs).2+(build lw s 0 ls).2+ls.length+lw.length+3 ≤ _
  change _ ≤ (lw.length+rw.length+(2*s).size+12)*(ls.length+rs.length)+lw.length+4
  nlinarith only [h₃,h₄,Nat.zero_le (lw.length*rs.length),Nat.zero_le (rw.length*ls.length)]

end PESS.IntegerShortWork
