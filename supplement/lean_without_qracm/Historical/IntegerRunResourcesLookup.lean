import Historical.IntegerRunResourcesRead

namespace PESS.IntegerRunResources
open CountingDigits CountingEncoding CountingAutomaton CorrectionRank CorrectionAccess
open IntegerHeadlinePrimary PivotAccess DictionaryWords PESSProof.Dictionary

def unpackCost : ℕ → List ℕ → Code × ℕ
  | 0, xs => (([],xs.map bitOf), xs.length+1)
  | _+1, [] => (([],[]),1)
  | h+1,x::xs =>
    let rest := unpackCost h xs
    ((signOf x :: rest.1.1,rest.1.2),rest.2+2)

theorem unpack_value (h : ℕ) (xs : List ℕ) : (unpackCost h xs).1 = unpack h xs := by
  induction h generalizing xs with
  | zero => simp [unpackCost,unpack]
  | succ h ih => cases xs <;> simp [unpackCost,ih,unpack]

theorem unpack_work (h : ℕ) (xs : List ℕ) : (unpackCost h xs).2 ≤ 2*xs.length+1 := by
  induction h generalizing xs with
  | zero => simp [unpackCost]; omega
  | succ h ih =>
    cases xs with
    | nil => simp [unpackCost]
    | cons x xs => have := ih xs; simp only [unpackCost,List.length_cons]; omega

def signedKey : List ℕ → List Sign → ℤ × ℕ
  | w::ws,x::xs =>
    let rest := signedKey ws xs
    (term w x + rest.1,rest.2+2)
  | _,_ => (0,1)

theorem signed_value (ws : List ℕ) (xs : List Sign) : (signedKey ws xs).1 = value ws xs := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih => cases xs <;> simp [signedKey,PESSProof.Dictionary.value,ih]

theorem signed_work (ws : List ℕ) (xs : List Sign) : (signedKey ws xs).2 ≤ 2*ws.length+1 := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    cases xs with
    | nil => simp [signedKey]
    | cons x xs => have := ih xs; simp only [signedKey,List.length_cons]; omega

def restoreCost : List Bool → List Sign → Option (List Bool) × ℕ
  | [],[] => (some [],1)
  | b::bs,s::ss =>
    let head := match b,s with
      | u,.zero => some u
      | false,.plus => some true
      | true,.minus => some false
      | _,_ => none
    match head with
    | none => (none,1)
    | some u =>
      let rest := restoreCost bs ss
      (rest.1.map (u::·),rest.2+2)
  | _,_ => (none,1)

theorem restore_value (xs : List Bool) (ss : List Sign) : (restoreCost xs ss).1 = restore xs ss := by
  induction xs generalizing ss with
  | nil => cases ss <;> rfl
  | cons b bs ih =>
    cases ss with
    | nil => rfl
    | cons s ss => cases b <;> cases s <;> simp [restoreCost,restore,ih]

theorem restore_work (xs : List Bool) (ss : List Sign) : (restoreCost xs ss).2 ≤ 2*ss.length+1 := by
  induction ss generalizing xs with
  | nil => cases xs <;> rfl
  | cons s ss ih =>
    cases xs with
    | nil => simp [restoreCost]
    | cons b bs =>
      have := ih bs
      cases b <;> cases s <;> simp [restoreCost] <;> omega

theorem restore_length (xs : List Bool) (ss : List Sign) (ys : List Bool)
    (ok : (restoreCost xs ss).1=some ys) : ys.length=ss.length := by
  rw [restore_value] at ok
  induction ss generalizing xs ys with
  | nil => cases xs <;> simp_all [restore]
  | cons s ss ih =>
    cases xs with
    | nil => simp [restore] at ok
    | cons b bs =>
      cases s <;> cases b <;> simp only [restore] at ok <;>
        first | contradiction | (obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp ok
                                 simp only [List.length_cons,ih _ _ ht])

/-- Four list-length traversals, two selected sums, and the final residue tests. -/
def validateCost (ws os : List ℕ) (Q : ℕ) (v : ℤ) (x : MaskPair) : Option MaskPair × ℕ :=
  let a := sumKey ws x.1
  let b := sumKey os x.2
  let tag := if x.1.length=ws.length ∧ x.2.length=os.length ∧
      ((a.1:ℤ)+b.1)%(Q:ℤ)=v%(Q:ℤ) then some x else none
  (tag,x.1.length+ws.length+x.2.length+os.length+a.2+b.2+8)

theorem validate_value (ws os : List ℕ) (Q : ℕ) (v : ℤ) (x : MaskPair) :
    (validateCost ws os Q v x).1 = ResidueQuery.validate ws os Q v x := by
  simp only [validateCost,ResidueQuery.validate,fullKey,fullValue,sumKey_value]
  rfl

theorem validate_work (ws os : List ℕ) (Q : ℕ) (v : ℤ) (x : MaskPair) :
    (validateCost ws os Q v x).2 ≤ x.1.length+x.2.length+2*(ws.length+os.length)+10 := by
  have := sumKey_work ws x.1
  have := sumKey_work os x.2
  simp only [validateCost]
  omega

/-- Bind with the cost of exactly the stages reached on this query. -/
def next {α β : Type} (s : Option α × ℕ) (f : α → Option β × ℕ) : Option β × ℕ :=
  match s.1 with
  | none => (none,s.2+1)
  | some x => let t := f x; (t.1,s.2+t.2+1)

theorem next_value {α β : Type} (s : Option α × ℕ) (f : α → Option β × ℕ) :
    (next s f).1 = s.1.bind (fun x => (f x).1) := by cases h : s.1 <;> simp [next,h]

theorem next_work {α β : Type} (s : Option α × ℕ) (f : α → Option β × ℕ) (K : ℕ)
    (h : ∀ x, s.1=some x → (f x).2 ≤ K) : (next s f).2 ≤ s.2+K+1 := by
  simp only [next]; split
  · dsimp only; omega
  · rename_i x hx; have := h x hx; dsimp only; omega

def hitCost (ws os : List ℕ) (row : Row) (r T k : ℕ) (v : ℤ) (z : Code) : Option Mask × ℕ :=
  let a := signedKey ws z.1
  let b := sumKey os z.2
  let out := lookupBoth row.primary row.secondary r T k (v-(a.1+b.1))
  (out.1,a.2+b.2+out.2+2)

theorem hit_value (ws os : List ℕ) (row : Row) (r T k : ℕ) (v : ℤ) (z : Code) :
    (hitCost ws os row r T k v z).1 =
      (lookupBoth row.primary row.secondary r T k (v-cost ws os z)).1 := by
  simp [hitCost,cost,signed_value,sumKey_value]

theorem hit_work (ws os : List ℕ) (row : Row) (r T k : ℕ) (v : ℤ) (z : Code) :
    (hitCost ws os row r T k v z).2 ≤ 2*ws.length+os.length+r.size+T+row.primary.depth+12 := by
  have := signed_work ws z.1
  have := sumKey_work os z.2
  have := lookupBoth_work row.primary row.secondary r T k (v-((signedKey ws z.1).1+(sumKey os z.2).1))
  simp only [hitCost]; omega

def reconstruct (z : Code) (u : Mask) : Option MaskPair × ℕ :=
  let out := restoreCost u z.1
  (out.1.map (·,z.2),out.2+1)

def readDigits (ws os : List ℕ) (row : Row) (r T k Q : ℕ) (v : ℤ) (xs : List ℕ) :
    Option MaskPair × ℕ :=
  let split := unpackCost ws.length xs
  let z := split.1
  let found := next (hitCost ws os row r T k v z) (reconstruct z)
  let valid := next found (validateCost ws os Q v)
  (valid.1,valid.2+split.2+1)

theorem digits_work (ws os : List ℕ) (row : Row) (r T k Q : ℕ) (v : ℤ) (xs : List ℕ) :
    (readDigits ws os row r T k Q v xs).2 ≤
      7*ws.length+3*os.length+3*xs.length+r.size+T+row.primary.depth+30 := by
  let z := (unpackCost ws.length xs).1
  have hs : z.1.length ≤ ws.length := by simp [z,unpack_value,unpack]
  have ho : z.2.length ≤ xs.length := by simp [z,unpack_value,unpack]
  let search := hitCost ws os row r T k v z
  let found := next search (reconstruct z)
  have a := hit_work ws os row r T k v z
  have b := next_work search (reconstruct z) (2*ws.length+2) (by
    intro u _
    have := restore_work u z.1
    simp only [reconstruct]; omega)
  have c := next_work found (validateCost ws os Q v) (3*ws.length+2*os.length+xs.length+10) (by
    intro xy h
    change (next search (reconstruct z)).1 = some xy at h
    rw [next_value] at h
    obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hu
    have := restore_length u z.1 x hx
    exact (validate_work ws os Q v (x,z.2)).trans (by dsimp only; omega))
  have uu := unpack_work ws.length xs
  change (next found (validateCost ws os Q v)).2+(unpackCost ws.length xs).2+1 ≤ _
  change search.2 ≤ _ at a
  change found.2 ≤ _ at b
  omega

def readWithCost {m : ℕ} [NeZero m] (ws os : List ℕ) (row : Row) (b : PreparedBin m)
    (steps : List (Step (2*m))) (cap rank r T k Q : ℕ) (v : ℤ) : Option MaskPair × ℕ :=
  if b.size ≤ cap ∧ rank < b.size then
    let out := next (decodeCost b steps rank) (readDigits ws os row r T k Q v)
    (out.1,out.2+2)
  else (none,2)

theorem read_value {m : ℕ} [NeZero m] (ws os : List ℕ) (row : Row) (b : PreparedBin m)
    (cap rank r T k Q : ℕ) (v : ℤ) :
    (readWithCost ws os row b (boxSteps b.digits) cap rank r T k Q v).1 =
      readRow ws os row b cap rank r T k Q v := by
  simp only [readWithCost,readRow]
  split
  · simp [next_value,decodeCost_value,readDigits,unpack_value,hit_value,reconstruct,
      restore_value,validate_value,Option.bind_assoc,Option.map_eq_bind]
  · rfl

theorem read_work {m : ℕ} [NeZero m] (ws os : List ℕ) (row : Row) (b : PreparedBin m)
    (cap rank r T k Q : ℕ) (v : ℤ) :
    (readWithCost ws os row b (boxSteps b.digits) cap rank r T k Q v).2 ≤
      12*bitLength b.digits + 5*b.digits.length +
      7*ws.length+3*os.length+r.size+T+row.primary.depth+38 := by
  have a := decodeCost_work b rank
  have bnd := next_work (decodeCost b (boxSteps b.digits) rank) (readDigits ws os row r T k Q v)
    (7*ws.length+3*os.length+3*b.digits.length+r.size+T+row.primary.depth+30) (by
      intro xs hx
      simpa only [decodeCost_length b rank xs hx] using digits_work ws os row r T k Q v xs)
  simp only [readWithCost]
  split <;> dsimp only <;> omega

end PESS.IntegerRunResources
