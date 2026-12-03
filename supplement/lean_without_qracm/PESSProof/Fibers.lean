import Std

/-!
# Finite fibers, address search, and ideal sampler mass

The flat search domain consists of pairs of an input and an address. The
decoder can depend on a target and an excluded word. Its outputs are checked
before use, so address completeness suffices; global soundness is unnecessary.
The last theorem concerns integer weights of the ideal squared-excess law.
-/

namespace PESSProof.Fibers

variable {X K A : Type}

def total {T : Type} (xs : List T) (f : T → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: tail => f x + total tail f

private theorem total_congr {T : Type} (xs : List T) (f g : T → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem total_add {T : Type} (xs : List T) (f g : T → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem total_mono {T : Type} (xs : List T) (f g : T → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem total_zero {T : Type} (xs : List T) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

private theorem total_one {T : Type} (xs : List T) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih, Nat.add_comm]

private theorem total_mem_le {T : Type} {xs : List T} {x : T} (hx : x ∈ xs)
    (f : T → Nat) : f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst a; simp [total]
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

variable [DecidableEq K]

def fiber (xs : List X) (key : X → K) (k : K) : List X :=
  xs.filter (fun x => decide (key x = k))

private theorem sum_needle (ks : List K) (k : K) (w : Nat) (hd : ks.Nodup) :
    total ks (fun j => if k = j then w else 0) = if k ∈ ks then w else 0 := by
  induction ks with
  | nil => simp [total]
  | cons j js ih =>
    have hs := List.nodup_cons.mp hd
    simp only [total, ih hs.2]
    by_cases h : k = j
    · subst j; simp [hs.1]
    · simp [h]

/-- Double counting a partition of a list by a duplicate-free list of keys. -/
theorem sum_fibers (xs : List X) (key : X → K) (ks : List K)
    (hd : ks.Nodup) (covers : ∀ x ∈ xs, key x ∈ ks) (f : X → Nat) :
    total ks (fun k => total (fiber xs key k) f) = total xs f := by
  induction xs with
  | nil =>
    simpa only [fiber, List.filter_nil, total] using total_zero ks
  | cons x xs ih =>
    calc
      _ = total ks (fun k => (if key x = k then f x else 0) + total (fiber xs key k) f) := by
        apply total_congr
        intro k _
        by_cases h : key x = k <;> simp [fiber, total, h]
      _ = _ := by
        rw [total_add, sum_needle ks (key x) (f x) hd, ite_eq_left (covers x (by simp))]
        rw [ih (fun y hy => covers y (by simp [hy]))]
        rfl

def size (xs : List X) (key : X → K) (k : K) := (fiber xs key k).length

def occupied (ks : List K) (f : K → Nat) := total ks (fun k => if f k = 0 then 0 else 1)

def deficit (xs : List X) (key : X → K) (ks : List K) :=
  xs.length - occupied ks (size xs key)

def nonsingletonCount (xs : List X) (key : X → K) :=
  total xs (fun x => if 2 ≤ size xs key (key x) then 1 else 0)

private theorem population (xs : List X) (key : X → K) (ks : List K)
    (hd : ks.Nodup) (covers : ∀ x ∈ xs, key x ∈ ks) :
    total ks (size xs key) = xs.length := by
  change total ks (fun k => (fiber xs key k).length) = xs.length
  simpa only [total_one] using sum_fibers xs key ks hd covers (fun _ => 1)

private theorem nonsingleton_partition (xs : List X) (key : X → K) (ks : List K)
    (hd : ks.Nodup) (covers : ∀ x ∈ xs, key x ∈ ks) :
    nonsingletonCount xs key =
      total ks (fun k => if 2 ≤ size xs key k then size xs key k else 0) := by
  rw [nonsingletonCount, ← sum_fibers xs key ks hd covers]
  apply total_congr
  intro k _
  have hsame : ∀ x ∈ fiber xs key k, key x = k := by
    intro x hx; simpa [fiber] using (List.mem_filter.mp hx).2
  rw [total_congr _ _ (fun _ => if 2 ≤ size xs key k then 1 else 0)
    (fun x hx => by rw [hsame x hx])]
  by_cases h : 2 ≤ size xs key k
  · simp only [h, ite_true, total_one]; rfl
  · simp only [h, ite_false, total_zero]

theorem deficit_le_nonsingleton (xs : List X) (key : X → K) (ks : List K)
    (hd : ks.Nodup) (covers : ∀ x ∈ xs, key x ∈ ks) :
    deficit xs key ks ≤ nonsingletonCount xs key := by
  rw [deficit, nonsingleton_partition xs key ks hd covers, ← population xs key ks hd covers]
  apply Nat.sub_le_of_le_add
  rw [occupied, ← total_add]
  apply total_mono
  intro k _
  split <;> split <;> omega

section WitnessSearch

variable [DecidableEq X]

/-- A verified address for target k and optional excluded word. -/
def valid (xs : List X) (key : X → K) (k : K) (ban : Option X) (y : X) : Bool :=
  decide (y ∈ xs ∧ key y = k ∧ some y ≠ ban)

abbrev Decoder (K X A : Type) := K → Option X → A → Option X

def witness (xs : List X) (key : X → K) (as : List A) (decode : Decoder K X A)
    (k : K) (ban : Option X) : Option X :=
  (as.filterMap (decode k ban)).find? (valid xs key k ban)

def Complete (xs : List X) (key : X → K) (as : List A) (decode : Decoder K X A) : Prop :=
  ∀ (y : X), y ∈ xs → ∀ ban : Option X, some y ≠ ban →
    ∃ a ∈ as, decode (key y) ban a = some y

private theorem witness_sound {xs : List X} {key : X → K} {as : List A}
    {decode : Decoder K X A} {k : K} {ban : Option X} {y : X}
    (h : witness xs key as decode k ban = some y) :
    y ∈ xs ∧ key y = k ∧ some y ≠ ban := by
  simpa [valid] using List.find?_some h

private theorem witness_exists {xs : List X} {key : X → K} {as : List A}
    {decode : Decoder K X A} (hc : Complete xs key as decode) {k : K} {ban : Option X}
    {y : X} (hy : y ∈ xs) (hk : key y = k) (hb : some y ≠ ban) :
    ∃ z, witness xs key as decode k ban = some z := by
  obtain ⟨a, ha, hw⟩ := hc y hy ban hb
  rw [hk] at hw
  have h : (witness xs key as decode k ban).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨y, List.mem_filterMap.mpr ⟨a,ha,hw⟩, by simp [valid, hy, hk, hb]⟩
  cases he : witness xs key as decode k ban with
  | none => simp [he] at h
  | some z => exact ⟨z, rfl⟩

/-- Actual search with a second pass excluding the witness returned in the first. -/
def recover (xs : List X) (key : X → K) (as : List A) (decode : Decoder K X A) (k : K) :
    Option (X × X) := do
  let u ← witness xs key as decode k none
  let v ← witness xs key as decode k (some u)
  pure (u,v)

theorem recover_of_pair {xs : List X} {key : X → K} {as : List A}
    {decode : Decoder K X A} (hc : Complete xs key as decode) {k : K}
    {y z : X} (hy : y ∈ xs) (hz : z ∈ xs) (hky : key y = k) (hkz : key z = k)
    (hne : y ≠ z) :
    ∃ u v, recover xs key as decode k = some (u,v) ∧
      u ∈ xs ∧ v ∈ xs ∧ key u = k ∧ key v = k ∧ u ≠ v := by
  obtain ⟨u, hu⟩ := witness_exists hc hy hky (by simp : some y ≠ none)
  have hU := witness_sound hu
  have hv : ∃ v, witness xs key as decode k (some u) = some v := by
    by_cases huy : u = y
    · subst u
      exact witness_exists hc hz hkz (by simpa using Ne.symm hne)
    · exact witness_exists hc hy hky (by simpa using Ne.symm huy)
  obtain ⟨v, hV⟩ := hv
  have hS := witness_sound hV
  exact ⟨u,v, by simp [recover,hu,hV], hU.1,hS.1,hU.2.1,hS.2.1,
    fun h => hS.2.2 (congrArg some h.symm)⟩

private theorem partner {xs : List X} {key : X → K} (hn : xs.Nodup) (x : X)
    (h : 2 ≤ size xs key (key x)) : ∃ y ∈ xs, key y = key x ∧ y ≠ x := by
  generalize he : fiber xs key (key x) = ys
  have hlen : 2 ≤ ys.length := by simpa [size,he] using h
  have hd : ys.Nodup := he ▸ hn.filter _
  have hm : ∀ y ∈ ys, y ∈ xs ∧ key y = key x := by
    intro y hy; rw [← he] at hy; simpa [fiber] using hy
  cases ys with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b tl =>
      by_cases ha : a = x
      · have hne : b ≠ a := fun eq => (List.nodup_cons.mp hd).1 (by simp [eq])
        exact ⟨b,(hm b (by simp)).1,(hm b (by simp)).2,ha ▸ hne⟩
      · exact ⟨a,(hm a (by simp)).1,(hm a (by simp)).2,ha⟩

def mark (xs : List X) (key : X → K) (decode : Decoder K X A) (x : X) (a : A) : Nat :=
  match decode (key x) (some x) a with
  | some y => if valid xs key (key x) (some x) y then 1 else 0
  | none => 0

def markedPairs (xs : List X) (key : X → K) (as : List A) (decode : Decoder K X A) :=
  total xs (fun x => total as (mark xs key decode x))

/-- Each input in a nonsingleton fiber yields a verified address paired with that input. -/
theorem mark_for_nonsingleton {xs : List X} {key : X → K} {as : List A}
    {decode : Decoder K X A} (hn : xs.Nodup) (hc : Complete xs key as decode)
    (x : X) (hx : 2 ≤ size xs key (key x)) :
    ∃ a ∈ as, mark xs key decode x a = 1 := by
  obtain ⟨y,hy,hk,hnx⟩ := partner hn x hx
  obtain ⟨a,ha,hw⟩ := hc y hy (some x) (by simpa using hnx)
  rw [hk] at hw
  exact ⟨a,ha,by simp [mark,hw,valid,hy,hk,hnx]⟩

theorem deficit_le_markedPairs (xs : List X) (key : X → K) (ks : List K) (as : List A)
    (decode : Decoder K X A) (hn : xs.Nodup) (hd : ks.Nodup)
    (covers : ∀ x ∈ xs, key x ∈ ks) (hc : Complete xs key as decode) :
    deficit xs key ks ≤ markedPairs xs key as decode := by
  apply Nat.le_trans (deficit_le_nonsingleton xs key ks hd covers)
  apply total_mono
  intro x _
  by_cases hx : 2 ≤ size xs key (key x)
  · obtain ⟨a,ha,h1⟩ := mark_for_nonsingleton hn hc x hx
    simpa [hx,h1] using total_mem_le ha (mark xs key decode x)
  · simp [hx]


/-- A decoder may also return a pair colliding at any key. -/
abbrev Answer (X : Type) := Sum X (X × X)
abbrev RichDecoder (K X A : Type) := K → Option X → A → Option (Answer X)

def VerifiedPair (xs : List X) (key : X → K) (uv : X × X) : Prop :=
  uv.1 ∈ xs ∧ uv.2 ∈ xs ∧ key uv.1 = key uv.2 ∧ uv.1 ≠ uv.2

instance {xs : List X} {key : X → K} {uv : X × X} : Decidable (VerifiedPair xs key uv) := by
  unfold VerifiedPair; infer_instance

def Accept (xs : List X) (key : X → K) (k : K) (ban : Option X) : Answer X → Prop
  | .inl y => y ∈ xs ∧ key y = k ∧ some y ≠ ban
  | .inr uv => VerifiedPair xs key uv

instance {xs : List X} {key : X → K} {k : K} {ban : Option X} {ans : Answer X} :
    Decidable (Accept xs key k ban ans) := by
  cases ans <;> unfold Accept <;> infer_instance

def Covered (xs : List X) (key : X → K) (as : List A) (decode : RichDecoder K X A) : Prop :=
  ∀ (y : X), y ∈ xs → ∀ ban : Option X, some y ≠ ban →
    ∃ a ∈ as, decode (key y) ban a = some (.inl y) ∨
      ∃ uv, decode (key y) ban a = some (.inr uv) ∧ VerifiedPair xs key uv

def firstAnswer (xs : List X) (key : X → K) (as : List A) (decode : RichDecoder K X A)
    (k : K) (ban : Option X) : Option (Answer X) :=
  (as.filterMap (decode k ban)).find? (fun ans => decide (Accept xs key k ban ans))

omit [DecidableEq K] [DecidableEq X] in
private theorem accepts_answer {xs : List X} {key : X → K} {as : List A}
    {decode : RichDecoder K X A} (hc : Covered xs key as decode) {k : K} {ban : Option X}
    {y : X} (hy : y ∈ xs) (hk : key y = k) (hb : some y ≠ ban) :
    ∃ a ∈ as, ∃ ans, decode k ban a = some ans ∧ Accept xs key k ban ans := by
  obtain ⟨a,ha,h⟩ := hc y hy ban hb
  rw [hk] at h
  rcases h with hw | ⟨uv,hp,hpair⟩
  · exact ⟨a,ha,.inl y,hw,hy,hk,hb⟩
  · exact ⟨a,ha,.inr uv,hp,hpair⟩

private theorem firstAnswer_good {xs : List X} {key : X → K} {as : List A}
    {decode : RichDecoder K X A} (hc : Covered xs key as decode) {k : K} {ban : Option X}
    {y : X} (hy : y ∈ xs) (hk : key y = k) (hb : some y ≠ ban) :
    ∃ ans, firstAnswer xs key as decode k ban = some ans ∧ Accept xs key k ban ans := by
  obtain ⟨a,ha,ans,hw,hv⟩ := accepts_answer hc hy hk hb
  have existsGood : (firstAnswer xs key as decode k ban).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨ans,List.mem_filterMap.mpr ⟨a,ha,hw⟩,by simpa using hv⟩
  cases he : firstAnswer xs key as decode k ban with
  | none => simp [he] at existsGood
  | some out =>
    have ok := List.find?_some (p := fun ans => decide (Accept xs key k ban ans)) he
    exact ⟨out,rfl,of_decide_eq_true ok⟩

/-- First and second search may independently terminate with a global collision. -/
def recoverWithEarly (xs : List X) (key : X → K) (as : List A) (decode : RichDecoder K X A)
    (k : K) : Option (X × X) := do
  match ← firstAnswer xs key as decode k none with
  | .inr uv => pure uv
  | .inl u =>
    match ← firstAnswer xs key as decode k (some u) with
    | .inr uv => pure uv
    | .inl v => pure (u,v)

private theorem fiber_has_pair {xs : List X} {key : X → K} (hn : xs.Nodup)
    {k : K} (h : 2 ≤ size xs key k) :
    ∃ u ∈ xs, ∃ v ∈ xs, key u = k ∧ key v = k ∧ u ≠ v := by
  cases he : fiber xs key k with
  | nil => simp [size,he] at h
  | cons u rest =>
    have hu : u ∈ fiber xs key k := by simp [he]
    have hk : u ∈ xs ∧ key u = k := by simpa [fiber] using hu
    obtain ⟨v,hv,heq,hne⟩ := partner (key := key) hn u (by simpa [hk.2] using h)
    exact ⟨u,hk.1,v,hv,hk.2,heq.trans hk.2,Ne.symm hne⟩

/-- More distinct inputs than available keys force two distinct equal-key inputs. -/
theorem pigeonhole_pair (xs : List X) (key : X → K) (ks : List K) (hn : xs.Nodup)
    (hd : ks.Nodup) (covers : ∀ x ∈ xs, key x ∈ ks) (hp : ks.length < xs.length) :
    ∃ u ∈ xs, ∃ v ∈ xs, key u = key v ∧ u ≠ v := by
  have pop := population xs key ks hd covers
  have hk : ∃ k ∈ ks, 2 ≤ size xs key k := by
    have anyLarge : (ks.find? (fun k => decide (2 ≤ size xs key k))).isSome := by
      cases he : ks.find? (fun k => decide (2 ≤ size xs key k)) with
      | some k => rfl
      | none =>
        have small := List.find?_eq_none.mp he
        have upper := total_mono ks (size xs key) (fun _ => 1) (fun k hk => by
          have h := small k hk
          simp only [decide_eq_true_eq] at h; omega)
        rw [total_one, pop] at upper
        omega
    simpa using List.find?_isSome.mp anyLarge
  obtain ⟨k,_,hh⟩ := hk
  obtain ⟨u,hu,v,hv,hu',hv',hne⟩ := fiber_has_pair hn hh
  exact ⟨u,hu,v,hv,hu'.trans hv'.symm,hne⟩

theorem recoverWithEarly_of_nonsingleton {xs : List X} {key : X → K} {as : List A}
    {decode : RichDecoder K X A} (hc : Covered xs key as decode) (hn : xs.Nodup)
    {k : K} (hf : 2 ≤ size xs key k) :
    ∃ uv, recoverWithEarly xs key as decode k = some uv ∧ VerifiedPair xs key uv := by
  obtain ⟨y,hy,z,hz,hky,hkz,hne⟩ := fiber_has_pair hn hf
  obtain ⟨ans,hans,hacc⟩ := firstAnswer_good hc hy hky (by simp : some y ≠ none)
  cases ans with
  | inr uv => exact ⟨uv,by simp [recoverWithEarly,hans],hacc⟩
  | inl u =>
    obtain ⟨hu,hku,_⟩ := hacc
    have second : ∃ ans, firstAnswer xs key as decode k (some u) = some ans ∧
        Accept xs key k (some u) ans := by
      by_cases heq : u = y
      · subst u; exact firstAnswer_good hc hz hkz (by simpa using Ne.symm hne)
      · exact firstAnswer_good hc hy hky (by simpa using Ne.symm heq)
    obtain ⟨ans2,ha2,hc2⟩ := second
    cases ans2 with
    | inr uv => exact ⟨uv,by simp [recoverWithEarly,hans,ha2],hc2⟩
    | inl v =>
      obtain ⟨hv,hkv,hne2⟩ := hc2
      exact ⟨(u,v),by simp [recoverWithEarly,hans,ha2], hu,hv,hku.trans hkv.symm,
        fun heq => hne2 (congrArg some heq.symm)⟩

def richMark (xs : List X) (key : X → K) (decode : RichDecoder K X A) (x : X) (a : A) : Nat :=
  match decode (key x) (some x) a with
  | none => 0
  | some ans => if Accept xs key (key x) (some x) ans then 1 else 0

/-- The flat address count also covers paths returning an unconditional pair. -/
theorem deficit_le_markedPairsWithEarly (xs : List X) (key : X → K) (ks : List K) (as : List A)
    (decode : RichDecoder K X A) (hn : xs.Nodup) (hd : ks.Nodup)
    (covers : ∀ x ∈ xs, key x ∈ ks) (hc : Covered xs key as decode) :
    deficit xs key ks ≤ total xs (fun x => total as (richMark xs key decode x)) := by
  apply Nat.le_trans (deficit_le_nonsingleton xs key ks hd covers)
  apply total_mono
  intro x _
  by_cases h : 2 ≤ size xs key (key x)
  · obtain ⟨y,hy,hk,hnx⟩ := partner hn x h
    obtain ⟨a,ha,ans,hw,hacc⟩ := accepts_answer hc hy hk (by simpa using hnx : some y ≠ some x)
    have hone : richMark xs key decode x a = 1 := by simp [richMark,hw,hacc]
    simpa [h,hone] using total_mem_le ha (richMark xs key decode x)
  · simp [h]

end WitnessSearch

/-- Excess on a colliding key and total mass including the unit mass of each hole. -/
def goodWeight (m : Nat) := (m-1)*(m-1)
def fullWeight (m : Nat) := if m = 0 then 1 else goodWeight m

/-- In the ideal squared-excess law, at least half the (nonzero) mass is
    on colliding keys. Both sides count integer weights exactly. -/
theorem sampler_mass (xs : List X) (key : X → K) (ks : List K)
    (hd : ks.Nodup) (covers : ∀ x ∈ xs, key x ∈ ks) (hp : ks.length < xs.length) :
    let f := size xs key
    let good := total ks (fun k => goodWeight (f k))
    let full := total ks (fun k => fullWeight (f k))
    0 < full ∧ deficit xs key ks ≤ good ∧ full ≤ 2*good := by
  dsimp only
  let f := size xs key
  let exc := total ks (fun k => f k - 1)
  let good := total ks (fun k => goodWeight (f k))
  let holes := total ks (fun k => if f k = 0 then 1 else 0)
  have pop : total ks f = xs.length := population xs key ks hd covers
  have eq1 : total ks f = occupied ks f + exc := by
    rw [occupied, ← total_add]
    apply total_congr
    intro k _; split <;> omega
  have eq2 : ks.length = occupied ks f + holes := by
    rw [← total_one, occupied, ← total_add]
    apply total_congr
    intro k _; split <;> simp_all
  have le : exc ≤ good := total_mono _ _ _ fun k _ => Nat.le_mul_self (f k-1)
  have sum : total ks (fun k => fullWeight (f k)) = holes + good := by
    rw [← total_add]
    apply total_congr
    intro k _
    by_cases h : f k = 0 <;> simp [fullWeight,goodWeight,h]
  change 0 < total ks (fun k => fullWeight (f k)) ∧
    xs.length - occupied ks f ≤ good ∧ total ks (fun k => fullWeight (f k)) ≤ 2*good
  omega

end PESSProof.Fibers
