import PESSProof.Integer

/-!
# Short signed relations and Hamming dictionaries

This module checks a deterministic exhaustive test for a nonzero signed
relation, the resulting uniqueness of a lookup in one Hamming ball, and
exact counts of successful uniformly chosen centers. It also implements a
deterministic balanced-split meet-in-the-middle test with exact half-list
volumes. The prime-label dictionary and complete quantum resource estimates
are outside the scope of this module.
-/
namespace PESSProof.Dictionary

open PESSProof.Integer

inductive Sign | minus | zero | plus deriving DecidableEq, Repr

def signs : Nat → List (List Sign)
  | 0 => [[]]
  | n+1 =>
    let sub := signs n
    sub.map (.minus :: ·) ++ sub.map (.zero :: ·) ++ sub.map (.plus :: ·)

theorem mem_signs_iff (n : Nat) (z : List Sign) : z ∈ signs n ↔ z.length = n := by
  induction n generalizing z with
  | zero => cases z <;> simp [signs]
  | succ n ih =>
    cases z with
    | nil => simp [signs]
    | cons s z => cases s <;> simp [signs, ih]

def pos : List Sign → List Bool := List.map (· == Sign.plus)
def neg : List Sign → List Bool := List.map (· == Sign.minus)
def support : List Sign → Nat
  | [] => 0
  | a :: z => (if a = .zero then 0 else 1) + support z

/-- The exhaustive test checks equality of its positive- and negative-part sums. -/
def relation (ws : List Nat) (bound : Nat) (z : List Sign) : Prop :=
  0 < support z ∧ support z ≤ bound ∧ selectedSum ws (pos z) = selectedSum ws (neg z)

instance {ws : List Nat} {bound} {z} : Decidable (relation ws bound z) := by
  unfold relation; infer_instance

def shortTest (ws : List Nat) (bound : Nat) : Option (List Sign) :=
  (signs ws.length).find? (fun z => decide (relation ws bound z))

theorem shortTest_none_iff (ws : List Nat) (bound : Nat) :
    shortTest ws bound = none ↔ ∀ z, z.length = ws.length → ¬ relation ws bound z := by
  simp [shortTest, List.find?_eq_none,mem_signs_iff]

private theorem pos_ne_neg {z : List Sign} (h : 0 < support z) : pos z ≠ neg z := by
  induction z with
  | nil => simp [support] at h
  | cons a z ih =>
    cases a with
    | zero =>
      have sub : 0 < support z := by simpa [support] using h
      intro eq; exact ih sub (List.cons.inj eq).2
    | plus => simp [pos,neg]
    | minus => simp [pos,neg]

theorem shortTest_sound {ws : List Nat} {bound : Nat} {z : List Sign}
    (h : shortTest ws bound = some z) :
    support z ≤ bound ∧ Integer.Solution ws (pos z,neg z) := by
  have hz := (mem_signs_iff ws.length z).mp (List.mem_of_find?_eq_some h)
  have hr : relation ws bound z :=
    of_decide_eq_true (List.find?_some (p := fun q => decide (relation ws bound q)) h)
  exact ⟨hr.2.1, by simpa [pos] using hz, by simpa [neg] using hz, pos_ne_neg hr.1, hr.2.2⟩

def xorWord : List Bool → List Bool → List Bool
  | x::xs, y::ys => (x ^^ y) :: xorWord xs ys
  | _, _ => []

def ones : List Bool → Nat
  | [] => 0
  | b::xs => (if b then 1 else 0) + ones xs

def dist (x y : List Bool) := ones (xorWord x y)

theorem xor_involution (x y : List Bool) (h : x.length = y.length) :
    xorWord (xorWord x y) y = x := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [xorWord]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => cases a <;> cases b <;> simp_all [xorWord]

private theorem triangle (x c y : List Bool) (hx : x.length = c.length)
    (hy : c.length = y.length) : dist x y ≤ dist x c + dist y c := by
  induction x generalizing c y with
  | nil => simp [dist,xorWord,ones]
  | cons a x ih =>
    cases c with
    | nil => simp at hx
    | cons b c =>
      cases y with
      | nil => simp at hy
      | cons e y =>
        have h := ih c y (by simpa using hx) (by simpa using hy)
        cases a <;> cases b <;> cases e <;> simp [dist,xorWord,ones] at * <;> omega

def difference : List Bool → List Bool → List Sign
  | x::xs, y::ys =>
    (if x = y then .zero else if x then .plus else .minus) :: difference xs ys
  | _, _ => []

private theorem diff_length (x y : List Bool) (h : x.length = y.length) :
    (difference x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => simp [difference,ih _ (by simpa using h)]

private theorem diff_support (x y : List Bool) : support (difference x y) = dist x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => cases a <;> cases b <;> simp [difference,support,dist,xorWord,ones,ih]

private theorem dist_zero (x y : List Bool) (h : x.length = y.length) (h0 : dist x y = 0) :
    x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      cases a <;> cases b <;> simp_all [dist,xorWord,ones] <;> exact ih y rfl h0

private theorem diff_sums (ws : List Nat) (x y : List Bool) (h : x.length = y.length) :
    selectedSum ws x + selectedSum ws (neg (difference x y)) =
    selectedSum ws y + selectedSum ws (pos (difference x y)) := by
  induction ws generalizing x y with
  | nil => simp [selectedSum]
  | cons w ws ih =>
    cases x with
    | nil => cases y <;> simp_all [selectedSum,difference,neg,pos]
    | cons a x =>
      cases y with
      | nil => simp at h
      | cons b y =>
        have prev := ih x y (by simpa using h)
        cases a <;> cases b <;> simp [difference,neg,pos,selectedSum] at * <;> omega

def ball (c : List Bool) (d : Nat) : List (List Bool) :=
  (masks c.length).filter (fun x => decide (dist x c ≤ d))

theorem mem_ball (c x : List Bool) (d : Nat) :
    x ∈ ball c d ↔ x.length = c.length ∧ dist x c ≤ d := by
  simp [ball,mem_masks_iff]

theorem ball_injective {ws : List Nat} {d : Nat} {c x y : List Bool}
    (hlen : c.length = ws.length) (ht : shortTest ws (2*d) = none)
    (hx : x ∈ ball c d) (hy : y ∈ ball c d) (hs : selectedSum ws x = selectedSum ws y) :
    x = y := by
  obtain ⟨hx',hdx⟩ := (mem_ball _ _ _).mp hx
  obtain ⟨hy',hdy⟩ := (mem_ball _ _ _).mp hy
  have same := hx'.trans hy'.symm
  by_cases zero : dist x y = 0
  · exact dist_zero x y same zero
  · have bound := triangle x c y hx' hy'.symm
    have iden := diff_sums ws x y same
    have bad : relation ws (2*d) (difference x y) := by
      unfold relation; rw [diff_support]; constructor
      · omega
      · constructor <;> omega
    exact False.elim ((shortTest_none_iff _ _).mp ht _ ((diff_length x y same).trans (hx'.trans hlen)) bad)

def lookup (ws : List Nat) (c : List Bool) (d target : Nat) :=
  (ball c d).find? (fun x => decide (selectedSum ws x = target))

theorem lookup_sound {ws : List Nat} {c x : List Bool} {d target : Nat}
    (h : lookup ws c d target = some x) :
    x ∈ ball c d ∧ selectedSum ws x = target := by
  exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true
    (List.find?_some (p := fun z => decide (selectedSum ws z = target)) h)⟩

theorem lookup_at_own_target {ws : List Nat} {c x : List Bool} {d : Nat}
    (hlen : c.length = ws.length) (ht : shortTest ws (2*d) = none) (hx : x ∈ ball c d) :
    lookup ws c d (selectedSum ws x) = some x := by
  cases he : lookup ws c d (selectedSum ws x) with
  | none => exact False.elim ((List.find?_eq_none.mp he) x hx (by simp))
  | some y =>
    have h := lookup_sound he
    rw [ball_injective hlen ht h.1 hx h.2]

/-- Pascal recurrence on natural numbers, including the out-of-range zeros. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, r+1 => binom n r + binom n (r+1)

/-- The number of centers at exactly radius r from the fixed target word. -/
theorem sphere_count (x : List Bool) (r : Nat) :
    (masks x.length).countP (fun c => decide (dist x c = r)) = binom x.length r := by
  induction x generalizing r with
  | nil => cases r <;> simp [masks,dist,xorWord,ones,binom]
  | cons b x ih =>
    have z : (masks x.length).countP (fun c => decide (dist x c = 0)) = 1 :=
      (ih 0).trans (by cases x.length <;> rfl)
    cases b <;> cases r with
    | zero =>
      simp [masks, List.countP_append, List.countP_map, Function.comp_def, dist, xorWord, ones,
        binom, List.countP_false, Function.const, Nat.add_comm] at z ⊢
      exact z
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      have off (v : Nat) : (1 + v = r+1) ↔ v=r := by omega
      simp [masks,List.countP_append, List.countP_map,Function.comp_def, dist, xorWord, ones,
        binom,off] at h h' ⊢
      rw [← h,← h']
      first
      | solve | congr 1 <;> apply List.countP_congr <;> intro c hc <;> simp
      | conv => lhs; rw [Nat.add_comm]
        congr 1 <;> apply List.countP_congr <;> intro c hc <;> simp

def ballSize (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | r+1 => ballSize n r + binom n (r+1)

private theorem count_le_step (cs : List (List Bool)) (x : List Bool) (r : Nat) :
    cs.countP (fun c => decide (dist x c ≤ r+1)) =
    cs.countP (fun c => decide (dist x c ≤ r)) + cs.countP (fun c => decide (dist x c = r+1)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.countP_cons, decide_eq_true_eq, ih]
    split <;> split <;> split <;> omega

/-- Summing Pascal's counts gives the exact numerator for a uniform center. -/
theorem covered_centers (x : List Bool) (r : Nat) :
    (masks x.length).countP (fun c => decide (dist x c ≤ r)) = ballSize x.length r := by
  induction r with
  | zero => simpa [ballSize] using sphere_count x 0
  | succ r ih => rw [count_le_step, ih, sphere_count]; rfl

/-- Under uniform centers the exact success fraction is ballSize(n,d)/2^n. -/
theorem successful_lookup_centers {ws : List Nat} (x : List Bool) (d : Nat)
    (hlen : x.length = ws.length) (ht : shortTest ws (2*d) = none) :
    (masks x.length).countP (fun c => decide (lookup ws c d (selectedSum ws x) = some x)) =
      ballSize x.length d := by
  rw [← covered_centers x d]
  apply List.countP_congr
  intro c hc
  have hc' := (mem_masks_iff _ _).mp hc
  simp only [decide_eq_true_eq]
  constructor
  · intro h; exact ((mem_ball _ _ _).mp (lookup_sound h).1).2
  · intro h
    exact lookup_at_own_target (hc'.trans hlen) ht ((mem_ball _ _ _).mpr ⟨hc'.symm,h⟩)

end PESSProof.Dictionary

namespace PESSProof.Dictionary

/-- Swap the first t adjacent coordinate pairs of the initial odd/even
    cut. An unpaired last coordinate stays on the right. -/
def cut {α : Type} (t : Nat) : List α → List α × List α
  | [] => ([],[])
  | [a] => ([],[a])
  | a :: b :: xs =>
    let rest := cut (t-1) xs
    if t = 0 then (a :: rest.1,b :: rest.2) else (b :: rest.1,a :: rest.2)

theorem cut_widths {α : Type} : ∀ (xs : List α) (t : Nat),
    (cut t xs).1.length = xs.length / 2 ∧ (cut t xs).2.length = (xs.length+1)/2
  | [], _ => by simp [cut]
  | [_], _ => by simp [cut]
  | a::b::xs, t => by
    have h := cut_widths xs (t-1)
    by_cases ht : t=0 <;> simp only [cut,ht,ite_true,ite_false,List.length_cons] at * <;> omega

private theorem cut_total : ∀ (z : List Sign) (t : Nat),
    support (cut t z).1 + support (cut t z).2 = support z
  | [], _ => rfl
  | [_], _ => by simp [cut,support]
  | a::b::xs, t => by
    have h := cut_total xs (t-1)
    by_cases ht : t=0 <;> simp only [cut,ht,ite_true,ite_false,support] at * <;> omega

private theorem cut_adjacent : ∀ (z : List Sign) (t : Nat),
    support (cut t z).1 ≤ support (cut (t+1) z).1 + 1 ∧
    support (cut (t+1) z).1 ≤ support (cut t z).1 + 1
  | [], _ => by simp [cut,support]
  | [_], _ => by simp [cut,support]
  | a::b::xs, 0 => by simp [cut,support]; split <;> split <;> omega
  | a::b::xs, t+1 => by
    have h := cut_adjacent xs t
    simp [cut,support]
    omega

private theorem cut_ends : ∀ (z : List Sign) (t : Nat), z.length ≤ t →
    support (cut 0 z).1 + support (cut t z).1 ≤ support z ∧
    support z ≤ support (cut 0 z).1 + support (cut t z).1 + 1
  | [], _, _ => by simp [cut,support]
  | [a], _, _ => by simp [cut,support]; split <;> omega
  | a::b::xs, t, ht => by
    have hlen : xs.length ≤ t-1 := by simp at ht; omega
    have hn : t ≠ 0 := by simp at ht; omega
    have h := cut_ends xs (t-1) hlen
    simp only [cut,ite_true,hn,ite_false,support,Nat.zero_sub] at *
    omega

private theorem discrete_mid (f : Nat → Nat) (k : Nat)
    (step : ∀ t, f t ≤ f (t+1) + 1 ∧ f (t+1) ≤ f t + 1) :
    ∀ n, (f 0 ≤ k ∧ k ≤ f n ∨ f n ≤ k ∧ k ≤ f 0) → ∃ t ≤ n, f t = k
  | 0, h => ⟨0,Nat.le_refl _,by omega⟩
  | n+1, h => by
    by_cases he : f (n+1) = k
    · exact ⟨n+1,Nat.le_refl _,he⟩
    · have hstep := step n
      obtain ⟨t,ht,hk⟩ := discrete_mid f k step n (by omega)
      exact ⟨t,by omega,hk⟩

/-- A fixed deterministic family of at most h+1 balanced-width cuts catches
every support in a central split. No random partition is required. -/
theorem central_cut (z : List Sign) :
    ∃ t ≤ z.length, support (cut t z).1 = support z / 2 ∧
      support (cut t z).2 = (support z + 1)/2 := by
  let f := fun t => support (cut t z).1
  have ends := cut_ends z z.length (Nat.le_refl _)
  have between : f 0 ≤ support z / 2 ∧ support z / 2 ≤ f z.length ∨
      f z.length ≤ support z / 2 ∧ support z / 2 ≤ f 0 := by dsimp [f]; omega
  obtain ⟨t,ht,hy⟩ := discrete_mid f (support z/2) (cut_adjacent z) z.length between
  have hh := cut_total z t
  change support (cut t z).1 = support z/2 at hy
  exact ⟨t,ht,hy,by omega⟩

/-- Enumerate bounded-support signs directly, pruning a nonzero branch
    when it would exceed the support budget. -/
def boundedSigns : Nat → Nat → List (List Sign)
  | 0, _ => [[]]
  | n+1, 0 => (boundedSigns n 0).map (.zero :: ·)
  | n+1, d+1 =>
    (boundedSigns n (d+1)).map (.zero :: ·) ++
      (boundedSigns n d).map (.minus :: ·) ++ (boundedSigns n d).map (.plus :: ·)

theorem mem_boundedSigns (n d : Nat) (z : List Sign) :
    z ∈ boundedSigns n d ↔ z.length = n ∧ support z ≤ d := by
  induction n generalizing d z with
  | zero =>
    cases z with
    | nil => simp [boundedSigns,support]
    | cons a z => simp [boundedSigns]
  | succ n ih =>
    cases z with
    | nil => cases d <;> simp [boundedSigns]
    | cons a z =>
      cases a <;> cases d <;> simp [boundedSigns,ih,support] <;> omega

/-- The half-list lengths obey the truncated signed-binomial recurrence. -/
def signedCount : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => signedCount n 0
  | n+1, d+1 => signedCount n (d+1) + 2*signedCount n d

theorem boundedSigns_length (n d : Nat) : (boundedSigns n d).length = signedCount n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => cases d <;> simp [boundedSigns,signedCount,ih] <;> omega

end PESSProof.Dictionary

namespace PESSProof.Dictionary

def term (w : Nat) : Sign → Int
  | .zero => 0
  | .plus => w
  | .minus => -(w : Int)

def value : List Nat → List Sign → Int
  | w::ws, s::ss => term w s + value ws ss
  | _, _ => 0

theorem value_as_difference (ws : List Nat) (z : List Sign) :
    value ws z = (Integer.selectedSum ws (pos z) : Int) - Integer.selectedSum ws (neg z) := by
  induction ws generalizing z with
  | nil => simp [value,Integer.selectedSum]
  | cons w ws ih =>
    cases z with
    | nil => rfl
    | cons s z =>
      have h := ih z
      cases s <;> simp [value,term,pos,neg,Integer.selectedSum] at * <;> omega

theorem cut_value : ∀ (ws : List Nat) (z : List Sign) (t : Nat), ws.length = z.length →
    value ws z = value (cut t ws).1 (cut t z).1 + value (cut t ws).2 (cut t z).2
  | [], z, _, _ => by cases z <;> rfl
  | [w], [], _, h => by simp at h
  | [w], [s], _, _ => by simp [value,cut]
  | [w], a::b::xs, _, h => by simp at h
  | w::v::ws, [], _, h => by simp at h
  | w::v::ws, [s], _, h => by simp at h
  | w::v::ws, a::b::z, t, h => by
    have same : ws.length = z.length := by simpa using h
    have hh := cut_value ws z (t-1) same
    by_cases zero : t=0 <;> simp only [cut,zero,ite_true,ite_false,value] at * <;> omega

/-- Restore coordinate order after the fixed balanced cut. -/
def uncut {α : Type} (t : Nat) : List α → List α → List α
  | [], rs => rs
  | ls, [] => ls
  | l::ls, r::rs =>
    let rest := uncut (t-1) ls rs
    if t = 0 then l::r::rest else r::l::rest

theorem uncut_length {α : Type} : ∀ (ls rs : List α) t,
    (uncut t ls rs).length = ls.length + rs.length
  | [], rs, _ => by simp [uncut]
  | _ :: ls, [], _ => by simp [uncut]
  | l::ls, r::rs, t => by
    have hh := uncut_length ls rs (t-1)
    by_cases h : t=0 <;> simp [uncut,h] at * <;> omega

theorem cut_uncut {α : Type} : ∀ (ls rs : List α) t,
    ls.length ≤ rs.length → rs.length ≤ ls.length+1 → cut t (uncut t ls rs) = (ls,rs)
  | [], [], _, _, _ => rfl
  | [], [r], _, _, _ => rfl
  | [], r::q::xs, _, _, h => by simp at h
  | l::ls, [], _, h, _ => by simp at h
  | l::ls, r::rs, t, lo, hi => by
    have hlo : ls.length ≤ rs.length := by simpa using lo
    have hhi : rs.length ≤ ls.length+1 := by simpa using hi
    have hh := cut_uncut ls rs (t-1) hlo hhi
    by_cases h : t=0 <;> simp [cut,uncut,h] at * <;> simp [hh]

/-- Store one representative for every integer signed key. -/
def sumIndex (f : List Sign → Int) : List (List Sign) → Std.TreeMap Int (List Sign)
  | [] => ∅
  | a::xs => (sumIndex f xs).insert (f a) a

private theorem index_sound (f : List Sign → Int) (xs : List (List Sign)) (k : Int) (z : List Sign)
    (h : (sumIndex f xs)[k]? = some z) : z ∈ xs ∧ f z = k := by
  induction xs with
  | nil => simp [sumIndex] at h
  | cons a xs ih =>
    rw [sumIndex, Std.TreeMap.getElem?_insert] at h
    by_cases he : f a = k
    · simp [he] at h
      subst z; exact ⟨by simp,he⟩
    · have neq : compare (f a) k ≠ .eq := by simpa using he
      simp [neq] at h
      have hh := ih h
      exact ⟨by simp [hh.1],hh.2⟩

private theorem index_hit (f : List Sign → Int) (xs : List (List Sign)) (z : List Sign)
    (h : z ∈ xs) : ((sumIndex f xs)[f z]?).isSome := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [sumIndex, Std.TreeMap.getElem?_insert]
    by_cases he : f a = f z
    · simp [he]
    · have neq : compare (f a) (f z) ≠ .eq := by simpa using he
      have hx : z ∈ xs := (List.mem_cons.mp h).resolve_left (by intro e; subst z; exact he rfl)
      simpa [neq] using ih hx

/-- One tree insertion per left word and one lookup per visited right word. -/
def join (lw rw : List Nat) (ls rs : List (List Sign)) : Option (List Sign × List Sign) :=
  let table := sumIndex (value lw) ls
  rs.findSome? (fun r => (table[-value rw r]?).map (fun l => (l,r)))

private theorem join_sound {lw rw : List Nat} {ls rs : List (List Sign)} {lr}
    (h : join lw rw ls rs = some lr) :
    lr.1 ∈ ls ∧ lr.2 ∈ rs ∧ value lw lr.1 + value rw lr.2 = 0 := by
  obtain ⟨r,hr,hi⟩ := List.exists_of_findSome?_eq_some h
  cases he : (sumIndex (value lw) ls)[-value rw r]? with
  | none => simp [he] at hi
  | some l =>
    simp [he] at hi; subst lr
    obtain ⟨hl,hv⟩ := index_sound _ _ _ _ he
    exact ⟨hl,hr,by dsimp; omega⟩

private theorem join_hit {lw rw : List Nat} {ls rs : List (List Sign)} {l r}
    (hl : l ∈ ls) (hr : r ∈ rs) (heq : value lw l + value rw r = 0) :
    (join lw rw ls rs).isSome := by
  have hh := index_hit (value lw) ls l hl
  have hi : value lw l = -value rw r := by omega
  rw [hi] at hh
  apply List.findSome?_isSome_iff.mpr
  exact ⟨r,hr,by simpa using hh⟩

/-- The two passes exclude the all-zero pair without losing a nonzero
    representative when several words have the same key. -/
def nz (xs : List (List Sign)) := xs.filter (fun z => decide (0 < support z))

def matchCut (ws : List Nat) (d t : Nat) : Option (List Sign × List Sign) :=
  let sides := cut t ws
  let ls := boundedSigns sides.1.length d
  let rs := boundedSigns sides.2.length d
  (join sides.1 sides.2 (nz ls) rs).orElse (fun _ => join sides.1 sides.2 ls (nz rs))

private theorem matchCut_sound {ws : List Nat} {d t : Nat} {lr}
    (h : matchCut ws d t = some lr) :
    lr.1 ∈ boundedSigns (cut t ws).1.length d ∧ lr.2 ∈ boundedSigns (cut t ws).2.length d ∧
    0 < support lr.1 + support lr.2 ∧
    value (cut t ws).1 lr.1 + value (cut t ws).2 lr.2 = 0 := by
  simp only [matchCut,Option.orElse] at h
  split at h
  next l he =>
    simp at h; subst lr
    obtain ⟨hl,hr,hv⟩ := join_sound he
    have hx := List.mem_filter.mp hl
    have hn : 0 < support l.1 := of_decide_eq_true hx.2
    exact ⟨hx.1,hr,by omega,hv⟩
  next he =>
    obtain ⟨hl,hr,hv⟩ := join_sound h
    have hx := List.mem_filter.mp hr
    have hn : 0 < support lr.2 := of_decide_eq_true hx.2
    exact ⟨hl,hx.1,by omega,hv⟩

private theorem matchCut_hit {ws : List Nat} {d t : Nat} {l r}
    (hl : l ∈ boundedSigns (cut t ws).1.length d) (hr : r ∈ boundedSigns (cut t ws).2.length d)
    (hn : 0 < support l + support r)
    (hv : value (cut t ws).1 l + value (cut t ws).2 r = 0) : (matchCut ws d t).isSome := by
  unfold matchCut
  by_cases h : 0 < support l
  · have hx := join_hit (List.mem_filter.mpr ⟨hl, by simpa using h⟩ : l ∈ nz _) hr hv
    simpa [nz] using Or.inl hx
  · have hh : 0 < support r := by omega
    have hx := join_hit hl (List.mem_filter.mpr ⟨hr, by simpa using hh⟩ : r ∈ nz _) hv
    simpa [nz] using Or.inr hx

def balancedTest (ws : List Nat) (d : Nat) : Option (List Sign) :=
  (List.range (ws.length+1)).findSome? (fun t =>
    (matchCut ws d t).map (fun lr => uncut t lr.1 lr.2))

end PESSProof.Dictionary

namespace PESSProof.Dictionary

theorem balancedTest_correct_output {ws : List Nat} {d : Nat} {z : List Sign}
    (h : balancedTest ws d = some z) : z.length = ws.length ∧ relation ws (2*d) z := by
  obtain ⟨t,_,hout⟩ := List.exists_of_findSome?_eq_some h
  cases he : matchCut ws d t with
  | none => simp [he] at hout
  | some lr =>
    simp [he] at hout; subst z
    obtain ⟨hl,hr,hn,hv⟩ := matchCut_sound he
    obtain ⟨hll,hsl⟩ := (mem_boundedSigns _ _ _).mp hl
    obtain ⟨hrr,hsr⟩ := (mem_boundedSigns _ _ _).mp hr
    obtain ⟨wl,wr⟩ := cut_widths ws t
    have hshape : (uncut t lr.1 lr.2).length = ws.length := by rw [uncut_length, hll,hrr,wl,wr]; omega
    have hu := cut_uncut lr.1 lr.2 t (by omega) (by omega)
    have ht := cut_total (uncut t lr.1 lr.2) t
    have hx := cut_value ws (uncut t lr.1 lr.2) t hshape.symm
    rw [hu] at hx ht
    dsimp only at hx ht
    have hdiff := value_as_difference ws (uncut t lr.1 lr.2)
    refine ⟨hshape,?_,?_,?_⟩ <;> omega

theorem balancedTest_detects {ws : List Nat} {d : Nat} {z : List Sign}
    (hz : z.length = ws.length) (hr : relation ws (2*d) z) : (balancedTest ws d).isSome := by
  obtain ⟨t,ht,l,r⟩ := central_cut z
  obtain ⟨lh,rh⟩ := cut_widths ws t
  obtain ⟨lz,rz⟩ := cut_widths z t
  obtain ⟨hn,hs,heq⟩ := hr
  have zs := cut_total z t
  have zv := cut_value ws z t hz.symm
  have vv := value_as_difference ws z
  have h := matchCut_hit (ws := ws) (d := d) (t := t)
    ((mem_boundedSigns _ _ _).mpr ⟨by omega, by omega⟩ : (cut t z).1 ∈ _)
    ((mem_boundedSigns _ _ _).mpr ⟨by omega, by omega⟩ : (cut t z).2 ∈ _)
    (by omega) (by omega)
  apply List.findSome?_isSome_iff.mpr
  exact ⟨t, List.mem_range.mpr (by omega),by simpa using h⟩

/-- The deterministic meet-in-the-middle implementation has exactly the
    same negative decisions as exhaustive ternary testing at cutoff 2d. -/
theorem balancedTest_none_iff (ws : List Nat) (d : Nat) :
    balancedTest ws d = none ↔ shortTest ws (2*d) = none := by
  rw [shortTest_none_iff]
  constructor
  · intro h z hz hr
    have hh := balancedTest_detects hz hr
    simp [h] at hh
  · intro h
    cases he : balancedTest ws d with
    | none => rfl
    | some z =>
      obtain ⟨hz,hr⟩ := balancedTest_correct_output he
      exact False.elim (h z hz hr)

theorem balancedTest_sound {ws : List Nat} {d : Nat} {z : List Sign}
    (h : balancedTest ws d = some z) : Integer.Solution ws (pos z,neg z) := by
  obtain ⟨hz,hr⟩ := balancedTest_correct_output h
  exact ⟨by simpa [pos] using hz,by simpa [neg] using hz,pos_ne_neg hr.1,hr.2.2⟩

theorem deterministic_dictionary_coverage {ws : List Nat} (x : List Bool) (d : Nat)
    (hlen : x.length = ws.length) (h : balancedTest ws d = none) :
    (Integer.masks x.length).countP (fun c => decide (lookup ws c d (Integer.selectedSum ws x) = some x))
      = ballSize x.length d :=
  successful_lookup_centers x d hlen ((balancedTest_none_iff ws d).mp h)

end PESSProof.Dictionary

namespace PESSProof.Dictionary

private theorem signed_zero (n : Nat) : signedCount n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

/-- The incremental size at exact support d is binomial(n,d) times 2^d. -/
theorem signed_layer (n d : Nat) :
    signedCount n (d+1) = signedCount n d + binom n (d+1) * 2^(d+1) := by
  induction n generalizing d with
  | zero => simp [signedCount,binom]
  | succ n ih =>
    cases d with
    | zero =>
      simp only [signedCount,binom,signed_zero,binom_zero]
      have hp := ih 0
      rw [signed_zero] at hp
      omega
    | succ d =>
      simp only [signedCount, binom, Nat.add_mul]
      have ht := ih (d+1)
      have hp := ih d
      have shift : binom n (d+1)*2^(d+1+1) = 2*(binom n (d+1)*2^(d+1)) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      omega

/-- Sum of the cardinalities of signed Hamming layers through d. -/
def signedVolume (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => signedVolume n d + binom n (d+1)*2^(d+1)

theorem boundedSigns_volume (n d : Nat) : (boundedSigns n d).length = signedVolume n d := by
  rw [boundedSigns_length]
  induction d with
  | zero => exact signed_zero _
  | succ d ih => rw [signed_layer, ih]; rfl

/-- Worst-case tree operation budget of the two joins for one fixed cut:
    insert all left candidates, and query at most once per right candidate. -/
def cutTreeBudget (ws : List Nat) (d t : Nat) :=
  let ls := boundedSigns (cut t ws).1.length d
  let rs := boundedSigns (cut t ws).2.length d
  (nz ls).length + rs.length + ls.length + (nz rs).length

theorem cutTreeBudget_le (ws : List Nat) (d t : Nat) :
    cutTreeBudget ws d t ≤
      2*(signedVolume (ws.length/2) d + signedVolume ((ws.length+1)/2) d) := by
  unfold cutTreeBudget
  have h₁ := List.length_filter_le (fun z => decide (0 < support z)) (boundedSigns (cut t ws).1.length d)
  have h₂ := List.length_filter_le (fun z => decide (0 < support z)) (boundedSigns (cut t ws).2.length d)
  dsimp only
  unfold nz
  rw [boundedSigns_volume, boundedSigns_volume]
  rw [boundedSigns_volume] at h₁ h₂
  obtain ⟨a,b⟩ := cut_widths ws t
  simp only [a,b] at h₁ h₂ ⊢
  omega

end PESSProof.Dictionary
