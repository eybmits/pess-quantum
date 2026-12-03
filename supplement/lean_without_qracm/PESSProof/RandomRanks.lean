import Std

/-! Random-input Appendix B: finite column patterns and counts. Pattern ranks
are expressed by nonzero integer minors of the four binary rows. -/
namespace PESSProof.RandomRanks

structure Column where
  x : Bool
  y : Bool
  x' : Bool
  y' : Bool
  deriving DecidableEq

def bit (b : Bool) : Int := if b then 1 else 0

def cube : List Column := [false,true].flatMap fun x => [false,true].flatMap fun y =>
  [false,true].flatMap fun u => [false,true].map fun v => ⟨x,y,u,v⟩

theorem mem_cube (c : Column) : c ∈ cube := by
  rcases c with ⟨x,y,u,v⟩; cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem cube_size : cube.length = 16 := by decide

def delta (c : Column) : Int := bit c.x - bit c.y

def delta' (c : Column) : Int := bit c.x' - bit c.y'

def signedPlane (neg : Bool) (c : Column) : Bool :=
  decide (delta' c = if neg then -delta c else delta c)

theorem six_patterns (neg : Bool) : (cube.filter (signedPlane neg)).length = 6 := by
  cases neg <;> decide

def fixedColumns (x u : Bool) (test : Column → Bool) : List Column :=
  cube.filter (fun c => (c.x == x && c.x' == u) && test c)

theorem at_most_two (x u neg : Bool) : (fixedColumns x u (signedPlane neg)).length ≤ 2 := by
  cases x <;> cases u <;> cases neg <;> decide

theorem four_choices (x u : Bool) : (fixedColumns x u (fun _ => true)).length = 4 := by
  cases x <;> cases u <;> decide

/-- Nonzero rational proportionality can be given by clearing denominators.
A single nonzero entry determines the same sign for all positions. -/
theorem proportional_sign (cs : List Column) {p q : Int} (hp : p ≠ 0) (hq : q ≠ 0)
    (nonzero : ∃ c ∈ cs, delta c ≠ 0)
    (dep : ∀ c ∈ cs, p * delta' c = q * delta c) :
    ∃ sign : Bool, ∀ c ∈ cs, signedPlane sign c = true := by
  obtain ⟨⟨x,y,u,v⟩, hx, hd⟩ := nonzero
  have h := dep _ hx
  have hsign : p=q ∨ p= -q := by
    cases x <;> cases y <;> cases u <;> cases v <;> simp_all [delta, delta', bit] <;> omega
  rcases hsign with he | he
  · refine ⟨false, ?_⟩; intro c hc
    apply decide_eq_true
    change delta' c = delta c
    exact Int.eq_of_mul_eq_mul_left hp (by simpa only [← he] using dep c hc)
  · refine ⟨true, ?_⟩; intro c hc
    apply decide_eq_true
    change delta' c = -delta c
    apply Int.eq_of_mul_eq_mul_left hp
    have hq' : q = -p := by omega
    simpa only [hq', Int.neg_mul, Int.mul_neg] using dep c hc

private theorem monotone_filter (xs : List Column) (p q : Column → Bool)
    (h : ∀ c ∈ xs, p c = true → q c = true) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have h0 := h c (by simp)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    cases hp : p c <;> cases hq : q c <;> simp_all <;> omega

/-- Each actual column alphabet lying in the signed plane has at most six letters. -/
theorem plane_alphabet_bound (accept : Column → Bool) (sign : Bool)
    (h : ∀ c ∈ cube.filter accept, signedPlane sign c = true) :
    (cube.filter accept).length ≤ 6 := by
  rw [← six_patterns sign]
  exact monotone_filter cube _ _ (fun c hc hp => h c (List.mem_filter.mpr ⟨hc,hp⟩))

structure Normal where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def zeroNormal : Normal := ⟨0,0,0,0⟩

def det3 (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- Signed order-three minors of the three given columns. -/
def cross (u v w : Column) : Normal :=
  let a := bit u.x; let b := bit v.x; let c := bit w.x
  let d := bit u.y; let e := bit v.y; let f := bit w.y
  let g := bit u.x'; let h := bit v.x'; let i := bit w.x'
  let j := bit u.y'; let k := bit v.y'; let l := bit w.y'
  ⟨det3 d e f g h i j k l, -det3 a b c g h i j k l,
   det3 a b c d e f j k l, -det3 a b c d e f g h i⟩

def eval (n : Normal) (p : Column) := n.a*bit p.x + n.b*bit p.y + n.c*bit p.x' + n.d*bit p.y'

def zeroCol : Column := ⟨false,false,false,false⟩

def pairIndependent (p q : Column) : Bool := decide (p ≠ zeroCol ∧ q ≠ zeroCol ∧ p ≠ q)

def pairAlphabet (p q : Column) := cube.filter fun w => decide (cross p q w = zeroNormal)

/-- Exhaustive 16 × 16 certificate for binary pairs. Each third column in
their rational span makes all four integer minors zero. -/
private theorem pair_certificate :
    (cube.all fun p => cube.all fun q => !(pairIndependent p q) || decide ((pairAlphabet p q).length ≤ 4)) = true := by
  decide

theorem pair_alphabet_bound (p q : Column) (hi : pairIndependent p q = true) :
    (pairAlphabet p q).length ≤ 4 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pair_certificate p (mem_cube p)) q (mem_cube q)
  simpa [hi] using h

inductive Axis | x | y | u | v
  deriving DecidableEq

def place (j : Axis) (a b c d : Bool) : Column :=
  match j with
  | .x => ⟨a,b,c,d⟩
  | .y => ⟨b,a,c,d⟩
  | .u => ⟨b,c,a,d⟩
  | .v => ⟨b,c,d,a⟩

def coeff (n : Normal) : Axis → Int
  | .x => n.a | .y => n.b | .u => n.c | .v => n.d

def triples : List (Bool × Bool × Bool) :=
  [false,true].flatMap (fun a => [false,true].flatMap (fun b => [false,true].map (fun c => (a,b,c))))

def axisPair (i : Axis) (p : Bool × Bool × Bool) : List Column :=
  [place i false p.1 p.2.1 p.2.2, place i true p.1 p.2.1 p.2.2]

private theorem axis_perm (i : Axis) : (triples.flatMap (axisPair i)).Perm cube := by
  cases i <;> decide

private theorem eval_flip (n : Normal) (i : Axis) (a b c : Bool) :
    eval n (place i true a b c) = eval n (place i false a b c) + coeff n i := by
  cases i <;> cases a <;> cases b <;> cases c <;> simp [place, eval, bit, coeff] <;> omega

private theorem axis_pair_bound (n : Normal) (i : Axis) (hn : coeff n i ≠ 0) (p : Bool×Bool×Bool) :
    ((axisPair i p).filter (fun z => decide (eval n z = 0))).length ≤ 1 := by
  have he := eval_flip n i p.1 p.2.1 p.2.2
  by_cases h : eval n (place i false p.1 p.2.1 p.2.2) = 0
  · have h' : eval n (place i true p.1 p.2.1 p.2.2) ≠ 0 := by omega
    simp [axisPair, h, h']
  · by_cases h' : eval n (place i true p.1 p.2.1 p.2.2) = 0 <;> simp [axisPair, h, h']

private theorem axis_all_bound (n : Normal) (i : Axis) (hn : coeff n i ≠ 0) (xs : List (Bool×Bool×Bool)) :
    ((xs.flatMap (axisPair i)).filter (fun z => decide (eval n z = 0))).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hh := axis_pair_bound n i hn p
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
    omega

/-- An arbitrary nonzero integer normal, including the normal of three
independent binary columns, cuts the 4-cube to at most eight vertices. -/
theorem plane8 (n : Normal) (hn : n ≠ zeroNormal) :
    (cube.filter (fun z => decide (eval n z = 0))).length ≤ 8 := by
  have h : ∃ i, coeff n i ≠ 0 := by
    by_cases ha : n.a = 0
    · by_cases hb : n.b = 0
      · by_cases hc : n.c = 0
        · refine ⟨.v, ?_⟩; intro hd; apply hn
          cases n; simp_all [zeroNormal, coeff]
        · exact ⟨.u, hc⟩
      · exact ⟨.y, hb⟩
    · exact ⟨.x, ha⟩
  obtain ⟨i, hi⟩ := h
  have he := ((axis_perm i).filter (fun z => decide (eval n z = 0))).length_eq
  rw [← he]; exact axis_all_bound n i hi triples

/-- A binary alphabet is a predicate on the actual sixteen distinct columns. -/
abbrev Alphabet := Column → Bool

def letters (A : Alphabet) := cube.filter A

def any2 (xs : List Column) (f : Column → Column → Bool) := xs.any (fun p => xs.any (f p))
def any3 (xs : List Column) (f : Column → Column → Column → Bool) := xs.any (fun p => any2 xs (f p))
def any4 (xs : List Column) (f : Column → Column → Column → Column → Bool) := xs.any (fun p => any3 xs (f p))

private theorem any2_iff (xs : List Column) (f : Column → Column → Bool) :
    any2 xs f = true ↔ ∃ p ∈ xs, ∃ q ∈ xs, f p q = true := by simp [any2, List.any_eq_true]
private theorem any3_iff (xs : List Column) (f : Column → Column → Column → Bool) :
    any3 xs f = true ↔ ∃ p ∈ xs, ∃ q ∈ xs, ∃ r ∈ xs, f p q r = true := by simp [any3, any2_iff, List.any_eq_true]
private theorem any4_iff (xs : List Column) (f : Column → Column → Column → Column → Bool) :
    any4 xs f = true ↔ ∃ p ∈ xs, ∃ q ∈ xs, ∃ r ∈ xs, ∃ s ∈ xs, f p q r s = true := by
  simp [any4, any3_iff, List.any_eq_true]

def minor3 (p q r : Column) := decide (cross p q r ≠ zeroNormal)
def minor4 (p q r s : Column) := decide (eval (cross p q r) s ≠ 0)

/-- Maximum order of a nonzero minor, floored at 2. The manuscript's
admissible halves have rank at least two, making this the usual minor rank. -/
def rank (A : Alphabet) : Nat :=
  if any4 (letters A) minor4 then 4 else if any3 (letters A) minor3 then 3 else 2

private theorem rank_range (A : Alphabet) : 2 ≤ rank A ∧ rank A ≤ 4 := by
  unfold rank; split <;> (try split) <;> decide

private theorem one_nonzero (u : Column) : (cube.filter (fun q => decide (q=zeroCol ∨ q=u))).length ≤ 2 := by
  rcases u with ⟨a,b,c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact cube alphabet bound proved from nonzero minors; no abstract
projection or dimension bound is assumed. -/
theorem rank_alphabet (A : Alphabet) : (letters A).length ≤ 2^(rank A) := by
  unfold rank
  by_cases h4 : any4 (letters A) minor4 = true
  · rw [if_pos h4]; exact List.length_filter_le _ _
  rw [if_neg h4]
  by_cases h3 : any3 (letters A) minor3 = true
  · rw [if_pos h3]
    obtain ⟨p,hp,q,hq,r,hr,hcross⟩ := (any3_iff _ _).mp h3
    have hs (x : Column) (hx : x ∈ letters A) : eval (cross p q r) x = 0 := by
      by_cases he : eval (cross p q r) x = 0
      · exact he
      · exact False.elim (h4 ((any4_iff _ _).mpr ⟨p,hp,q,hq,r,hr,x,hx,decide_eq_true he⟩))
    exact Nat.le_trans (monotone_filter cube A _ (fun x hx h => decide_eq_true (hs x (List.mem_filter.mpr ⟨hx,h⟩))))
      (plane8 _ (of_decide_eq_true hcross))
  rw [if_neg h3]
  by_cases h2 : any2 (letters A) pairIndependent = true
  · obtain ⟨p,hp,q,hq,hi⟩ := (any2_iff _ _).mp h2
    have hs (x : Column) (hx : x ∈ letters A) : cross p q x = zeroNormal := by
      by_cases he : cross p q x = zeroNormal
      · exact he
      · exact False.elim (h3 ((any3_iff _ _).mpr ⟨p,hp,q,hq,x,hx,decide_eq_true he⟩))
    exact Nat.le_trans (monotone_filter cube A _ (fun x hx h => decide_eq_true (hs x (List.mem_filter.mpr ⟨hx,h⟩))))
      (pair_alphabet_bound _ _ hi)
  by_cases h1 : (letters A).any (fun c => decide (c ≠ zeroCol)) = true
  · obtain ⟨p,hp,hp0⟩ := List.any_eq_true.mp h1
    have hsmall (x : Column) (hx : x ∈ letters A) : x=zeroCol ∨ x=p := by
      by_cases h0 : x=zeroCol
      · exact Or.inl h0
      by_cases he : x=p
      · exact Or.inr he
      exact False.elim (h2 ((any2_iff _ _).mpr ⟨x,hx,p,hp,decide_eq_true ⟨h0,of_decide_eq_true hp0,he⟩⟩))
    exact Nat.le_trans (monotone_filter cube A _ (fun x hx h => decide_eq_true (hsmall x (List.mem_filter.mpr ⟨hx,h⟩))))
      (Nat.le_trans (one_nonzero p) (by decide))
  · apply Nat.le_trans (monotone_filter cube A (fun c => decide (c=zeroCol ∨ c=zeroCol)) ?_)
      (Nat.le_trans (one_nonzero zeroCol) (by decide))
    intro x hx ha
    by_cases he : x=zeroCol
    · exact decide_eq_true (Or.inl he)
    · exact False.elim (h1 (List.any_eq_true.mpr ⟨x,List.mem_filter.mpr ⟨hx,ha⟩,decide_eq_true he⟩))

private theorem rank_mono (A B : Alphabet) (h : ∀ x ∈ letters A, x ∈ letters B) : rank A ≤ rank B := by
  have h4 (ha : any4 (letters A) minor4 = true) : any4 (letters B) minor4 = true := by
    obtain ⟨p,hp,q,hq,r,hr,s,hs,he⟩ := (any4_iff _ _).mp ha
    exact (any4_iff _ _).mpr ⟨p,h p hp,q,h q hq,r,h r hr,s,h s hs,he⟩
  have h3 (ha : any3 (letters A) minor3 = true) : any3 (letters B) minor3 = true := by
    obtain ⟨p,hp,q,hq,r,hr,he⟩ := (any3_iff _ _).mp ha
    exact (any3_iff _ _).mpr ⟨p,h p hp,q,h q hq,r,h r hr,he⟩
  unfold rank
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

private theorem signed_plane_minors (neg : Bool) : any4 (cube.filter (signedPlane neg)) minor4 = false := by
  cases neg <;> decide

theorem rank_plane (A : Alphabet) (neg : Bool) (h : ∀ c ∈ letters A, signedPlane neg c = true) : rank A ≤ 3 := by
  have hsub (c : Column) (hc : c ∈ letters A) : c ∈ letters (signedPlane neg) :=
    List.mem_filter.mpr ⟨mem_cube _,h _ hc⟩
  apply Nat.le_trans (rank_mono _ _ hsub)
  simp only [rank, letters, signed_plane_minors, Bool.false_eq_true, if_false]
  by_cases h3 : any3 (cube.filter (signedPlane neg)) minor3 = true <;> simp [h3]

def unionA (A B : Alphabet) : Alphabet := fun c => A c || B c

private theorem union_dims (A B : Alphabet) : rank A ≤ rank (unionA A B) ∧ rank B ≤ rank (unionA A B) := by
  constructor
  · apply rank_mono; intro c hc; have hh := (List.mem_filter.mp hc).2
    exact List.mem_filter.mpr ⟨mem_cube _, by simp [unionA, hh]⟩
  · apply rank_mono; intro c hc; have hh := (List.mem_filter.mp hc).2
    exact List.mem_filter.mpr ⟨mem_cube _, by simp [unionA, hh]⟩

private theorem powerArithmetic (a b v : Nat) (ha : a ≤ 4) (hb : b ≤ v) :
    4*(2^a)^2*(2^b)^2 ≤ 2^(a+b+v+6) := by
  change (2^2)*(2^a)^2*(2^b)^2 ≤ _
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide); omega

private theorem planeArithmetic {x y a b v : Nat} (ha : 2 ≤ a ∧ a ≤ 3)
    (hb : 2 ≤ b ∧ b ≤ 3) (hv : 2 ≤ v ∧ v ≤ 3) (hav : a ≤ v) (hbv : b ≤ v)
    (hx : x ≤ 2^a) (hy : y ≤ 2^b) (hx6 : x ≤ 6) (hy6 : y ≤ 6) :
    2*x^2*y^2 ≤ 2^(a+b+v+3) := by
  have hx' : x ≤ min (2^a) 6 := Nat.le_min.mpr ⟨hx,hx6⟩
  have hy' : y ≤ min (2^b) 6 := Nat.le_min.mpr ⟨hy,hy6⟩
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx' 2)) (Nat.pow_le_pow_left hy' 2)) ?_
  have aa : a=2 ∨ a=3 := by omega
  have bb : b=2 ∨ b=3 := by omega
  have vv : v=2 ∨ v=3 := by omega
  rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;> rcases vv with rfl | rfl <;>
    first | decide | omega

/-- All assignments to a chronological list of permitted column alphabets. -/
def assignments : List (List Column) → List (List Column)
  | [] => [[]]
  | alphabet::slots => alphabet.flatMap (fun x => (assignments slots).map (x::·))

private theorem count_assign_cons (xs : List Column) (slots : List (List Column)) :
    (assignments (xs::slots)).length = xs.length*(assignments slots).length := by
  rw [assignments]
  induction xs with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- For each of the k pinned pairs, interleave two L coordinates, two R
coordinates, and its associated T coordinate. Their product is the same
as for the original ordering into three blocks. Additional admissibility
conditions may be imposed by filtering the resulting list. -/
def slots (A B : Alphabet) (test : Column → Bool) (pins : List (Bool×Bool)) :=
  pins.flatMap (fun p => [letters A, letters A, letters B, letters B, fixedColumns p.1 p.2 test])

private theorem product_count (A B : Alphabet) (test : Column → Bool) (pins : List (Bool×Bool))
    (lim : Nat) (hf : ∀ x u, (fixedColumns x u test).length ≤ lim) :
    (assignments (slots A B test pins)).length ≤ (lim*(letters A).length^2*(letters B).length^2)^pins.length := by
  induction pins with
  | nil => simp [slots, assignments]
  | cons p ps ih =>
    change (assignments (letters A::letters A::letters B::letters B::fixedColumns p.1 p.2 test:: slots A B test ps)).length ≤ _
    simp only [count_assign_cons, List.length_cons]
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul (hf p.1 p.2) ih
    have h' := Nat.mul_le_mul_left ((letters A).length*((letters A).length*((letters B).length*(letters B).length))) h
    simpa only [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'

/-- The Appendix's exact t^(a+b+v+6) bound for d=2, for every further
filter on the finite candidate assignments and t=2^k. -/
theorem rank_two_count (A B : Alphabet) (pins : List (Bool×Bool)) (keep : List Column → Bool) :
    ((assignments (slots A B (fun _ => true) pins)).filter keep).length ≤
    (2^pins.length)^(rank A+rank B+rank (unionA A B)+6) := by
  let E := rank A+rank B+rank (unionA A B)+6
  have hsize := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (rank_alphabet A) 2))
    (Nat.pow_le_pow_left (rank_alphabet B) 2)
  have hbase : 4*(letters A).length^2*(letters B).length^2 ≤ 2^E :=
    Nat.le_trans hsize (powerArithmetic _ _ _ (rank_range A).2 (union_dims A B).2)
  have hh := Nat.le_trans (List.length_filter_le keep _)
     (Nat.le_trans (product_count A B _ pins 4 (fun x u => Nat.le_of_eq (four_choices x u)))
       (Nat.pow_le_pow_left hbase pins.length))
  simpa only [← Nat.pow_mul, Nat.mul_comm] using hh

/-- The corresponding t^(a+b+v+3) bound for proportional nonzero
ternary difference rows. The signed-plane assumptions concern the actual
letters in the two alphabets. -/
theorem rank_one_count (A B : Alphabet) (pins : List (Bool×Bool)) (sign : Bool)
    (hA : ∀ c ∈ letters A, signedPlane sign c = true)
    (hB : ∀ c ∈ letters B, signedPlane sign c = true) (keep : List Column → Bool) :
    ((assignments (slots A B (signedPlane sign) pins)).filter keep).length ≤
    (2^pins.length)^(rank A+rank B+rank (unionA A B)+3) := by
  have hu (c : Column) (hc : c ∈ letters (unionA A B)) : signedPlane sign c = true := by
    have hm := (List.mem_filter.mp hc).2
    rcases (Bool.or_eq_true _ _).mp hm with ha | hb
    · exact hA _ (List.mem_filter.mpr ⟨mem_cube _,ha⟩)
    · exact hB _ (List.mem_filter.mpr ⟨mem_cube _,hb⟩)
  have hbase := planeArithmetic ⟨(rank_range A).1,rank_plane A sign hA⟩
    ⟨(rank_range B).1,rank_plane B sign hB⟩ ⟨(rank_range _).1,rank_plane _ sign hu⟩
    (union_dims A B).1 (union_dims A B).2 (rank_alphabet A) (rank_alphabet B)
    (plane_alphabet_bound A sign hA) (plane_alphabet_bound B sign hB)
  have hh := Nat.le_trans (List.length_filter_le keep _)
     (Nat.le_trans (product_count A B _ pins 2 (fun x u => at_most_two x u sign))
       (Nat.pow_le_pow_left hbase pins.length))
  simpa only [← Nat.pow_mul, Nat.mul_comm] using hh

/-- The deficit of every nongeneric dimension tuple supplies at least one
power of Λ, as used in the second-moment sum. -/
theorem exceptional_exponent (a b v d : Nat) (h₁ : a ≤ 4 ∧ b ≤ 4 ∧ v ≤ 4)
    (h₂ : d=1 ∨ d=2) (h₃ : d=1 → a ≤ 3 ∧ b ≤ 3 ∧ v ≤ 3)
    (h₄ : ¬ (a=4 ∧ b=4 ∧ v=4 ∧ d=2)) : a+b+v-2*d ≤ 7 := by omega

/-- Integer vectors in the rational span: closure under addition, integer
scaling and division by a nonzero common denominator. This representation
lets the rank-one result be applied to all binary columns in a fixed span,
including columns absent from the particular quadruple that generated it. -/
def embed (p : Column) : Normal := ⟨bit p.x,bit p.y,bit p.x',bit p.y'⟩
def add (u v : Normal) : Normal := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def mul (z : Int) (u : Normal) : Normal := ⟨z*u.a,z*u.b,z*u.c,z*u.d⟩

inductive InSpan (src : List Column) : Normal → Prop
  | zero : InSpan src zeroNormal
  | source {p} : p ∈ src → InSpan src (embed p)
  | plus {u v} : InSpan src u → InSpan src v → InSpan src (add u v)
  | scale (z : Int) {v} : InSpan src v → InSpan src (mul z v)
  | clear {z v} : z ≠ 0 → InSpan src (mul z v) → InSpan src v

def linearTest (neg : Bool) (v : Normal) := (v.c-v.d) - (if neg then -(v.a-v.b) else v.a-v.b)

private theorem linear_add (neg : Bool) (u v : Normal) :
    linearTest neg (add u v) = linearTest neg u + linearTest neg v := by
  cases neg <;> simp [linearTest, add] <;> omega

private theorem linear_mul (neg : Bool) (z : Int) (v : Normal) :
    linearTest neg (mul z v) = z * linearTest neg v := by
  cases neg <;> simp [linearTest, mul, Int.mul_sub, Int.mul_add, Int.mul_neg] <;> omega

private theorem linear_embed (sign : Bool) (p : Column) :
    linearTest sign (embed p) = 0 ↔ signedPlane sign p = true := by
  cases sign <;> simp [linearTest, embed, signedPlane, delta, delta'] <;> omega

private theorem plane_closed (src : List Column) (sign : Bool)
    (h : ∀ p ∈ src, signedPlane sign p = true) {v : Normal} (hv : InSpan src v) :
    linearTest sign v = 0 := by
  induction hv with
  | zero => cases sign <;> decide
  | source hp => exact (linear_embed _ _).mpr (h _ hp)
  | plus _ _ h₁ h₂ => simp [linear_add, h₁, h₂]
  | scale _ _ ih => simp [linear_mul, ih]
  | clear hz _ ih =>
    apply Int.eq_of_mul_eq_mul_left hz
    simpa [linear_mul] using ih

/-- Only proportionality on the input generators is assumed. The necessary
plane restrictions on entire binary span alphabets are derived. -/
theorem rank_one_from_rows (left right : List Column) (A B : Alphabet) (pins : List (Bool×Bool))
    (keep : List Column → Bool)
    (leftSpan : ∀ c ∈ letters A, InSpan left (embed c))
    (rightSpan : ∀ c ∈ letters B, InSpan right (embed c))
    {p q : Int} (hp : p ≠ 0) (hq : q ≠ 0)
    (nonzero : ∃ c ∈ left++right, delta c ≠ 0)
    (dep : ∀ c ∈ left++right, p*delta' c = q*delta c) :
    ∃ sign : Bool, (∀ c ∈ left++right, signedPlane sign c = true) ∧
    ((assignments (slots A B (signedPlane sign) pins)).filter keep).length ≤
    (2^pins.length)^(rank A+rank B+rank (unionA A B)+3) := by
  obtain ⟨sign, hs⟩ := proportional_sign _ hp hq nonzero dep
  refine ⟨sign, hs, rank_one_count _ _ _ _ ?_ ?_ _⟩
  · intro c hc
    exact (linear_embed _ _).mp (plane_closed left sign (fun u hu => hs u (List.mem_append_left _ hu)) (leftSpan c hc))
  · intro c hc
    exact (linear_embed _ _).mp (plane_closed right sign (fun u hu => hs u (List.mem_append_right _ hu)) (rightSpan c hc))

private theorem bit_product (a b : Bool) : 0 ≤ bit a*bit b ∧ bit a*bit b ≤ 1 := by
  cases a <;> cases b <;> decide

private theorem minor2_bound (a b c d : Bool) :
    -1 ≤ bit a*bit d-bit b*bit c ∧ bit a*bit d-bit b*bit c ≤ 1 := by
  have h := bit_product a d
  have h' := bit_product b c
  omega

private theorem det3_bound (a b c d e f g h i : Bool) :
    let v := det3 (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) (bit g) (bit h) (bit i)
    (-3 ≤ v ∧ v ≤ 3) := by
  have h1 := minor2_bound e f h i
  have h2 := minor2_bound d f g i
  have h3 := minor2_bound d e g h
  cases a <;> cases b <;> cases c <;> simp [det3, bit] at * <;> omega

private def Bounded (n : Normal) : Prop :=
  (-3 ≤ n.a ∧ n.a ≤ 3) ∧ (-3 ≤ n.b ∧ n.b ≤ 3) ∧
  (-3 ≤ n.c ∧ n.c ≤ 3) ∧ (-3 ≤ n.d ∧ n.d ≤ 3)

private theorem cross_bound (u v w : Column) : Bounded (cross u v w) := by
  have h₁ := det3_bound u.y v.y w.y u.x' v.x' w.x' u.y' v.y' w.y'
  have h₂ := det3_bound u.x v.x w.x u.x' v.x' w.x' u.y' v.y' w.y'
  have h₃ := det3_bound u.x v.x w.x u.y v.y w.y u.y' v.y' w.y'
  have h₄ := det3_bound u.x v.x w.x u.y v.y w.y u.x' v.x' w.x'
  dsimp only [cross, Bounded]; omega

private theorem eval_bound (n : Normal) (p : Column) (h : Bounded n) : -12 ≤ eval n p ∧ eval n p ≤ 12 := by
  rcases p with ⟨x,y,u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> simp [eval, bit, Bounded] at * <;> omega

private theorem mod_zero_reflect (p a : Int) (hp : 24 < p) (hl : -12 ≤ a) (hu : a ≤ 12) :
    a%p = 0 ↔ a=0 := by
  constructor
  · intro hm
    by_cases h : a < 0
    · have he := Int.emod_eq_of_lt (show 0 ≤ a+p by omega) (show a+p < p by omega)
      rw [Int.add_emod, hm] at he; simp at he; omega
    · simpa [Int.emod_eq_of_lt (by omega) (by omega : a < p)] using hm
  · intro he; simp [he]

def modNormal (n : Normal) (p : Int) : Normal := ⟨n.a%p,n.b%p,n.c%p,n.d%p⟩

private theorem normal_reflect (n : Normal) (p : Int) (hp : 24 < p) (h : Bounded n) :
    modNormal n p = zeroNormal ↔ n = zeroNormal := by
  rcases n with ⟨a,b,c,d⟩
  dsimp only [Bounded] at h
  simp only [modNormal, zeroNormal, Normal.mk.injEq]
  rw [mod_zero_reflect p a hp (by omega) (by omega), mod_zero_reflect p b hp (by omega) (by omega),
      mod_zero_reflect p c hp (by omega) (by omega), mod_zero_reflect p d hp (by omega) (by omega)]

def rankModulo (p : Int) (A : Alphabet) : Nat :=
  if any4 (letters A) (fun u v w z => decide (eval (cross u v w) z % p ≠ 0)) then 4
  else if any3 (letters A) (fun u v w => decide (modNormal (cross u v w) p ≠ zeroNormal)) then 3 else 2

/-- In the admissible range (rank at least two), the two minor ranks are
identical before and after reduction modulo any integer larger than 24.
For a prime this is the field-rank comparison used by the manuscript. -/
theorem minor_rank_modulo (p : Int) (hp : 24 < p) (A : Alphabet) : rankModulo p A = rank A := by
  have h4 : (fun u v w z => decide (eval (cross u v w) z % p ≠ 0)) = minor4 := by
    funext u v w z
    have hh := eval_bound _ z (cross_bound u v w)
    simp only [minor4, ne_eq, mod_zero_reflect p _ hp hh.1 hh.2]
  have h3 : (fun u v w => decide (modNormal (cross u v w) p ≠ zeroNormal)) = minor3 := by
    funext u v w
    simp only [minor3, ne_eq, normal_reflect _ p hp (cross_bound u v w)]
  simp only [rankModulo, rank, h4, h3]

end PESSProof.RandomRanks
