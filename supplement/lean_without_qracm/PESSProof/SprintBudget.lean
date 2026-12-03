import PESSProof.Dyadic

/-! Finite integer address-length and search-exponent calculations.  The block
size uses the integer binary length, avoiding a real-number oracle. -/
namespace PESSProof.SprintBudget

/-- Simple integral square root. Its argument is `n * bitLength n`. -/
def isqrt : Nat → Nat
  | 0 => 0
  | n+1 => let r := isqrt n; if (r+1)*(r+1) ≤ n+1 then r+1 else r

theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n+1)*(isqrt n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [isqrt]
    by_cases h : (isqrt n+1)*(isqrt n+1) ≤ n+1
    · rw [if_pos h]; refine ⟨h, ?_⟩
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *; omega
    · rw [if_neg h]; omega

private theorem le_isqrt {k n : Nat} (h : k*k ≤ n) : k ≤ isqrt n := by
  have hh := (isqrt_spec n).2
  by_cases hle : k ≤ isqrt n
  · exact hle
  · have hl : isqrt n+1 ≤ k := by omega
    have := Nat.mul_le_mul hl hl
    omega

private theorem exp_dominates (k : Nat) (hk : 64 ≤ k) : 1073741824*(k+1) ≤ 2^k := by
  induction hk with
  | refl => decide
  | step h ih => rw [Nat.pow_succ]; omega

def bits (n : Nat) := n.log2+1

def block (n : Nat) := isqrt (n*bits n) / 64

/-- All size inequalities used by the encoder follow uniformly after a single
explicit (large) threshold on the binary length of the dimension. -/
structure Window (n b r t : Nat) : Prop where
  bpos : 0 < b
  rlarge : 1048576 ≤ r
  room : 128*r ≤ b
  fewBlocks : 32*t ≤ b
  manyLowChoices : 1024*b ≤ t*r
  fits : t*b ≤ n
  atLeastFour : 4 ≤ t

theorem parameter_window (n : Nat) (hn : 1048576 ≤ bits n) :
    Window n (block n) (bits n) (n / block n) := by
  let r := bits n
  let root := isqrt (n*r)
  let b := block n
  let t := n/b
  have hr : 1048576 ≤ r := hn
  have hn0 : n ≠ 0 := by intro e; subst n; simp [bits] at hn
  have hexp : 1073741824*r ≤ n := Nat.le_trans
    (exp_dominates n.log2 (by dsimp [bits] at hn; omega)) (Nat.log2_self_le hn0)
  have hsq : (8192*r)*(8192*r) ≤ n*r := by
    have hmul := Nat.mul_le_mul_right r hexp
    have hconst : (8192*r)*(8192*r) = 67108864*(r*r) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]; omega
    rw [hconst]; simp only [Nat.mul_assoc] at hmul; omega
  have hroot : 8192*r ≤ root := le_isqrt hsq
  have hroom : 128*r ≤ b := by change 128*r ≤ root/64; omega
  have hb : 0 < b := by omega
  have hfit : t*b ≤ n := Nat.div_mul_le_self _ _
  have hlo : (64*b)*(64*b) ≤ n*r := by
    have h64 : 64*b ≤ root := by dsimp [b, block, root, r]; omega
    exact Nat.le_trans (Nat.mul_le_mul h64 h64) (isqrt_spec (n*r)).1
  have hhi : n*r < (128*b)*(128*b) := by
    have h128 : root+1 ≤ 128*b := by change isqrt (n*bits n)+1 ≤ 128*(isqrt (n*bits n)/64); dsimp [b, block] at hb; omega
    exact Nat.lt_of_lt_of_le (isqrt_spec (n*r)).2 (Nat.mul_le_mul h128 h128)
  have h128eq : (128*b)*(128*b) = b*(16384*b) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega
  have h64eq : (64*b)*(64*b) = b*(4096*b) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega
  rw [h128eq] at hhi; rw [h64eq] at hlo
  have hmul := Nat.mul_le_mul_right r hfit
  have hsmall : t*r ≤ 16384*b := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul) (Nat.le_of_lt hhi)) hb
  have h32 : 32*t ≤ b := by
    have hr' : 524288 ≤ r := by omega
    have h' := Nat.mul_le_mul_left t hr'
    rw [Nat.mul_comm t 524288] at h'; omega
  have hdiv : n ≤ (t+1)*b := by
    have hmod := Nat.mod_lt n hb
    have hdec := Nat.mod_add_div n b
    rw [Nat.mul_comm b (n/b)] at hdec
    change n ≤ (n/b+1)*b; rw [Nat.add_mul, Nat.one_mul]; omega
  have hmany : 4096*b ≤ (t+1)*r := Nat.le_of_mul_le_mul_left
    (Nat.le_trans hlo (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_right r hdiv)) hb
  rw [Nat.add_mul, Nat.one_mul] at hmany
  have htr : 1024*b ≤ t*r := by omega
  have h4 : 4 ≤ t := by
    by_cases hc : 4 ≤ t
    · exact hc
    · have h' := Nat.mul_le_mul_right r (show t ≤ 3 by omega)
      omega
  exact ⟨hb, hr, hroom, h32, htr, hfit, h4⟩

/-- Fixed fields: branch, modular lift, and jump bitmap. The scale header of
an individual jump is allocated `r+2` bits. -/
def jumpBits (n b r t j : Nat) : Nat :=
  (1+r+t) + (n-j*b) + j*((b-2*(4*r)) + (r+2) + 1 + 4*r)

/-- The regular code chooses the `t/4` low blocks proved by `mask_cover`,
transmits every low ordinal bit except the first `20*b`, and writes all
outside masks literally. This variant keeps the inner register exactly
`20*b` bits. Header widths cover the branch, lift, level, high index,
low bitmap, residue modulo `t+2`, and the high ordinal. -/
def regularBits (n b r t : Nat) : Nat :=
  let k := t/4
  let s := 4*r
  let header := 1+r+(r+2)+r+t+(r+1)+2*s
  header + (n-(k+1)*b) + k*(b-s+1) + (k*s-20*b)

def saving (b : Nat) := 41*b/2

/-- The low chunks jointly supply the required number of free index bits. -/
theorem low_terminal_room {n b r t : Nat} (w : Window n b r t) : 20*b ≤ (t/4)*(4*r) := by
  have hq : t ≤ 4*(t/4)+3 := by omega
  have h := Nat.mul_le_mul_right r hq
  simp only [Nat.add_mul, Nat.mul_assoc] at h
  have htr := w.manyLowChoices
  have hrb := w.room
  have hswap : (t/4)*(4*r) = 4*((t/4)*r) := by ac_rfl
  rw [hswap]; omega

theorem jump_budget {n b r t j : Nat} (w : Window n b r t) (hj : j ≤ t) (hmany : t ≤ 4*j) :
    jumpBits n b r t j + saving b ≤ n := by
  have hr := w.rlarge
  have hroom := w.room
  have hsize : j*b ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ hj) w.fits
  have heq : (b-2*(4*r)) + (r+2)+1+4*r + (3*r-3) = b := by omega
  have hsplit := congrArg (fun x => j*x) heq
  simp only [Nat.mul_add] at hsplit
  have hz : 2*r ≤ 3*r-3 := by omega
  have hlow := Nat.mul_le_mul_left j hz
  have hmul := Nat.mul_le_mul_right r hmany
  have htr := w.manyLowChoices
  have hf := w.fewBlocks
  have hqa : j*(2*r) = 2*(j*r) := by ac_rfl
  rw [hqa] at hlow
  rw [Nat.mul_assoc] at hmul
  unfold jumpBits saving
  simp only [Nat.mul_add]
  omega

theorem regular_budget {n b r t : Nat} (w : Window n b r t) :
    regularBits n b r t + saving b ≤ n := by
  let k := t/4
  let s := 4*r
  have ht := w.atLeastFour
  have hroom := w.room
  have htr := low_terminal_room w
  have hsmall := w.fewBlocks
  have hfit : (k+1)*b ≤ n := Nat.le_trans
    (Nat.mul_le_mul_right b (show k+1 ≤ t by dsimp [k]; omega)) w.fits
  have hs : s ≤ b := by dsimp [s]; omega
  have hdecomp : k*(b-s) + k*s = k*b := by rw [← Nat.mul_add, Nat.sub_add_cancel hs]
  have htail : 20*b ≤ k*s := htr
  change (1+r+(r+2)+r+t+(r+1)+2*s) + (n-(k+1)*b) + k*(b-s+1) + (k*s-20*b) + 41*b/2 ≤ n
  rw [Nat.add_mul, Nat.one_mul] at hfit ⊢
  rw [Nat.mul_add, Nat.mul_one]
  have hk : k ≤ t := by dsimp [k]; omega
  dsimp only [s] at *; omega

/-- Helpers for the elementary powers in the Fourier and search budgets.
They are rounded upwards, so these integer exponents can upper-bound the
corresponding square roots even for odd dimensions. -/
def halfUp (x : Nat) : Nat := (x+1)/2

def smallSampler (n b : Nat) := halfUp (n-b/4)

def addressSearch (n b : Nat) := 10*b + halfUp (n-saving b)

def denseSearch (n b : Nat) := 10*b + halfUp (2*n-saving b-(n-b/4))

def maxSearch (n b : Nat) := max (smallSampler n b) (max (addressSearch n b) (denseSearch n b))

theorem eighth_saving {n b : Nat} (h : saving b ≤ n) :
    8*maxSearch n b + b ≤ 4*n+16 := by
  simp only [maxSearch, smallSampler, addressSearch, denseSearch, halfUp, saving] at *
  omega

theorem all_budgets (n : Nat) (hn : 1048576 ≤ bits n) :
    let b := block n
    let r := bits n
    let t := n/b
    (∀ j, j ≤ t → t ≤ 4*j → jumpBits n b r t j + saving b ≤ n) ∧
    regularBits n b r t + saving b ≤ n ∧ 20*b ≤ (t/4)*(4*r) ∧
    8*maxSearch n b + b ≤ 4*n+16 := by
  let w := parameter_window n hn
  have he := regular_budget w
  exact ⟨fun _ hj hm => jump_budget w hj hm, he, low_terminal_room w, eighth_saving (by omega)⟩

/-- Bit-level field, stored least-significant field first. -/
structure Field where
  width : Nat
  value : Nat

/-- Packed fixed-width registers with ordinary binary concatenation. -/
def pack : List Field → Nat
  | [] => 0
  | x::xs => x.value + 2^x.width * pack xs

def unpack : List Nat → Nat → List Nat
  | [], _ => []
  | w::ws, u => u % (2^w) :: unpack ws (u / 2^w)

theorem pack_in_range (xs : List Field) (h : ∀ f ∈ xs, f.value < 2^f.width) :
    pack xs < 2^(xs.map Field.width).sum := by
  induction xs with
  | nil => decide
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hh := Nat.mul_le_mul_left (2^f.width) (show pack fs+1 ≤ 2^(fs.map Field.width).sum from ht)
    rw [Nat.mul_add, Nat.mul_one] at hh
    simp only [pack, List.map_cons, List.sum_cons, Nat.pow_add]
    omega

theorem unpack_pack (xs : List Field) (h : ∀ f ∈ xs, f.value < 2^f.width) :
    unpack (xs.map Field.width) (pack xs) = xs.map Field.value := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    have hf := h f (by simp)
    have hp : 0 < 2^f.width := Nat.pow_pos (by decide)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, pack, unpack, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, ht]

theorem padding_safe (fs : List Field) (n h : Nat) (hlen : (fs.map Field.width).sum+h ≤ n)
    (hv : ∀ f ∈ fs, f.value < 2^f.width) : pack fs < 2^(n-h) :=
  Nat.lt_of_lt_of_le (pack_in_range fs hv) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Removing the lowest `d` terminal bits is reversible once the terminal
search supplies their values. It leaves only `w-d` explicit bits. -/
theorem split_terminal {u w d : Nat} (hd : d ≤ w) (hu : u < 2^w) :
    u / 2^d < 2^(w-d) ∧ u % 2^d < 2^d ∧ u % 2^d + 2^d*(u/2^d) = u := by
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  refine ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_, Nat.mod_lt _ hp, Nat.mod_add_div _ _⟩
  simpa only [← Nat.pow_add, Nat.sub_add_cancel hd] using hu

/-- Cardinality estimates on the concrete chunk and parent dictionaries imply
the bit widths used above, including the extra bit for overlapping chunks. -/
theorem chunk_field {labels b s : Nat} (hs : s ≤ b) (h : labels*2^s ≤ 2*2^b) :
    labels ≤ 2^(b-s+1) := by
  apply Nat.le_of_mul_le_mul_right (c := 2^s) _ (Nat.pow_pos (by decide))
  have hd : b-s+1+s = b+1 := by omega
  rw [← Nat.pow_add, hd, Nat.pow_succ]; simpa only [Nat.mul_comm] using h

theorem parent_field {labels b s : Nat} (hs : 2*s ≤ b) (h : labels*((2^s)*(2^s)) ≤ 2^b) :
    labels ≤ 2^(b-2*s) := by
  apply Nat.le_of_mul_le_mul_right (c := 2^s*2^s) _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hd : b-2*s + (s+s) = b := by omega
  rw [← Nat.pow_add, ← Nat.pow_add, hd]; simpa only [Nat.pow_add] using h

theorem header_ranges (n b r t : Nat) (w : Window n b r t) (hb : r = bits n)
    (total : Nat) (hmax : total ≤ n*2^n) :
    n < 2^r ∧ t < 2^r ∧ t+2 ≤ 2^(r+1) ∧ total.log2+1 < 2^(r+2) ∧ 2^(4*r) ≤ (2*n)^4 := by
  have ht : t ≤ n := Nat.le_trans (by simpa using Nat.mul_le_mul_left t w.bpos) w.fits
  have hn : 0 < n := by have := w.atLeastFour; omega
  have hpow : n < 2^r := hb ▸ Nat.lt_log2_self
  have tscale : total ≤ 2^(n+n) := by
    rw [Nat.pow_add]; exact Nat.le_trans hmax (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))
  have htop : total.log2 ≤ n+n := by
    cases he : total with
    | zero => simp
    | succ z =>
      have := Nat.log2_self_le (show total ≠ 0 by omega)
      by_cases hz : total.log2 ≤ n+n
      · simpa [he] using hz
      · have hp := Nat.pow_lt_pow_of_lt (a := 2) (by decide) (show n+n < total.log2 by omega)
        omega
  have low := Nat.log2_self_le (show n ≠ 0 by omega)
  have upper : 2^r ≤ 2*n := by rw [hb, bits, Nat.pow_succ]; omega
  constructor; exact hpow
  constructor; omega
  constructor; rw [Nat.pow_succ]; omega
  constructor; rw [Nat.pow_add]; change total.log2+1 < 2^r*4; omega
  rw [Nat.mul_comm 4 r, Nat.pow_mul]; exact Nat.pow_le_pow_left upper 4

/-- Squaring gives an exact certificate for the scale `sqrt(n*bits n)`.
In particular, the block length cannot become a bounded or logarithmic saving. -/
theorem scale_squared (n : Nat) (hn : 1048576 ≤ bits n) :
    (64*block n)*(64*block n) ≤ n*bits n ∧ n*bits n < (128*block n)*(128*block n) := by
  have w := parameter_window n hn
  have hb := w.bpos
  let z := isqrt (n*bits n)
  have h1 : 64*block n ≤ z := by change 64*(z/64) ≤ z; omega
  have h2 : z+1 ≤ 128*block n := by change 0 < z/64 at hb; change z+1 ≤ 128*(z/64); omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul h1 h1) (isqrt_spec _).1,
     Nat.lt_of_lt_of_le (isqrt_spec _).2 (Nat.mul_le_mul h2 h2)⟩

private theorem sumRepeat (k w : Nat) : (List.replicate k w).sum = k*w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul, Nat.add_comm]

private theorem appendSum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sumRows (k : Nat) (ws : List Nat) : (List.replicate k ws).flatten.sum = k*ws.sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, appendSum, ih, Nat.add_mul, Nat.add_comm]

/-- Lists of the register widths in the two whole-address layouts. The
literal masks and their leftover bits are a single fixed-width field here. -/
def jumpLayout (n b r t j : Nat) : List Nat :=
  [1,r,t,n-j*b] ++ (List.replicate j [r+2, b-2*(4*r), 1, 4*r]).flatten

def regularLayout (n b r t : Nat) : List Nat :=
  let k := t/4
  let s := 4*r
  [1,r,r+2,r,t,r+1,2*s,n-(k+1)*b] ++
    List.replicate k (b-s+1) ++ [k*s-20*b]

theorem jumpLayout_size (n b r t j : Nat) : (jumpLayout n b r t j).sum = jumpBits n b r t j := by
  simp only [jumpLayout, appendSum, sumRows, List.sum_cons, List.sum_nil, Nat.add_zero, jumpBits]
  ac_rfl

theorem regularLayout_size (n b r t : Nat) : (regularLayout n b r t).sum = regularBits n b r t := by
  simp only [regularLayout, appendSum, sumRepeat, List.sum_cons, List.sum_nil, Nat.add_zero, regularBits]
  ac_rfl

theorem packed_jump_address {n b r t j : Nat} (w : Window n b r t) (hj : j ≤ t) (hm : t ≤ 4*j)
    (fs : List Field) (layout : fs.map Field.width = jumpLayout n b r t j)
    (values : ∀ f ∈ fs, f.value < 2^f.width) :
    pack fs < 2^(n-saving b) ∧ unpack (jumpLayout n b r t j) (pack fs) = fs.map Field.value := by
  constructor
  · apply padding_safe _ _ _ _ values
    rw [layout, jumpLayout_size]; exact jump_budget w hj hm
  · rw [← layout]; exact unpack_pack _ values

theorem packed_regular_address {n b r t : Nat} (w : Window n b r t)
    (fs : List Field) (layout : fs.map Field.width = regularLayout n b r t)
    (values : ∀ f ∈ fs, f.value < 2^f.width) :
    pack fs < 2^(n-saving b) ∧ unpack (regularLayout n b r t) (pack fs) = fs.map Field.value := by
  constructor
  · apply padding_safe _ _ _ _ values
    rw [layout, regularLayout_size]; exact regular_budget w
  · rw [← layout]; exact unpack_pack _ values

/-- The nontrivial dictionary field widths hold on actual subset masks.
There is no assumption about the occupancy distribution or hash collisions. -/
theorem actual_dictionary_fields {n b r t : Nat} (w : Window n b r t) (ws : List Nat) (hw : ws.length = b)
    (j : Nat) :
    (PESSProof.Dyadic.lowLabels (PESSProof.Dyadic.blockValues ws) j (2^(4*r))).length ≤ 2^(b-4*r+1) ∧
    (PESSProof.Dyadic.parentKeys (PESSProof.Dyadic.blockValues ws) j (2^(4*r))).length ≤ 2^(b-2*(4*r)) := by
  have hr := w.room
  constructor
  · apply chunk_field (by omega)
    simpa [PESSProof.Dyadic.blockValues_length, hw] using
      PESSProof.Dyadic.lowLabels_budget (PESSProof.Dyadic.blockValues ws) j (2^(4*r))
  · apply parent_field (by omega)
    simpa [PESSProof.Dyadic.blockValues_length, hw] using
      PESSProof.Dyadic.parentKeys_budget (PESSProof.Dyadic.blockValues ws) j (2^(4*r))

end PESSProof.SprintBudget
