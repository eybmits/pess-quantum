import Std

/-! Dyadic bucket crossings and the block choices in the polynomial-space cover. -/
namespace PESSProof.Dyadic

/-- Index of the aligned bucket of width `2^j`. -/
def bucket (j v : Nat) : Nat := v / 2 ^ j

theorem bucket_parent (j v : Nat) : bucket (j+1) v = bucket j v / 2 := by
  simp [bucket, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- The actual supplied numerical labels in the bucket containing `v`. -/
def members (xs : List Nat) (j v : Nat) : List Nat :=
  xs.filter (fun w => decide (bucket j w = bucket j v))

def load (xs : List Nat) (j v : Nat) : Nat := (members xs j v).length

private theorem filter_length_mono {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp_all [List.filter_cons] <;> omega

theorem load_step (xs : List Nat) (j v : Nat) : load xs j v ≤ load xs (j+1) v := by
  apply filter_length_mono
  intro x hx
  simp only [decide_eq_true_eq] at hx ⊢
  simpa only [bucket_parent] using congrArg (fun z : Nat => z / 2) hx

theorem load_mono (xs : List Nat) (v : Nat) {i j : Nat} (h : i ≤ j) :
    load xs i v ≤ load xs j v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (load_step _ _ _)

theorem top_load (xs : List Nat) (v J : Nat) (hv : v < 2^J)
    (hall : ∀ x ∈ xs, x < 2^J) : load xs J v = xs.length := by
  unfold load members
  congr 1
  apply List.filter_eq_self.mpr
  intro a ha
  simp [bucket, Nat.div_eq_of_lt (hall a ha), Nat.div_eq_of_lt hv]

private theorem zero_members_of_absent (xs : List Nat) (v : Nat) (hv : v ∉ xs) :
    members xs 0 v = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  have hn : a ≠ v := fun e => hv (e ▸ ha)
  simp [bucket, hn]

theorem zero_load_le_one (xs : List Nat) (v : Nat) (h : xs.Nodup) :
    load xs 0 v ≤ 1 := by
  induction xs with
  | nil => simp [load, members]
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h
    by_cases hav : a = v
    · subst a
      have hz := zero_members_of_absent xs v ha
      simp [members, bucket] at hz
      simpa [load, members, bucket] using hz
    · simpa [load, members, bucket, hav] using ih hxs

/-- Finite bounded search for the first level meeting the occupancy threshold. -/
def crossing (xs : List Nat) (v L : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if L ≤ load xs j v then crossing xs v L j else j+1

theorem crossing_spec (xs : List Nat) (v L J : Nat) (top : L ≤ load xs J v) :
    crossing xs v L J ≤ J ∧ L ≤ load xs (crossing xs v L J) v ∧
    ∀ i, i < crossing xs v L J → load xs i v < L := by
  induction J with
  | zero => simp_all [crossing]
  | succ j ih =>
    by_cases h : L ≤ load xs j v
    · simpa [crossing, h] using
        And.intro (Nat.le_trans (ih h).1 (Nat.le_succ j)) (ih h).2
    · simp only [crossing, if_neg h, Nat.le_refl, true_and]
      refine ⟨top, ?_⟩
      intro i hi
      have := load_mono xs v (Nat.le_of_lt_succ hi)
      omega

/-- At a heavy first crossing its selected child is genuinely light. -/
theorem crossing_child (xs : List Nat) (v L J : Nat) (hnd : xs.Nodup)
    (hL : 1 < L) (top : L ≤ load xs J v) :
    0 < crossing xs v L J ∧ load xs (crossing xs v L J - 1) v < L := by
  obtain ⟨_, hgood, hprev⟩ := crossing_spec xs v L J top
  have hn : crossing xs v L J ≠ 0 := by
    intro hz
    rw [hz] at hgood
    have := zero_load_le_one xs v hnd
    omega
  exact ⟨by omega, hprev _ (by omega)⟩

/-- Number of full-sized possibly overlapping chunks used on a nonempty bucket. -/
def chunks (R L : Nat) : Nat := (R-1)/L + 1

def chunkStart (R L k : Nat) : Nat := min (k*L) (R-L)

/-- For every position the naive quotient chooses a valid full chunk.
The last chunk shifts left if the bucket size is not divisible by `L`. -/
theorem chunk_covers {R L r : Nat} (hL : 0 < L) (hR : L ≤ R) (hr : r < R) :
    let k := r/L
    k < chunks R L ∧ chunkStart R L k ≤ r ∧ r < chunkStart R L k + L ∧
    chunkStart R L k + L ≤ R := by
  dsimp only
  have hmul := Nat.div_mul_le_self r L
  have hrem := Nat.mod_lt r hL
  have hdecomp := Nat.mod_add_div r L
  rw [Nat.mul_comm L (r/L)] at hdecomp
  have hquot : r/L ≤ (R-1)/L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  simp only [chunks, chunkStart]
  by_cases hk : r/L*L ≤ R-L
  · rw [Nat.min_eq_left hk]; omega
  · rw [Nat.min_eq_right (by omega : R-L ≤ r/L*L)]; omega

/-- The chunk ordinal budget summed across the actual loads of a block. -/
def heavyChunks (L : Nat) (loads : List Nat) : Nat :=
  ((loads.filter (fun r => decide (L ≤ r))).map (fun r => chunks r L)).sum

theorem heavyChunks_budget (L : Nat) (loads : List Nat) :
    heavyChunks L loads * L ≤ 2 * loads.sum := by
  induction loads with
  | nil => simp [heavyChunks]
  | cons r rs ih =>
    by_cases hh : L ≤ r
    · have hd := Nat.div_mul_le_self (r-1) L
      simp only [heavyChunks, List.filter_cons, decide_eq_true hh, if_true,
        List.map_cons, List.sum_cons, Nat.add_mul, chunks, Nat.one_mul] at *
      omega
    · simp [heavyChunks, hh] at *
      omega

/-- Number of parent buckets whose occupancy strictly exceeds the jump cap. -/
def heavyParents (cap : Nat) (loads : List Nat) : Nat :=
  (loads.filter (fun r => decide (cap < r))).length

theorem heavyParents_budget (cap : Nat) (loads : List Nat) :
    heavyParents cap loads * cap ≤ loads.sum := by
  induction loads with
  | nil => simp [heavyParents]
  | cons r rs ih =>
    by_cases hh : cap < r
    · simp [heavyParents, hh, Nat.add_mul] at ih ⊢; omega
    · simp [heavyParents, hh] at ih ⊢; omega

/-- Number of original labels in one bucket with prescribed index. -/
def loadAt (xs : List Nat) (j z : Nat) : Nat :=
  (xs.filter (fun a => decide (bucket j a = z))).length

private theorem distributed_cons (xs : List Nat) (j x : Nat) (keys : List Nat)
    (hnd : keys.Nodup) :
    (keys.map (loadAt (x::xs) j)).sum = (keys.map (loadAt xs j)).sum +
        (if bucket j x ∈ keys then 1 else 0) := by
  induction keys with
  | nil => simp
  | cons a ks ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hnd
    by_cases hx : bucket j x = a
    · have hnt : bucket j x ∉ ks := hx ▸ hnot
      simp [List.sum_cons, ih hn, hx, hnot, loadAt] <;> omega
    · by_cases hmem : bucket j x ∈ ks <;>
        simp [List.sum_cons, ih hn, hx, hmem, loadAt] <;> omega

/-- Distinct bucket indices never account for more labels than the original list. -/
theorem bucket_sum_le (xs : List Nat) (j : Nat) (keys : List Nat) (hnd : keys.Nodup) :
    (keys.map (loadAt xs j)).sum ≤ xs.length := by
  induction xs with
  | nil => induction keys with
           | nil => simp
           | cons k ks ih =>
             have := ih (List.nodup_cons.mp hnd).2
             simpa [loadAt] using this
  | cons x xs ih =>
    rw [distributed_cons xs j x keys hnd]
    simp only [List.length_cons]
    split <;> omega

theorem bucket_chunk_labels (xs : List Nat) (j L : Nat) (keys : List Nat)
    (hkeys : keys.Nodup) :
    heavyChunks L (keys.map (loadAt xs j)) * L ≤ 2 * xs.length := by
  exact Nat.le_trans (heavyChunks_budget _ _)
    (Nat.mul_le_mul_left 2 (bucket_sum_le xs j keys hkeys))

theorem jump_parent_labels (xs : List Nat) (j L : Nat) (keys : List Nat)
    (hkeys : keys.Nodup) :
    heavyParents (L*L) (keys.map (loadAt xs j)) * (L*L) ≤ xs.length := by
  exact Nat.le_trans (heavyParents_budget _ _) (bucket_sum_le xs j keys hkeys)

/-- An input-dependent, deterministic pivot of maximum scale. Ties keep the
leftmost winner. Using this pivot in place of the median only increases the
set of blocks eligible for the low groups. -/
def maximumFrom (s : Nat → Nat) (a : Nat) : List Nat → Nat
  | [] => a
  | b::bs => maximumFrom s (if s a < s b then b else a) bs

private theorem maximumFrom_spec (s : Nat → Nat) (xs : List Nat) (a : Nat) :
    maximumFrom s a xs ∈ a::xs ∧ ∀ i ∈ a::xs, s i ≤ s (maximumFrom s a xs) := by
  induction xs generalizing a with
  | nil => simp [maximumFrom]
  | cons b bs ih =>
    by_cases hab : s a < s b
    · simp only [maximumFrom, if_pos hab]
      obtain ⟨hm, hh⟩ := ih b
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with he | hb
      · subst i; exact Nat.le_trans (Nat.le_of_lt hab) (hh b (by simp))
      · exact hh i hb
    · simp only [maximumFrom, if_neg hab]
      obtain ⟨hm, hh⟩ := ih a
      constructor
      · rcases List.mem_cons.mp hm with he | hin
        · simp [he]
        · simp [hin]
      · intro i hi
        rcases List.mem_cons.mp hi with he | ht
        · exact hh i (by simp [he])
        · rcases List.mem_cons.mp ht with he | ht
          · subst i; exact Nat.le_trans (by omega) (hh a (by simp))
          · exact hh i (List.mem_cons_of_mem _ ht)

private theorem filterSplit (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun i => !(p i))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

/-- Block indices whose own first crossing exceeds the cap. -/
def jumpList (m : Nat) (xs : Nat → List Nat) (v : Nat → Nat) (L J : Nat) : List Nat :=
  (List.range m).filter fun i => decide (L*L < load (xs i) (crossing (xs i) (v i) L J) (v i))

/-- Literal many/few-jump dichotomy. The other branch supplies distinct low
indices, separated from the high pivot, with the required actual occupancies.
The last two assumptions are bounds on input lists and their integer sums. -/
theorem many_or_regular (m L J : Nat) (xs : Nat → List Nat) (v : Nat → Nat)
    (hm : 4 ≤ m) (hv : ∀ i, i < m → v i ∈ xs i)
    (hlen : ∀ i, i < m → L ≤ (xs i).length)
    (hbound : ∀ i, i < m → ∀ a ∈ xs i, a < 2^J) :
    m ≤ 4*(jumpList m xs v L J).length ∨
    ∃ high scale : Nat, ∃ lows : List Nat,
      high < m ∧ (lows.Nodup ∧ high ∉ lows) ∧ lows.length = m/4 ∧
      L ≤ load (xs high) scale (v high) ∧ load (xs high) scale (v high) ≤ L*L ∧
      ∀ i ∈ lows, i < m ∧ L ≤ load (xs i) scale (v i) := by
  let s (i : Nat) := crossing (xs i) (v i) L J
  let p (i : Nat) := decide (L*L < load (xs i) (s i) (v i))
  let goods := (List.range m).filter (fun i => !(p i))
  have hspec (i : Nat) (hi : i < m) : L ≤ load (xs i) (s i) (v i) := by
    apply (crossing_spec _ _ _ _ ?_).2.1
    rw [top_load _ _ _ (hbound i hi _ (hv i hi)) (hbound i hi)]
    exact hlen i hi
  by_cases hmany : m ≤ 4*(jumpList m xs v L J).length
  · exact Or.inl hmany
  right
  have splitLen : (jumpList m xs v L J).length + goods.length = m := by
    simpa [jumpList, goods, p, s] using filterSplit (List.range m) p
  have hglen : m/4 + 1 ≤ goods.length := by omega
  have hgnd : goods.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  obtain ⟨a, bs, hgs⟩ : ∃ a bs, goods = a::bs := by
    cases hg : goods with
    | nil => simp [hg] at hglen
    | cons a bs => exact ⟨a, bs, rfl⟩
  let h := maximumFrom s a bs
  obtain ⟨hin, hmax⟩ := maximumFrom_spec s bs a
  have hgood : h ∈ goods := hgs ▸ hin
  have hpr (i : Nat) (hi : i ∈ goods) : i < m ∧ load (xs i) (s i) (v i) ≤ L*L := by
    have ht := List.mem_filter.mp hi
    simpa [p] using ht
  let lows := (goods.erase h).take (m/4)
  refine ⟨h, s h, lows, (hpr h hgood).1, ?_, ?_, hspec h (hpr h hgood).1,
      (hpr h hgood).2, ?_⟩
  · exact ⟨List.Nodup.sublist (List.take_sublist _ _) (hgnd.erase _),
      fun hh => hgnd.not_mem_erase (List.mem_of_mem_take hh)⟩
  · simp [lows, List.length_erase_of_mem hgood, Nat.min_eq_left (by omega : m/4 ≤ goods.length-1)]
  · intro i hi
    have hig : i ∈ goods := List.mem_of_mem_erase (List.mem_of_mem_take hi)
    have him := (hpr i hig).1
    have his : s i ≤ s h := hmax i (hgs ▸ hig)
    exact ⟨him, Nat.le_trans (hspec i him) (load_mono _ _ his)⟩

private theorem rank_roundtrip {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (v : α)
    (hv : v ∈ xs) : xs[xs.idxOf v]? = some v := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    by_cases h : a = v
    · subst a; simp
    · have ht : v ∈ xs := (List.mem_cons.mp hv).resolve_left (Ne.symm h)
      have hbe : (a == v) = false := by cases e : a == v <;> simp_all
      simpa [List.idxOf_cons, hbe] using ih ht

private theorem rank_bounded {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {v : α}
    (hv : v ∈ xs) : xs.idxOf v < xs.length :=
  (List.getElem?_eq_some_iff.mp (rank_roundtrip xs v hv)).choose

private def uniqKeys : List Nat → List Nat
  | [] => []
  | a::as => if a ∈ uniqKeys as then uniqKeys as else a :: uniqKeys as

private theorem uniqKeys_mem (xs : List Nat) (a : Nat) : a ∈ uniqKeys xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uniqKeys]
  | cons c cs ih =>
    by_cases h : c ∈ uniqKeys cs
    · simp only [uniqKeys, if_pos h, List.mem_cons, ih]
      exact ⟨Or.inr, fun he => he.elim (fun eq => eq ▸ (ih.mp (eq ▸ h))) id⟩
    · simp [uniqKeys, h, ih]

private theorem uniqKeys_nodup (xs : List Nat) : (uniqKeys xs).Nodup := by
  induction xs with
  | nil => simp [uniqKeys]
  | cons c cs ih => by_cases h : c ∈ uniqKeys cs <;> simp [uniqKeys, h, ih]

/-- Actual occupied key list. Sorting followed by elimination of duplicates
fixes a common enumeration for both encoder and decoder. -/
def keysAt (xs : List Nat) (j : Nat) : List Nat :=
  uniqKeys ((xs.map (bucket j)).mergeSort (fun x y => decide (x ≤ y)))

theorem key_of_mem (xs : List Nat) (v j : Nat) (hv : v ∈ xs) : bucket j v ∈ keysAt xs j := by
  apply (uniqKeys_mem _ _).mpr
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  exact List.mem_map.mpr ⟨v, hv, rfl⟩

def atKey (xs : List Nat) (j z : Nat) : List Nat := xs.filter fun a => decide (bucket j a = z)

def parentKeys (xs : List Nat) (j L : Nat) : List Nat :=
  (keysAt xs j).filter fun z => decide (L*L < loadAt xs j z)

private theorem lowerSum (keys : List Nat) (f : Nat → Nat) (cap : Nat)
    (h : ∀ z ∈ keys, cap ≤ f z) : keys.length * cap ≤ (keys.map f).sum := by
  induction keys with
  | nil => simp
  | cons a ks ih =>
    have ha := h a (by simp)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp [Nat.add_mul]; omega

theorem parentKeys_budget (xs : List Nat) (j L : Nat) :
    (parentKeys xs j L).length * (L*L) ≤ xs.length := by
  refine Nat.le_trans (lowerSum _ (loadAt xs j) _ ?_) (bucket_sum_le _ _ _ ?_)
  · intro z hz
    have hh := (List.mem_filter.mp hz).2
    exact Nat.le_of_lt (of_decide_eq_true hh)
  · exact List.Nodup.sublist List.filter_sublist (uniqKeys_nodup _)

/-- Recover a jump word by heavy-parent ordinal, child direction and local ordinal. -/
def decodeJump (xs : List Nat) (childLevel L parentCode side wordCode : Nat) : Option Nat := do
  let z ← (parentKeys xs (childLevel+1) L)[parentCode]?
  (atKey xs childLevel (2*z+side))[wordCode]?

theorem jump_roundtrip (xs : List Nat) (v L J : Nat) (hv : v ∈ xs) (hnd : xs.Nodup)
    (hL : 1 < L) (top : L ≤ load xs J v)
    (jump : L*L < load xs (crossing xs v L J) v) :
    ∃ lev par side ord : Nat, lev+1 = crossing xs v L J ∧
      par < (parentKeys xs (lev+1) L).length ∧ side < 2 ∧ ord < L ∧
      decodeJump xs lev L par side ord = some v := by
  let j := crossing xs v L J
  let c := j-1
  let z := bucket j v
  let zc := bucket c v
  have ⟨hpos, hsmall⟩ := crossing_child xs v L J hnd hL top
  have hc : c + 1 = j := by dsimp [c, j]; omega
  have hz : z ∈ parentKeys xs j L := List.mem_filter.mpr
    ⟨key_of_mem xs v j hv, decide_eq_true jump⟩
  have hvc : v ∈ atKey xs c zc := List.mem_filter.mpr ⟨hv, by simp [zc]⟩
  have hparent : z = zc/2 := by
    change bucket j v = bucket c v / 2
    rw [← hc, bucket_parent]
  have hkind : 2*z + zc%2 = zc := by rw [hparent]; omega
  refine ⟨c, (parentKeys xs j L).idxOf z, zc%2, (atKey xs c zc).idxOf v,
    hc, ?_, by omega, ?_, ?_⟩
  · rw [hc]; exact rank_bounded hz
  · exact Nat.lt_trans (rank_bounded hvc) hsmall
  · simp only [decodeJump, hc, rank_roundtrip _ _ hz, Option.bind_some, hkind]
    change (atKey xs c (2*z+zc%2))[(atKey xs c zc).idxOf v]? = some v
    rw [hkind]
    exact rank_roundtrip _ _ hvc

def chunkAt (xs : List Nat) (L k : Nat) : List Nat :=
  (xs.drop (chunkStart xs.length L k)).take L

def chunksForKey (xs : List Nat) (j L z : Nat) : List (List Nat) :=
  let bs := atKey xs j z
  if L ≤ bs.length then (List.range (chunks bs.length L)).map (chunkAt bs L) else []

def lowLabels (xs : List Nat) (j L : Nat) : List (List Nat) :=
  (keysAt xs j).flatMap (chunksForKey xs j L)

private theorem chunk_list_size (ks xs : List Nat) (j L : Nat) :
    (ks.flatMap (chunksForKey xs j L)).length = heavyChunks L (ks.map (loadAt xs j)) := by
  induction ks with
  | nil => simp [heavyChunks]
  | cons z ks ih =>
    by_cases hz : L ≤ (atKey xs j z).length
    · have hload : L ≤ loadAt xs j z := hz
      simp [chunksForKey, hz, ih, heavyChunks, hload, List.filter_cons, loadAt, atKey] at hz ⊢
      simp [hz]
    · have hload : ¬ L ≤ loadAt xs j z := hz
      simp [chunksForKey, hz, ih, heavyChunks, hload, List.filter_cons, loadAt, atKey] at hz ⊢
      simp [Nat.not_le.mpr hz]

theorem lowLabels_budget (xs : List Nat) (j L : Nat) :
    (lowLabels xs j L).length * L ≤ 2 * xs.length := by
  unfold lowLabels
  rw [chunk_list_size]
  exact bucket_chunk_labels _ _ _ _ (uniqKeys_nodup _)

/-- The selected chunk and local ordinal decode to the original value. -/
def decodeLow (xs : List Nat) (j L label ord : Nat) : Option Nat := do
  let bs ← (lowLabels xs j L)[label]?
  bs[ord]?

theorem low_roundtrip (xs : List Nat) (v j L : Nat) (hL : 0 < L) (hv : v ∈ xs)
    (hh : L ≤ load xs j v) : ∃ lab ord, lab < (lowLabels xs j L).length ∧ ord < L ∧
    decodeLow xs j L lab ord = some v := by
  let z := bucket j v
  let bs := atKey xs j z
  have hbs : v ∈ bs := List.mem_filter.mpr ⟨hv, by simp [z]⟩
  have hsz : L ≤ bs.length := hh
  let r := bs.idxOf v
  have hr : r < bs.length := rank_bounded hbs
  let k := r/L
  let St := chunkStart bs.length L k
  have ⟨hk, hle, hup, _⟩ := chunk_covers hL hsz hr
  have hst : St ≤ r := hle
  have hoff : r-St < L := by change r - chunkStart bs.length L (r / L) < L; omega
  let ch := chunkAt bs L k
  have hm : ch ∈ lowLabels xs j L := by
    apply List.mem_flatMap.mpr
    refine ⟨z, key_of_mem xs v j hv, ?_⟩
    change ch ∈ (if L ≤ bs.length then _ else [])
    rw [if_pos hsz]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have hlookup : ch[r-St]? = some v := by
    change ((bs.drop St).take L)[r-St]? = some v
    rw [List.getElem?_take_of_lt hoff, List.getElem?_drop, Nat.add_sub_of_le hst]
    exact rank_roundtrip _ _ hbs
  exact ⟨(lowLabels xs j L).idxOf ch, r-St, rank_bounded hm, hoff,
    by simpa [decodeLow, rank_roundtrip _ _ hm] using hlookup⟩

/-- Equal residues determine an integer uniquely on a short window. -/
theorem residue_unique {a b n q : Nat} (hq : n < q) (ha : a ≤ b+n) (hb : b ≤ a+n)
    (hr : a%q = b%q) : a = b := by
  have ea := Nat.mod_add_div a q
  have eb := Nat.mod_add_div b q
  by_cases hlt : a/q < b/q
  · have h := Nat.mul_le_mul_left q (show a/q+1 ≤ b/q from hlt)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  by_cases hgt : b/q < a/q
  · have h := Nat.mul_le_mul_left q (show b/q+1 ≤ a/q from hgt)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have he : a/q = b/q := by omega
  rw [he] at ea
  omega

private theorem div_width (a b t W : Nat) (hW : 0 < W) (h : a ≤ b + t*W) :
    a/W ≤ b/W+t := by
  have h' : a/W ≤ (b+t*W)/W := (Nat.le_div_iff_mul_le hW).mpr
    (Nat.le_trans (Nat.div_mul_le_self a W) h)
  simpa [Nat.add_mul_div_right _ _ hW] using h'

/-- All values in a single dyadic bucket vary by less than its width. -/
theorem variation (j a b : Nat) (h : bucket j a = bucket j b) : a ≤ b + (2^j-1) := by
  have hw : 0 < 2^j := Nat.pow_pos (by decide)
  have ea := Nat.mod_add_div a (2^j)
  have eb := Nat.mod_add_div b (2^j)
  have ra := Nat.mod_lt a hw
  change a / 2^j = b / 2^j at h
  rw [h] at ea
  omega

/-- If two choices use the same bucket in each low block, their total
contributions differ by at most the sum of the individual bucket spans. -/
theorem low_variation (j : Nat) (pairs : List (Nat × Nat))
    (hh : ∀ p ∈ pairs, bucket j p.1 = bucket j p.2) :
    (pairs.map Prod.fst).sum ≤ (pairs.map Prod.snd).sum + pairs.length*(2^j-1) := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have ha := variation j p.1 p.2 (hh p (by simp))
    have ht := ih (fun p hp => hh p (List.mem_cons_of_mem _ hp))
    simp [Nat.add_mul]; omega

private theorem lookup_unique {xs : List Nat} {p : Nat → Bool} {v : Nat}
    (hv : v ∈ xs) (hp : p v = true) (hu : ∀ a ∈ xs, p a = true → a = v) :
    xs.find? p = some v := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    by_cases ha : p a = true
    · have he := hu a (by simp) ha
      simp [List.find?, ha, he, hp]
    · have ht : v ∈ xs := (List.mem_cons.mp hv).resolve_left (fun he => ha (he ▸ hp))
      have hh := ih ht (fun a h => hu a (List.mem_cons_of_mem _ h))
      simpa [List.find?, ha] using hh

/-- Recover an occupied high bucket from a numerical lower bound `lo`, the
number `t` of low blocks, the residue and the high ordinal. The mock word at
the lower endpoint need not itself occur in the high block. -/
def decodeHigh (xs : List Nat) (j lo t q residue ord : Nat) : Option Nat := do
  let base := bucket j lo
  let z ← ((List.range (t+1)).map (fun i => base+i)).find? (fun k => decide (k%q = residue))
  (atKey xs j z)[ord]?

theorem high_roundtrip (xs : List Nat) (j lo t q v : Nat) (hv : v ∈ xs)
    (hq : t < q) (window1 : lo ≤ v) (window2 : v ≤ lo+t*2^j) :
    ∃ ord, ord < load xs j v ∧
      decodeHigh xs j lo t q (bucket j v%q) ord = some v := by
  let base := bucket j lo
  let z := bucket j v
  have hw : 0 < 2^j := Nat.pow_pos (by decide)
  have hl : base ≤ z := (Nat.le_div_iff_mul_le hw).mpr
    (Nat.le_trans (Nat.div_mul_le_self lo _) window1)
  have hu : z ≤ base+t := div_width v lo t _ hw window2
  let candidates := (List.range (t+1)).map (fun i => base+i)
  have hzc : z ∈ candidates := List.mem_map.mpr
    ⟨z-base, List.mem_range.mpr (by omega), Nat.add_sub_of_le hl⟩
  have found : candidates.find? (fun k => decide (k%q = z%q)) = some z := by
    apply lookup_unique hzc (by simp)
    intro a ha hmod
    obtain ⟨r, hr, he⟩ := List.mem_map.mp ha
    have hr' := List.mem_range.mp hr
    apply residue_unique hq (by omega) (by omega) (of_decide_eq_true hmod)
  have mem : v ∈ atKey xs j z := List.mem_filter.mpr ⟨hv, by simp [z]⟩
  refine ⟨(atKey xs j z).idxOf v, rank_bounded mem, ?_⟩
  change (candidates.find? _ >>= fun k => (atKey xs j k)[(atKey xs j z).idxOf v]?) = some v
  rw [found]
  exact rank_roundtrip _ _ mem

/-- Chosen chunk for the actual word. These are encoder-only operations. -/
def chosenChunk (xs : List Nat) (v j L : Nat) : List Nat :=
  let bs := atKey xs j (bucket j v)
  chunkAt bs L (bs.idxOf v / L)

def lowCode (xs : List Nat) (v j L : Nat) : Nat × Nat :=
  let bs := atKey xs j (bucket j v)
  let r := bs.idxOf v
  ((lowLabels xs j L).idxOf (chosenChunk xs v j L), r - chunkStart bs.length L (r / L))

/-- Lower endpoint of the dyadic bucket containing a materialized chunk. -/
def chunkBase (j : Nat) : List Nat → Nat
  | [] => 0
  | v::_ => bucket j v * 2^j

private theorem chosenChunk_facts (xs : List Nat) (v j L : Nat) (hL : 0 < L) (hv : v ∈ xs)
    (hh : L ≤ load xs j v) :
    let ch := chosenChunk xs v j L
    let code := lowCode xs v j L
    (lowLabels xs j L)[code.1]? = some ch ∧ code.2 < L ∧ ch[code.2]? = some v ∧
    ∀ u ∈ ch, bucket j u = bucket j v := by
  let z := bucket j v
  let bs := atKey xs j z
  have hbs : v ∈ bs := List.mem_filter.mpr ⟨hv, by simp [z]⟩
  let r := bs.idxOf v
  have hr : r < bs.length := rank_bounded hbs
  have hsz : L ≤ bs.length := hh
  let k := r/L
  let St := chunkStart bs.length L k
  have ⟨hk, hs, ht, _⟩ := chunk_covers hL hsz hr
  have hst : St ≤ r := hs
  have hff : r-St < L := by change r - chunkStart bs.length L (r/L) < L; omega
  let ch := chunkAt bs L k
  have chm : ch ∈ lowLabels xs j L := by
    apply List.mem_flatMap.mpr
    refine ⟨z, key_of_mem xs v j hv, ?_⟩
    change ch ∈ (if L ≤ bs.length then _ else [])
    rw [if_pos hsz]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨rank_roundtrip _ _ chm, hff, ?_, ?_⟩
  · change ((bs.drop St).take L)[r-St]? = some v
    rw [List.getElem?_take_of_lt hff, List.getElem?_drop, Nat.add_sub_of_le hst]
    exact rank_roundtrip _ _ hbs
  · intro u hu
    have hin : u ∈ bs := List.mem_of_mem_drop (List.mem_of_mem_take hu)
    exact of_decide_eq_true (List.mem_filter.mp hin).2

theorem low_code_spec (xs : List Nat) (v j L : Nat) (hL : 0 < L) (hv : v ∈ xs)
    (hh : L ≤ load xs j v) :
    let code := lowCode xs v j L
    let ch := chosenChunk xs v j L
    code.1 < (lowLabels xs j L).length ∧ code.2 < L ∧
    (lowLabels xs j L)[code.1]? = some ch ∧ decodeLow xs j L code.1 code.2 = some v ∧
    chunkBase j ch ≤ v ∧ v ≤ chunkBase j ch + (2^j-1) := by
  let code := lowCode xs v j L
  let ch := chosenChunk xs v j L
  obtain ⟨hl, hf, he, ha⟩ := chosenChunk_facts xs v j L hL hv hh
  have hvch : v ∈ ch := List.mem_of_getElem? he
  refine ⟨(List.getElem?_eq_some_iff.mp hl).choose, hf, hl, ?_, ?_⟩
  · simpa [decodeLow, hl] using he
  · obtain ⟨a, rest, has⟩ : ∃ a rest, ch = a::rest := by
      cases hc : ch with
      | nil => simp [hc] at hvch
      | cons a rs => exact ⟨a, rs, rfl⟩
    have hval := ha a (show a ∈ ch by simp [has])
    have hdiv := Nat.div_mul_le_self v (2^j)
    have heq := Nat.mod_add_div v (2^j)
    have hmod := Nat.mod_lt v (Nat.pow_pos (by decide : 0 < 2) (n := j))
    rw [Nat.mul_comm (2^j) (v/2^j)] at heq
    change chunkBase j ch ≤ v ∧ v ≤ chunkBase j ch + (2^j-1)
    rw [has]; simp only [chunkBase]; rw [hval]; unfold bucket; omega

private theorem sum_low_bounds (is : List Nat) (base v : Nat → Nat) (W : Nat)
    (h : ∀ i ∈ is, base i ≤ v i ∧ v i ≤ base i + W) :
    (is.map base).sum ≤ (is.map v).sum ∧ (is.map v).sum ≤ (is.map base).sum + is.length*W := by
  induction is with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, hb⟩ := h a (by simp)
    obtain ⟨hl, hu⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp [Nat.add_mul]; omega

/-- One global finite cover certificate. Its target omits the literally
stored contributions. The high decoder reads only that residual target,
the reduced bucket residue, and the ordinal. The low bases used to compute
the window are determined by the low labels, before the local ordinals are read. -/
theorem block_cover (m L J : Nat) (xs : Nat → List Nat) (v : Nat → Nat)
    (hm : 4 ≤ m) (hL : 1 < L) (hv : ∀ i, i < m → v i ∈ xs i)
    (hlen : ∀ i, i < m → L ≤ (xs i).length) (hnd : ∀ i, i < m → (xs i).Nodup)
    (hbound : ∀ i, i < m → ∀ a ∈ xs i, a < 2^J) :
    (m ≤ 4*(jumpList m xs v L J).length ∧
      ∀ i ∈ jumpList m xs v L J, ∃ lev par side ord,
        lev+1 = crossing (xs i) (v i) L J ∧ par < (parentKeys (xs i) (lev+1) L).length ∧
        side < 2 ∧ ord < L ∧ decodeJump (xs i) lev L par side ord = some (v i)) ∨
    ∃ high j : Nat, ∃ lows : List Nat,
      high < m ∧ (lows.Nodup ∧ high ∉ lows) ∧ lows.length = m/4 ∧
      (∀ i ∈ lows, let code := lowCode (xs i) (v i) j L
        i < m ∧ code.1 < (lowLabels (xs i) j L).length ∧ code.2 < L ∧
        (lowLabels (xs i) j L)[code.1]? = some (chosenChunk (xs i) (v i) j L) ∧
        decodeLow (xs i) j L code.1 code.2 = some (v i)) ∧
      (let bases := (lows.map fun i => chunkBase j (chosenChunk (xs i) (v i) j L)).sum
       let residual := v high + (lows.map v).sum - bases
       let lo := residual - lows.length*(2^j-1)
       ∃ ord < L*L, decodeHigh (xs high) j lo lows.length (m+2)
           (bucket j (v high) % (m+2)) ord = some (v high)) := by
  cases many_or_regular m L J xs v hm hv hlen hbound with
  | inl ha =>
    refine Or.inl ⟨ha, ?_⟩
    intro i hi
    have hh := List.mem_filter.mp hi
    have him := List.mem_range.mp hh.1
    have top : L ≤ load (xs i) J (v i) := by
      rw [top_load _ _ _ (hbound i him _ (hv i him)) (hbound i him)]; exact hlen i him
    exact jump_roundtrip (xs i) (v i) L J (hv i him) (hnd i him) hL top (of_decide_eq_true hh.2)
  | inr hb =>
    obtain ⟨hi, j, lows, him, hnd', hlen', _, hcap, low⟩ := hb
    have hf (i : Nat) (h : i ∈ lows) := low_code_spec (xs i) (v i) j L (by omega)
      (hv i (low i h).1) (low i h).2
    refine Or.inr ⟨hi, j, lows, him, hnd', hlen', ?_, ?_⟩
    · intro i h; have h' := hf i h; exact ⟨(low i h).1, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
    · let base (i : Nat) := chunkBase j (chosenChunk (xs i) (v i) j L)
      have hvals := sum_low_bounds lows base v (2^j-1) (fun i h => (hf i h).2.2.2.2)
      let residual := v hi + (lows.map v).sum - (lows.map base).sum
      let lo := residual - lows.length*(2^j-1)
      have hwin₁ : lo ≤ v hi := by dsimp [lo, residual]; omega
      have hwin₂ : v hi ≤ lo + lows.length*2^j := by
        have hx := Nat.mul_le_mul_left lows.length (Nat.sub_le (2^j) 1)
        dsimp [lo, residual]; omega
      obtain ⟨ord, hord, ht⟩ := high_roundtrip (xs hi) j lo lows.length (m+2) (v hi)
        (hv hi him) (by omega) hwin₁ hwin₂
      exact ⟨ord, Nat.lt_of_lt_of_le hord hcap, ht⟩

/-- Ordinary subset sum with a little-endian binary mask. -/
def subsetValue : List Nat → Nat → Nat
  | [], _ => 0
  | w::ws, m => (if m % 2 = 1 then w else 0) + subsetValue ws (m/2)

def blockValues (ws : List Nat) : List Nat := (List.range (2^ws.length)).map (subsetValue ws)

theorem blockValues_length (ws : List Nat) : (blockValues ws).length = 2^ws.length := by
  simp [blockValues]

theorem subsetValue_le_sum (ws : List Nat) (m : Nat) : subsetValue ws m ≤ ws.sum := by
  induction ws generalizing m with
  | nil => simp [subsetValue]
  | cons w ws ih =>
    have h := ih (m/2)
    simp only [subsetValue, List.sum_cons]
    split <;> omega

theorem mask_mem (ws : List Nat) (m : Nat) (hm : m < 2^ws.length) : subsetValue ws m ∈ blockValues ws :=
  List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩

theorem values_bounded (ws : List Nat) {z : Nat} (hz : z ∈ blockValues ws) :
    z < 2^(ws.sum.log2+1) := by
  obtain ⟨m, _, hm⟩ := List.mem_map.mp hz
  rw [← hm]
  exact Nat.lt_of_le_of_lt (subsetValue_le_sum _ _) Nat.lt_log2_self

/-- On a duplicate-free block, the result is a unique original mask. -/
def recoverMask (ws : List Nat) (v : Nat) := (List.range (2^ws.length)).find? (fun m => decide (subsetValue ws m = v))

private theorem distinct_masks (ws : List Nat) (nd : (blockValues ws).Nodup)
    {a b : Nat} (ha : a < 2^ws.length) (hb : b < 2^ws.length) (hab : a < b) :
    subsetValue ws a ≠ subsetValue ws b := by
  have h₁ : a < (blockValues ws).length := by rwa [blockValues_length]
  have h₂ : b < (blockValues ws).length := by rwa [blockValues_length]
  have hh := List.pairwise_iff_getElem.mp nd a b h₁ h₂ hab
  simpa [blockValues] using hh

theorem recoverMask_exact (ws : List Nat) (m : Nat) (hm : m < 2^ws.length)
    (nd : (blockValues ws).Nodup) : recoverMask ws (subsetValue ws m) = some m := by
  apply lookup_unique (List.mem_range.mpr hm) (by simp)
  intro a ha he
  have hab := List.mem_range.mp ha
  have hh := of_decide_eq_true he
  by_cases h₁ : a < m
  · exact False.elim ((distinct_masks ws nd hab hm h₁) hh)
  by_cases h₂ : m < a
  · exact False.elim ((distinct_masks ws nd hm hab h₂) hh.symm)
  omega

/-- Test all ordered local mask pairs. A result gives an original collision
and failure proves that `block_cover` may use the duplicate-free branch. -/
def duplicateMask (ws : List Nat) : Option (Nat × Nat) :=
  let is := List.range (2^ws.length)
  (is.flatMap (fun a => is.map (fun b => (a,b)))).find? (fun p =>
    decide (p.1 < p.2 ∧ subsetValue ws p.1 = subsetValue ws p.2))

theorem duplicateMask_some (ws : List Nat) {p : Nat × Nat} (h : duplicateMask ws = some p) :
    p.1 < p.2 ∧ p.2 < 2^ws.length ∧ subsetValue ws p.1 = subsetValue ws p.2 := by
  unfold duplicateMask at h
  have hfilter := List.find?_some h
  have ⟨hlt, he⟩ := of_decide_eq_true hfilter
  have hm := List.mem_of_find?_eq_some h
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨b, hb, hpair⟩ := List.mem_map.mp ha
  obtain rfl := hpair
  exact ⟨hlt, List.mem_range.mp hb, he⟩

theorem duplicateMask_none (ws : List Nat) (hne : duplicateMask ws = none) : (blockValues ws).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i k hi hk hik hsame
  have him : i < 2^ws.length := by rwa [blockValues_length] at hi
  have hkm : k < 2^ws.length := by rwa [blockValues_length] at hk
  have he : subsetValue ws i = subsetValue ws k := by simpa [blockValues] using hsame
  have hp : (i,k) ∈ ((List.range (2^ws.length)).flatMap (fun a =>
      (List.range (2^ws.length)).map (fun b => (a, b)))) := List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr him, List.mem_map.mpr ⟨k, List.mem_range.mpr hkm, rfl⟩⟩
  have hn := List.find?_eq_none.mp hne (i,k) hp
  simp [hik, he] at hn

private theorem sum_ge_mem {z : Nat} (xs : List Nat) (h : z ∈ xs) : z ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rhe | rh
    · subst a; simp
    · have := ih rh; simp; omega

/-- The largest dyadic exponent that will be needed is bounded by the binary
length of the total block weight. It is calculated from the given blocks. -/
def topLevel (m : Nat) (ws : Nat → List Nat) : Nat :=
  ((List.range m).map (fun i => (ws i).sum)).sum.log2+1

/-- The full finite combinatorial result for actual input weights and masks.
Each ordinary or jump outcome recovers the original masks. An internal
numerical duplicate instead returns two distinct masks of one block. -/
theorem mask_cover (m L : Nat) (ws : Nat → List Nat) (mask : Nat → Nat)
    (hm : 4 ≤ m) (hL : 1 < L) (hsize : ∀ i, i < m → L ≤ 2^(ws i).length)
    (valid : ∀ i, i < m → mask i < 2^(ws i).length) :
    let xs := fun i => blockValues (ws i)
    let v := fun i => subsetValue (ws i) (mask i)
    let J := topLevel m ws
    (∃ i < m, ∃ p, duplicateMask (ws i) = some p ∧ p.1 < p.2 ∧ p.2 < 2^(ws i).length ∧
      subsetValue (ws i) p.1 = subsetValue (ws i) p.2) ∨
    (m ≤ 4*(jumpList m xs v L J).length ∧ ∀ i ∈ jumpList m xs v L J,
      ∃ lev par side ord, lev+1 = crossing (xs i) (v i) L J ∧
        par < (parentKeys (xs i) (lev+1) L).length ∧ side < 2 ∧ ord < L ∧
        (decodeJump (xs i) lev L par side ord >>= recoverMask (ws i)) = some (mask i)) ∨
    (∃ high j : Nat, ∃ lows : List Nat,
      high < m ∧ (lows.Nodup ∧ high ∉ lows) ∧ lows.length = m/4 ∧
      (∀ i ∈ lows, let code := lowCode (xs i) (v i) j L
        code.1 < (lowLabels (xs i) j L).length ∧ code.2 < L ∧
        (lowLabels (xs i) j L)[code.1]? = some (chosenChunk (xs i) (v i) j L) ∧
        (decodeLow (xs i) j L code.1 code.2 >>= recoverMask (ws i)) = some (mask i)) ∧
      (let bases := (lows.map fun i => chunkBase j (chosenChunk (xs i) (v i) j L)).sum
       let residual := v high + (lows.map v).sum - bases
       let lo := residual - lows.length*(2^j-1)
       ∃ ord < L*L, (decodeHigh (xs high) j lo lows.length (m+2)
           (bucket j (v high) % (m+2)) ord >>= recoverMask (ws high)) = some (mask high))) := by
  let xs := fun i => blockValues (ws i)
  let v := fun i => subsetValue (ws i) (mask i)
  let J := topLevel m ws
  generalize hbad : (List.range m).find? (fun i => (duplicateMask (ws i)).isSome) = bad
  cases bad with
  | some i =>
    have him := List.mem_range.mp (List.mem_of_find?_eq_some hbad)
    have hsome := List.find?_some hbad
    cases hp : duplicateMask (ws i) with
    | none => simp [hp] at hsome
    | some p => exact Or.inl ⟨i, him, p, hp, duplicateMask_some _ hp⟩
  | none =>
    have hnd (i : Nat) (hi : i < m) : (xs i).Nodup := by
      have hf := List.find?_eq_none.mp hbad i (List.mem_range.mpr hi)
      apply duplicateMask_none
      cases hp : duplicateMask (ws i) <;> simp_all
    have hv (i : Nat) (hi : i < m) : v i ∈ xs i := mask_mem _ _ (valid i hi)
    have hs (i : Nat) (hi : i < m) : L ≤ (xs i).length := by
      simpa [xs, blockValues_length] using hsize i hi
    have hbound (i : Nat) (hi : i < m) (z : Nat) (hz : z ∈ xs i) : z < 2^J := by
      obtain ⟨u, _, he⟩ := List.mem_map.mp hz
      have hh := sum_ge_mem ((List.range m).map (fun i => (ws i).sum))
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      rw [← he]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (subsetValue_le_sum _ _) hh) Nat.lt_log2_self
    have recover (i : Nat) (hi : i < m) := recoverMask_exact (ws i) (mask i) (valid i hi) (hnd i hi)
    right
    rcases block_cover m L J xs v hm hL hv hs hnd hbound with ⟨hnum, hjump⟩ | hreg
    · refine Or.inl ⟨hnum, ?_⟩
      intro i hi
      have him := List.mem_range.mp (List.mem_filter.mp hi).1
      obtain ⟨lev, par, side, ord, hcross, hp, hside, hord, hd⟩ := hjump i hi
      exact ⟨lev, par, side, ord, hcross, hp, hside, hord, by rw [hd]; exact recover i him⟩
    · obtain ⟨h, j, lows, him, hls, hlen, hlows, hhigh⟩ := hreg
      refine Or.inr ⟨h, j, lows, him, hls, hlen, ?_, ?_⟩
      · intro i hi
        obtain ⟨hir, hb₁, hb₂, hl, hw⟩ := hlows i hi
        refine ⟨hb₁, hb₂, hl, ?_⟩
        rw [hw]
        exact recover i hir
      · obtain ⟨ord, ho, hh⟩ := hhigh
        exact ⟨ord, ho, by rw [hh]; exact recover h him⟩

end PESSProof.Dyadic
