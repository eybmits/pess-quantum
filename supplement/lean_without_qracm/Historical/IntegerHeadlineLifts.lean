import Historical.IntegerHeadlineRecovery

/-! A prefix can be reduced weight by weight before the measured-residue
lookup. This preserves the residue on every original mask, and bounds the
actual number of integer targets passed to the dictionary. -/
namespace PESS.IntegerHeadlineLifts

open PivotAccess PESSProof.Integer IntegerHeadlineRecovery

def reduce (q : ℕ) (ws : List ℕ) : List ℕ :=
  ws.map (fun w => w % q)

private theorem excess_transport {q m n : ℕ} [NeZero q] (len : m = n) (a : Fin m → ZMod q)
    (b : Fin n → ZMod q) (same : ∀ i, a i = b (i.cast len)) :
    PaperSimpleSampler.binaryExcess a = PaperSimpleSampler.binaryExcess b := by
  subst n
  exact congrArg _ (funext same)

/-- The low/high excess test used to analyze the sampler is preserved by
preprocessing, including the identification of the two binary cubes. -/
theorem normalized_excess (q : ℕ) [NeZero q] (ws os : List ℕ) :
    PaperSimpleSampler.binaryExcess (residueWeights (q:=q) (reduce q ws ++ reduce q os)) =
      PaperSimpleSampler.binaryExcess (residueWeights (q:=q) (ws++os)) := by
  change PaperSimpleSampler.binaryExcess (residueWeights (q:=q) (ws.map _ ++ os.map _)) = _
  rw [← List.map_append]
  apply excess_transport (by simp)
  intro i
  change (((ws++os).map (fun w => w % q))[i.val] : ZMod q) =
    ((ws++os)[i.val]'(by simpa only [List.length_map] using i.isLt) : ZMod q)
  simp only [List.getElem_map,ZMod.natCast_mod]

theorem selected_residue (q : ℕ) (ws : List ℕ) (bs : List Bool) :
    Nat.ModEq q (selectedSum (reduce q ws) bs) (selectedSum ws bs) := by
  induction ws generalizing bs with
  | nil => rfl
  | cons w ws ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false => simpa [reduce,selectedSum] using ih bs
      | true => simpa [reduce,selectedSum] using (Nat.mod_modEq w q).add (ih bs)

theorem mask_residue (q : ℕ) (ws os : List ℕ) (x : MaskPair) :
    residue q (fullKey (reduce q ws) (reduce q os) x) = residue q (fullKey ws os x) := by
  rw [intKey,intKey]
  have h : natKey (reduce q ws) (reduce q os) x % q = natKey ws os x % q :=
    (selected_residue q ws x.1).add (selected_residue q os x.2)
  simpa only [residue, ← Int.natCast_mod] using congrArg (fun v : ℕ => (v:ℤ)) h

theorem original_pair (q : ℕ) (ws os : List ℕ) (xy : MaskPair × MaskPair) :
    validPair (reduce q ws) (reduce q os) (residue q) xy ↔
    validPair ws os (residue q) xy := by
  unfold validPair
  rw [mask_residue,mask_residue]
  simp only [reduce,List.length_map]

theorem lift_count (q r : ℕ) (hq : 0 < q) (ws os : List ℕ) :
    (lifts q r (((reduce q ws).sum+(reduce q os).sum)/q)).length ≤
      ws.length + os.length + 1 := by
  have hr (ls : List ℕ) : ∀ w ∈ reduce q ls, w < q := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    exact Nat.mod_lt _ hq
  have h := lift_length (reduce q ws) (reduce q os) q r hq
    (fun v hv => (List.mem_append.mp hv).elim (hr ws v) (hr os v))
  simpa only [reduce,List.length_map] using h

/-- On the reduced prefix, the duplicate check for the actual lookup uses
at most one mask comparison per candidate across the polynomially many lifts. -/
theorem measured_scan_work {p m : ℕ} [NeZero m] (F : Family p m)
    (q r : ℕ) (hq : 0 < q) (ws os : List ℕ) (t cap : ℕ) :
    let us := reduce q ws
    let vs := reduce q os
    let targets := lifts q r ((us.sum+vs.sum)/q)
    (scan (candidates F us vs t cap targets)).2 ≤
      (ws.length + os.length + 1) * (t*cap) := by
  have h := (measured_lifts F (reduce q ws) (reduce q os) t cap
    (((reduce q ws).sum+(reduce q os).sum)/q) q r).2
  have hc := lift_count q r hq ws os
  simp only [lifts,List.length_map,List.length_range] at hc
  exact h.trans (Nat.mul_le_mul_right _ hc)

end PESS.IntegerHeadlineLifts
