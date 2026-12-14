import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTensor
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessModal

/-! Apply the degree caps before embedding a field or rotating its vector components. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessResidual

open RangeCertificate WitnessFields WitnessReplay WitnessTensor

def cutAxis (n : ℕ) (a : Axis) : Axis :=
  ⟨a.exponent, fun i => if i < n then a.numerator i else 0⟩

@[simp] theorem cutAxis_value {n i : ℕ} (a : Axis) :
    (cutAxis n a).value i = if i < n then a.value i else 0 := by
  by_cases hi : i < n <;> simp [cutAxis, Axis.value, hi]

def cutTerms (k : ℕ) (T : Terms Axis) : Terms Axis := fun c b =>
  (T c b).map fun t => ⟨t.scale, cutAxis (xLength k b) t.x, cutAxis (yLength k b) t.y⟩

theorem at_cutTerms (k : ℕ) (T : Terms Axis) (c : RectangularSweep.Cell) (b : Bool) (i j : ℕ) :
    atSlot id (cutTerms k T c b) i j =
      if i < xLength k b ∧ j < yLength k b then atSlot id (T c b) i j else 0 := by
  by_cases hx : i < xLength k b <;> by_cases hy : j < yLength k b <;>
    simp [cutTerms, atSlot, List.map_map, Function.comp_def, hx, hy]

private theorem pad_left {k r : ℕ} (h : k ≤ r) (T : Terms Axis) (c : RectangularSweep.Cell)
    (i : Fin (r+2)) (j : Fin (r+1)) :
    pad h (coeff id T) (c, .inl (i,j)) = atSlot id (cutTerms k T c false) i j := by
  rw [at_cutTerms]
  change _ = if i.val < k+2 ∧ j.val < k+1 then _ else _
  split
  · rename_i hh
    have eq : raiseEmbedding h (c, .inl (⟨i,hh.1⟩,⟨j,hh.2⟩)) = (c, .inl (i,j)) := rfl
    rw [← eq, pad, scatter_at]
    rfl
  · rename_i hh
    apply scatter_outside
    rintro ⟨⟨d,⟨a,b⟩ | ⟨a,b⟩⟩, hd⟩
    · simp [raiseEmbedding, raiseSlot, Fin.ext_iff] at hd
      exact hh ⟨hd.2.1 ▸ a.isLt, hd.2.2 ▸ b.isLt⟩
    · simp [raiseEmbedding, raiseSlot] at hd

private theorem pad_right {k r : ℕ} (h : k ≤ r) (T : Terms Axis) (c : RectangularSweep.Cell)
    (i : Fin (r+1)) (j : Fin (r+2)) :
    pad h (coeff id T) (c, .inr (i,j)) = atSlot id (cutTerms k T c true) i j := by
  rw [at_cutTerms]
  change _ = if i.val < k+1 ∧ j.val < k+2 then _ else _
  split
  · rename_i hh
    have eq : raiseEmbedding h (c, .inr (⟨i,hh.1⟩,⟨j,hh.2⟩)) = (c, .inr (i,j)) := rfl
    rw [← eq, pad, scatter_at]
    rfl
  · rename_i hh
    apply scatter_outside
    rintro ⟨⟨d,⟨a,b⟩ | ⟨a,b⟩⟩, hd⟩
    · simp [raiseEmbedding, raiseSlot] at hd
    · simp [raiseEmbedding, raiseSlot, Fin.ext_iff] at hd
      exact hh ⟨hd.2.1 ▸ a.isLt, hd.2.2 ▸ b.isLt⟩

theorem coeff_cutTerms {k r : ℕ} (h : k ≤ r) (T : Terms Axis) :
    coeff (k := r) id (cutTerms k T) = pad h (coeff id T) := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩
  · exact (pad_left h T c i j).symm
  · exact (pad_right h T c i j).symm

theorem coeff_crop {k r : ℕ} (h : k ≤ r) (T : Terms Axis) :
    coeff (k := k) id T = crop h (coeff id T) := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩ <;> rfl

def turnTerms (k : ℕ) (T : Terms Axis) : Terms Axis :=
  fun c b => if b then cutTerms k T c false else (cutTerms k T c true).map
    (fun t => { t with scale := -t.scale })

theorem coeff_turnTerms {k : ℕ} (T : Terms Axis) :
    coeff (k := k+1) id (turnTerms k T) = turned (coeff id T) := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩
  · change atSlot id ((cutTerms k T c true).map (fun t => { t with scale := -t.scale })) i j = _
    have hneg : atSlot id ((cutTerms k T c true).map (fun t => { t with scale := -t.scale })) i j =
        -atSlot id (cutTerms k T c true) i j := by
      generalize (cutTerms k T c true) = ts
      induction ts with
      | nil => simp [atSlot]
      | cons t ts ih =>
        simp [atSlot, List.map_map, Function.comp_def, neg_mul] at ih ⊢
        rw [ih]
        ring
    rw [hneg, at_cutTerms]
    simp only [xLength, yLength, ↓reduceIte, j.isLt, and_true]
    by_cases hi : i.val < k+1
    · have eq : turnSlot k (c, .inr (⟨i,hi⟩,j)) = (c,.inl (i,j)) := rfl
      rw [← eq, turned, scatter_at, if_pos hi]
      simp [coeff, turnSign]
    · rw [if_neg hi, neg_zero]
      symm
      apply scatter_outside
      rintro ⟨⟨d,⟨a,b⟩ | ⟨a,b⟩⟩, hd⟩
      · simp [turnSlot] at hd
      · simp [turnSlot, Fin.ext_iff] at hd
        exact hi (hd.2.1 ▸ a.isLt)
  · change atSlot id (cutTerms k T c false) i j = _
    rw [at_cutTerms]
    simp only [xLength, yLength, Bool.false_eq_true, ↓reduceIte, i.isLt, true_and]
    by_cases hj : j.val < k+1
    · have eq : turnSlot k (c, .inl (i,⟨j,hj⟩)) = (c,.inr (i,j)) := rfl
      rw [← eq, turned, scatter_at, if_pos hj]
      simp [coeff, turnSign]
    · rw [if_neg hj]
      symm
      apply scatter_outside
      rintro ⟨⟨d,⟨a,b⟩ | ⟨a,b⟩⟩, hd⟩
      · simp [turnSlot, Fin.ext_iff] at hd
        exact hj (hd.2.2 ▸ b.isLt)
      · simp [turnSlot] at hd

def upperTerms (trial stream : Terms Axis) : Terms Axis :=
  addTerms (cutTerms 320 trial) (scaleTerms (-1) stream)

def projectedTerms (trial stream : Terms Axis) : Terms Axis :=
  addTerms (scaleTerms (1-(11393/50000:ℚ)) trial) (scaleTerms (-1) stream)

def mismatchTerms (trial stream gradient : Terms Axis) : Terms Axis :=
  addTerms (addTerms (cutTerms 320 trial) (scaleTerms (-1) (cutTerms 1444 stream)))
    (scaleTerms (-1) (turnTerms 1600 gradient))

theorem upperTerms_coeff (x s : Terms Axis) :
    coeff (k := 1444) id (upperTerms x s) = upperResidual (coeff id x) (coeff id s) := by
  rw [upperTerms, coeff_add, coeff_scale, coeff_cutTerms (show 320 ≤ 1444 by decide)]
  simp only [upperResidual, neg_one_smul, sub_eq_add_neg]

theorem projectedTerms_coeff (x s : Terms Axis) :
    coeff (k := 320) id (projectedTerms x s) = croppedResidual (coeff id x) (coeff id s) := by
  rw [projectedTerms, coeff_add, coeff_scale, coeff_scale, coeff_crop (show 320 ≤ 1444 by decide) s]
  simp only [croppedResidual, neg_one_smul, sub_eq_add_neg]

theorem mismatchTerms_coeff (x s g : Terms Axis) :
    coeff (k := 1601) id (mismatchTerms x s g) = conformingMismatch (coeff id x) (coeff id s) (coeff id g) := by
  rw [mismatchTerms, coeff_add, coeff_add, coeff_scale, coeff_scale,
    coeff_cutTerms (show 320 ≤ 1601 by decide), coeff_cutTerms (show 1444 ≤ 1601 by decide), coeff_turnTerms]
  simp only [conformingMismatch, neg_one_smul, sub_eq_add_neg]

theorem ledger_eq (x s g : Terms Axis) :
    replayLedger (coeff id x) (coeff id s) (coeff id g) =
      ⟨roundedEnergy (coeff (k := 320) id x),
       roundedEnergy (coeff (k := 1444) id (upperTerms x s)),
       roundedEnergy (coeff (k := 320) id (projectedTerms x s)),
       roundedEnergy (coeff (k := 1601) id (mismatchTerms x s g))⟩ := by
  rw [upperTerms_coeff, projectedTerms_coeff, mismatchTerms_coeff]
  rfl

private def scaleAgree (n : ℕ) (a b : Axis) (r s : ℚ) : Bool :=
  WitnessModal.axesAgree (WitnessModal.Axis.timesDyadic a (r.num * s.den) 0)
    (WitnessModal.Axis.timesDyadic b (s.num * r.den) 0) n

private theorem value_of_scaleAgree {n : ℕ} {a b : Axis} {r s : ℚ} (h : scaleAgree n a b r s = true)
    (i : ℕ) (hi : i < n) : r * a.value i = s * b.value i := by
  have eq := WitnessModal.value_eq_of_axesAgree h i hi
  simp only [WitnessModal.value_timesDyadic, dyadic, pow_zero, div_one, Int.cast_mul, Int.cast_natCast] at eq
  rw [← r.num_div_den, ← s.num_div_den]
  field_simp
  linear_combination eq

/-- Compare factors on the actual caps, allowing an exact redistribution of scale
between the two axes. -/
def termAgree (nx ny : ℕ) (ratio : ℚ) (a b : Term Axis) : Bool :=
  scaleAgree nx a.x b.x a.scale (ratio*b.scale) && scaleAgree ny a.y b.y ratio 1

private def orderedAgree (nx ny : ℕ) (ts : List (Term Axis)) : List (Term Axis) → List ℚ → Bool :=
  ts.rec (fun us rs => us.isEmpty && rs.isEmpty) (fun t _ next us rs => match us, rs with
    | u::us, r::rs => termAgree nx ny r t u && next us rs
    | _, _ => false)

private theorem atSlot_of_orderedAgree {nx ny : ℕ} {ts us : List (Term Axis)} {rs : List ℚ}
    (h : orderedAgree nx ny ts us rs = true) (i j : ℕ) (hi : i < nx) (hj : j < ny) :
    atSlot id ts i j = atSlot id us i j := by
  induction ts generalizing us rs with
  | nil => cases us <;> simp_all [orderedAgree, atSlot]
  | cons t ts ih =>
    cases us with
    | nil => cases rs <;> simp [orderedAgree] at h
    | cons u us =>
      cases rs with
      | nil => simp [orderedAgree] at h
      | cons r rs =>
        change (termAgree nx ny r t u && orderedAgree nx ny ts us rs) = true at h
        simp only [termAgree, Bool.and_eq_true] at h
        obtain ⟨⟨hx, hy⟩, htail⟩ := h
        have he : t.scale*t.x.value i = r*(u.scale*u.x.value i) := by
          simpa only [mul_assoc] using value_of_scaleAgree hx i hi
        have hd : r*t.y.value j = u.y.value j := by
          simpa only [one_mul] using value_of_scaleAgree hy j hj
        change t.scale*t.x.value i*t.y.value j + atSlot id ts i j =
           u.scale*u.x.value i*u.y.value j + atSlot id us i j
        rw [he, ← hd, ih htail]
        ring

private def zeroTerm (nx ny : ℕ) (t : Term Axis) : Bool :=
  (t.scale == 0) || WitnessDigits.all (fun i => t.x.numerator i == 0) nx ||
    WitnessDigits.all (fun j => t.y.numerator j == 0) ny

private theorem sum_of_zeroTerms {nx ny : ℕ} {T : List (Term Axis)} (h : T.all (zeroTerm nx ny) = true)
    (i j : ℕ) (hi : i < nx) (hj : j < ny) : atSlot id T i j = 0 := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    change t.scale*t.x.value i*t.y.value j + atSlot id ts i j = 0
    rw [ih h.2, add_zero]
    have H := h.1
    simp only [zeroTerm, Bool.or_eq_true, beq_iff_eq, WitnessDigits.all_iff] at H
    rcases H with (h|h)|h
    · simp [h]
    · simp [Axis.value, h i hi]
    · simp [Axis.value, h j hj]

private def defaultTerm : Term Axis := ⟨0, ⟨0, fun _ => 0⟩, ⟨0, fun _ => 0⟩⟩

private def selectTerms (T : List (Term Axis)) (indices : List ℕ) : List (Term Axis) :=
  indices.map fun i => T[i]?.getD defaultTerm

private theorem select_range (T : List (Term Axis)) : selectTerms T (List.range T.length) = T := by
  apply List.ext_getElem
  · simp [selectTerms]
  · intro i hi hj
    simp [selectTerms, List.getElem?_eq_getElem hj]

/-- An optimized block can reorder its products and discard provably zero products.
Every source position must appear exactly once. -/
structure BlockPlan where
  kept : List ℕ
  dropped : List ℕ
  ratios : List ℚ

def blockAgree (nx ny : ℕ) (T U : List (Term Axis)) (p : BlockPlan) : Bool :=
  decide (List.Perm (p.kept++p.dropped) (List.range T.length)) &&
  (selectTerms T p.dropped).all (zeroTerm nx ny) &&
  orderedAgree nx ny (selectTerms T p.kept) U p.ratios

theorem atSlot_of_blockAgree {nx ny : ℕ} {ts us : List (Term Axis)} {p : BlockPlan}
    (h : blockAgree nx ny ts us p = true) (i j : ℕ) (hi : i < nx) (hj : j < ny) :
    atSlot id ts i j = atSlot id us i j := by
  simp only [blockAgree, Bool.and_eq_true, decide_eq_true_eq] at h
  have perm : List.Perm (selectTerms ts (p.kept ++ p.dropped)) ts := by
    have hp : List.Perm (selectTerms ts (p.kept ++ p.dropped)) (selectTerms ts (List.range ts.length)) :=
      h.1.1.map _
    simpa only [select_range] using hp
  have eq : atSlot id (selectTerms ts (p.kept ++ p.dropped)) i j = atSlot id ts i j :=
    (perm.map _).sum_eq
  rw [← eq]
  rw [show selectTerms ts (p.kept ++ p.dropped) = selectTerms ts p.kept ++ selectTerms ts p.dropped by
    simp [selectTerms]]
  have split : ∀ A B : List (Term Axis), atSlot id (A++B) i j = atSlot id A i j + atSlot id B i j := by
    intro A B
    simp [atSlot]
  rw [split, sum_of_zeroTerms h.1.2 i j hi hj, add_zero, atSlot_of_orderedAgree h.2 i j hi hj]

theorem coeff_of_blockAgree (k : ℕ) (T U : Terms Axis) (p : RectangularSweep.Cell → Bool → BlockPlan)
    (h : ∀ c b, blockAgree (xLength k b) (yLength k b) (T c b) (U c b) (p c b) = true) :
    coeff (k := k) id T = coeff id U := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩
  · exact atSlot_of_blockAgree (h c false) i j i.isLt j.isLt
  · exact atSlot_of_blockAgree (h c true) i j i.isLt j.isLt

/-- Integer axes in the official row export have exactly the same exponent.
The cap includes any zero extension of the stored numerator vector. -/
private def directAxis (n : ℕ) (a b : Axis) : Bool :=
  (a.exponent == b.exponent) && WitnessDigits.all (fun i => a.numerator i == b.numerator i) n

private def termAt (ts : List (Term Axis)) (i : ℕ) : Term Axis := ts[i]?.getD defaultTerm

/-- Compare one official row with its literal energy row, before summing any products. -/
def rowAgree (nx ny : ℕ) (ts us : List (Term Axis)) (i : ℕ) : Bool :=
  let t := termAt ts i
  let u := termAt us i
  (t.scale == u.scale) && directAxis nx t.x u.x && directAxis ny t.y u.y

/-- A finite interval checked in one kernel reduction. -/
def rowsFrom (p : ℕ → Bool) (start count : ℕ) : Bool :=
  WitnessDigits.all (fun i => p (start + i)) count

theorem rowsFrom_join (p : ℕ → Bool) (start a b : ℕ)
    (hl : rowsFrom p start a = true) (hr : rowsFrom p (start + a) b = true) :
    rowsFrom p start (a + b) = true := by
  simp only [rowsFrom, WitnessDigits.all_iff] at *
  intro i hi
  by_cases h : i < a
  · exact hl i h
  · have he : (start + a) + (i - a) = start + i := by omega
    simpa only [he] using hr (i - a) (by omega)

private theorem directAxis_value {n i : ℕ} {a b : Axis} (h : directAxis n a b = true)
    (hi : i < n) : a.value i = b.value i := by
  simp only [directAxis, Bool.and_eq_true, beq_iff_eq, WitnessDigits.all_iff] at h
  simp only [Axis.value, h.1, h.2 i hi]

/-- Both length equations prevent a shorter table from passing through zero extension. -/
theorem atSlot_of_rows (nx ny n : ℕ) (ts us : List (Term Axis))
    (ht : ts.length = n) (hu : us.length = n) (h : rowsFrom (rowAgree nx ny ts us) 0 n = true)
    (i j : ℕ) (hi : i < nx) (hj : j < ny) : atSlot id ts i j = atSlot id us i j := by
  have he (p : ℕ) (hp : p < n) :
      (termAt ts p).scale * (termAt ts p).x.value i * (termAt ts p).y.value j =
      (termAt us p).scale * (termAt us p).x.value i * (termAt us p).y.value j := by
    have agree := (WitnessDigits.all_iff ..).mp h p hp
    simp only [Nat.zero_add, rowAgree, Bool.and_eq_true, beq_iff_eq] at agree
    rw [agree.1.1, directAxis_value agree.1.2 hi, directAxis_value agree.2 hj]
  calc
    atSlot id ts i j = atSlot id (selectTerms ts (List.range n)) i j := by rw [← ht, select_range]
    _ = atSlot id (selectTerms us (List.range n)) i j := by
      unfold atSlot
      apply congrArg List.sum
      simp only [selectTerms, List.map_map]
      exact List.map_congr_left fun p hp => he p (List.mem_range.mp hp)
    _ = atSlot id us i j := by rw [← hu, select_range]

/-- Combine independently admitted physical blocks from either alignment route. -/
theorem coeff_of_atSlot (k : ℕ) (T U : Terms Axis)
    (h : ∀ c b i j, i < xLength k b → j < yLength k b →
      atSlot id (T c b) i j = atSlot id (U c b) i j) :
    coeff (k := k) id T = coeff id U := by
  funext s
  rcases s with ⟨c, ⟨i, j⟩ | ⟨i, j⟩⟩
  · exact h c false i j i.isLt j.isLt
  · exact h c true i j i.isLt j.isLt

/-- A retained row uses its proposed scale redistribution and original source index. -/
def keptRow (nx ny : ℕ) (ts us : List (Term Axis)) (p : BlockPlan) (j : ℕ) : Bool :=
  termAgree nx ny (p.ratios[j]?.getD 1) (termAt (selectTerms ts p.kept) j) (termAt us j)

/-- An omitted row must vanish throughout the same physical caps. -/
def droppedRow (nx ny : ℕ) (ts : List (Term Axis)) (p : BlockPlan) (j : ℕ) : Bool :=
  zeroTerm nx ny (termAt (selectTerms ts p.dropped) j)

private theorem ordered_of_each {nx ny : ℕ} (ts us : List (Term Axis)) (rs : List ℚ)
    (hu : ts.length = us.length) (hr : ts.length = rs.length)
    (h : ∀ i < ts.length, termAgree nx ny (rs[i]?.getD 1) (termAt ts i) (termAt us i) = true) :
    orderedAgree nx ny ts us rs = true := by
  induction ts generalizing us rs with
  | nil => cases us <;> cases rs <;> simp_all [orderedAgree]
  | cons t ts ih =>
    cases us with
    | nil => simp at hu
    | cons u us =>
      cases rs with
      | nil => simp at hr
      | cons r rs =>
        change (termAgree nx ny r t u && orderedAgree nx ny ts us rs) = true
        rw [Bool.and_eq_true]
        refine ⟨h 0 (by simp), ih _ _ (by simpa using hu) (by simpa using hr) ?_⟩
        exact fun i hi => h (i+1) (by simpa)

private theorem all_of_each {α : Type} (ts : List α) (v : α) (f : α → Bool)
    (h : ∀ i < ts.length, f (ts[i]?.getD v) = true) : ts.all f = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨h 0 (by simp), ih fun i hi => h (i+1) (by simpa)⟩

/-- Preserve scale redistribution, permutations, and zero deletions when proofs are
split across kernel reductions. Only the index permutation and lengths remain global. -/
theorem blockAgree_of_rows (nx ny : ℕ) (ts us : List (Term Axis)) (p : BlockPlan)
    (perm : (p.kept ++ p.dropped).Perm (List.range ts.length))
    (hu : p.kept.length = us.length) (hr : p.kept.length = p.ratios.length)
    (kept : rowsFrom (keptRow nx ny ts us p) 0 p.kept.length = true)
    (dropped : rowsFrom (droppedRow nx ny ts p) 0 p.dropped.length = true) :
    blockAgree nx ny ts us p = true := by
  simp only [rowsFrom, WitnessDigits.all_iff, Nat.zero_add, keptRow, droppedRow] at kept dropped
  simp only [blockAgree, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨perm, all_of_each _ defaultTerm _ ?_⟩, ordered_of_each _ _ _ ?_ ?_ ?_⟩
  · exact fun i hi => dropped i (by simpa [selectTerms] using hi)
  · simpa [selectTerms] using hu
  · simpa [selectTerms] using hr
  · exact fun i hi => kept i (by simpa [selectTerms] using hi)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessResidual
