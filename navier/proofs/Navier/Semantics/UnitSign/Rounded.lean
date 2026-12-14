import Navier.Semantics.UnitSign.Rounded.Split

/-! Rounded fixed-point verifier: soundness against the exact leaf test, the error per level,
strictness after one exact split, and completeness at an explicit precision.

Model (`Rounded`): a root vector `β : Fin (N + 1) → ℤ` at scale `P` with
`β j ≤ 2^P * restricted N p 0 1 j`; children by floor de Casteljau (`Rounded.left`,
`Rounded.right`, entries `⌊(x + y) / 2⌋`); the vector of the dyadic cell `(D, a)` is
`Rounded.cell β D a`; a cell is accepted when every entry is positive (`Rounded.Accepts`).
How the root is produced is outside the model; `Rounded.floorRoot` is one admissible choice,
with error below one unit, from integer power coefficients.

Errors are in units of `2^(-P)`. A root error below `e` gives an error below `e + N D / 2`
at depth `D`: a child entry passes through at most `N` halvings, each losing at most half a
unit, and averaging does not increase the error. Completeness needs the error below the
strict margin `2^(-N) δ` that one exact split of a weakly passing leaf guarantees. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Rounded

set_option autoImplicit false

/-- Exact de Casteljau: the unrounded child recurrences compute `restricted` on both
halves. -/
theorem restricted_halves {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width : ℝ) :
    BernsteinSubdivision.first (restricted N p low width) = restricted N p low (width / 2) ∧
      BernsteinSubdivision.second (restricted N p low width) =
        restricted N p (low + width / 2) (width / 2) :=
  ⟨restricted_first_half hN low width, restricted_second_half hN low width⟩

/-- Soundness invariant and error bound on a leaf inside `[0, 1]`: the rounded vector stays a
lower bound, and a root error strictly below `e` stays strictly below `e + N * depth / 2`
(at most `N / 2` units per level). -/
theorem rounded_error {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {β : Fin (N + 1) → ℤ}
    {e : ℝ} (hlow : ∀ j, (β j : ℝ) ≤ 2 ^ P * restricted N p 0 1 j)
    (herr : ∀ j, 2 ^ P * restricted N p 0 1 j - β j < e) (l : Leaf)
    (hl : l.index < 2 ^ l.depth) (j : Fin (N + 1)) :
    (cell β l.depth l.index j : ℝ) ≤ 2 ^ P * restricted N p l.low l.width j ∧
      2 ^ P * restricted N p l.low l.width j - cell β l.depth l.index j <
        e + N * l.depth / 2 :=
  ⟨cell_lower hN hlow l.depth l.index hl j, cell_error hN herr l.depth l.index hl j⟩

/-- An accepted cell has all exact coefficients positive. -/
theorem rounded_accepts_pos {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {β : Fin (N + 1) → ℤ}
    (hlow : ∀ j, (β j : ℝ) ≤ 2 ^ P * restricted N p 0 1 j) {l : Leaf}
    (hl : l.index < 2 ^ l.depth) (hacc : Accepts (cell β l.depth l.index)) (j : Fin (N + 1)) :
    0 < restricted N p l.low l.width j := by
  have h1 := cell_lower hN hlow l.depth l.index hl j
  have h2 : (0 : ℝ) < cell β l.depth l.index j := by exact_mod_cast hacc j
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) hp.le

/-- An accepted cell passes the exact leaf test. -/
theorem rounded_leafPositive {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    {β : Fin (N + 1) → ℤ} (hlow : ∀ j, (β j : ℝ) ≤ 2 ^ P * restricted N p 0 1 j) {l : Leaf}
    (hl : l.index < 2 ^ l.depth) (hacc : Accepts (cell β l.depth l.index)) :
    LeafPositive N p l :=
  ⟨fun j => (rounded_accepts_pos hN hlow hl hacc j).le, rounded_accepts_pos hN hlow hl hacc 0,
    rounded_accepts_pos hN hlow hl hacc (Fin.last N)⟩

/-- Soundness: a dyadic tiling accepted by the rounded verifier proves `p > 0` on `[0, 1]`. -/
theorem rounded_sound {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {β : Fin (N + 1) → ℤ}
    (hlow : ∀ j, (β j : ℝ) ≤ 2 ^ P * restricted N p 0 1 j) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hv : Verifies β leaves) :
    (∀ l ∈ leaves, LeafPositive N p l) ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u := by
  have hpass : ∀ l ∈ leaves, LeafPositive N p l := fun l hl =>
    rounded_leafPositive hN hlow (tiling_index ht hl) (hv l hl)
  refine ⟨hpass, fun u hu => ?_⟩
  obtain ⟨l, hl, hul⟩ := ht.covers u hu
  exact passes_pos hN (hpass l hl) u hul

/-- Soundness at the certificate level: for `q : ℚ[X]`, an accepted tiling is the tiling of a
valid certificate of shape `Positive` (scale `1`, no endpoint powers, square `1`). -/
theorem rounded_certificate {q : ℚ[X]} {N P : ℕ} (hN : q.natDegree ≤ N)
    {β : Fin (N + 1) → ℤ}
    (hlow : ∀ j, (β j : ℝ) ≤ 2 ^ P * restricted N (q.map (algebraMap ℚ ℝ)) 0 1 j)
    {leaves : List Leaf} (ht : DyadicTiling leaves) (hv : Verifies β leaves) :
    (Certificate.mk 1 0 0 1 q N leaves).Valid q ∧
      (Certificate.mk 1 0 0 1 q N leaves).PositiveShape := by
  have hN' : (q.map (algebraMap ℚ ℝ)).natDegree ≤ N := by rwa [natDegree_map]
  refine ⟨⟨one_pos, by simp, hN, ht, (rounded_sound hN' hlow ht hv).1⟩, ?_⟩
  exact ⟨rfl, rfl, natDegree_one, one_ne_zero⟩

/-- Strictness after one split: if the exact test passes on `[low, low + width]`, every
coefficient on each half is positive, at least `2^(-j) p(low)` on the left half and
`2^(-(N - j)) p(low + width)` on the right half. -/
theorem passes_halves_strict {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {low width : ℝ}
    (h : Passes N p low width) (j : Fin (N + 1)) :
    p.eval low / 2 ^ (j : ℕ) ≤ restricted N p low (width / 2) j ∧
      p.eval (low + width) / 2 ^ (N - j) ≤ restricted N p (low + width / 2) (width / 2) j ∧
      0 < restricted N p low (width / 2) j ∧
      0 < restricted N p (low + width / 2) (width / 2) j := by
  have h1 := first_ge h.1 j
  have h2 := second_ge h.1 j
  rw [restricted_first_half hN, restricted_first hN] at h1
  rw [restricted_second_half hN, restricted_last hN] at h2
  have hl : 0 < p.eval low := restricted_first hN low width ▸ h.2.1
  have hr : 0 < p.eval (low + width) := restricted_last hN low width ▸ h.2.2
  exact ⟨h1, h2, lt_of_lt_of_le (by positivity) h1, lt_of_lt_of_le (by positivity) h2⟩

/-- Splitting every leaf of a weakly passing tiling once gives a tiling, twice as long and one
level deeper, on which every exact coefficient is positive. -/
theorem split_strict {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hpass : ∀ l ∈ leaves, LeafPositive N p l) :
    DyadicTiling (split leaves) ∧ (split leaves).length = 2 * leaves.length ∧
      ∀ m ∈ split leaves, (∃ l ∈ leaves, m.depth = l.depth + 1) ∧
        ∀ j, 0 < restricted N p m.low m.width j := by
  refine ⟨split_tiling ht, split_length leaves, fun m hm => ?_⟩
  obtain ⟨l, hl, rfl | rfl⟩ := mem_split.mp hm
  · refine ⟨⟨l, hl, rfl⟩, fun j => ?_⟩
    rw [child_left_low, child_width]
    exact (passes_halves_strict hN (hpass l hl) j).2.2.1
  · refine ⟨⟨l, hl, rfl⟩, fun j => ?_⟩
    rw [child_right_low, child_width]
    exact (passes_halves_strict hN (hpass l hl) j).2.2.2

/-- Completeness at explicit precision. Let `δ ≤ p` on `[0, 1]`, let the root error be below
`e` units, and let `leaves` be a weakly passing dyadic tiling of depth at most `Dw`. If
`2^N (2 e + N (Dw + 1)) ≤ 2^(P + 1) δ`, the rounded verifier accepts every leaf of the tiling
that splits each leaf once. -/
theorem rounded_complete {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {δ e : ℝ}
    (hδ : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ p.eval u) {β : Fin (N + 1) → ℤ}
    (herr : ∀ j, 2 ^ P * restricted N p 0 1 j - β j < e) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hpass : ∀ l ∈ leaves, LeafPositive N p l) {Dw : ℕ}
    (hdepth : ∀ l ∈ leaves, l.depth ≤ Dw)
    (hP : 2 ^ N * (2 * e + N * (Dw + 1)) ≤ 2 ^ (P + 1) * δ) :
    DyadicTiling (split leaves) ∧ (split leaves).length = 2 * leaves.length ∧
      (∀ m ∈ split leaves, m.depth ≤ Dw + 1) ∧ Verifies β (split leaves) := by
  refine ⟨split_tiling ht, split_length leaves, fun m hm => ?_, fun m hm j => ?_⟩
  · obtain ⟨l, hl, rfl | rfl⟩ := mem_split.mp hm <;> exact Nat.succ_le_succ (hdepth l hl)
  obtain ⟨l, hl, hm'⟩ := mem_split.mp hm
  have hidx := tiling_index ht hl
  have hsub := tiling_sub ht hl
  have hd : (l.depth : ℝ) ≤ Dw := by exact_mod_cast hdepth l hl
  have hpN : (0 : ℝ) < 2 ^ N := by positivity
  have hlh : l.low ≤ l.high := by
    unfold Leaf.high
    linarith [l.width_pos]
  have hlow : δ ≤ p.eval l.low := hδ _ ⟨hsub.1, hlh.trans hsub.2⟩
  have hhigh : δ ≤ p.eval l.high := hδ _ ⟨hsub.1.trans hlh, hsub.2⟩
  have hjN : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
  have hstrict := passes_halves_strict hN (hpass l hl) j
  have hl0 : 0 < p.eval l.low := restricted_first hN l.low l.width ▸ (hpass l hl).2.1
  have hl1 : 0 < p.eval (l.low + l.width) :=
    restricted_last hN l.low l.width ▸ (hpass l hl).2.2
  -- the exact child coefficient is at least `2^(-N) δ`
  have hb : ∀ {b : ℝ} {k : ℕ}, k ≤ N → 0 < b → δ ≤ b → δ / 2 ^ N ≤ b / 2 ^ k := by
    intro b k hk hb0 hδb
    calc δ / 2 ^ N ≤ b / 2 ^ N := by gcongr
      _ ≤ b / 2 ^ k := div_le_div_of_nonneg_left hb0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hk)
  have key : ∀ (c : Leaf), c.depth = l.depth + 1 → c.index < 2 ^ c.depth →
      δ / 2 ^ N ≤ restricted N p c.low c.width j → 0 < cell β c.depth c.index j := by
    intro c hcd hci hcb
    have herr' := cell_error hN herr c.depth c.index hci j
    have hcd' : (c.depth : ℝ) = l.depth + 1 := by exact_mod_cast hcd
    have hscale : e + N * (Dw + 1) / 2 ≤ 2 ^ P * (δ / 2 ^ N) := by
      rw [pow_succ] at hP
      rw [mul_div_assoc', le_div_iff₀ hpN]
      nlinarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hmono : e + N * c.depth / 2 ≤ e + N * (Dw + 1) / 2 := by
      rw [hcd']
      nlinarith
    have hP0 : (0 : ℝ) ≤ 2 ^ P := by positivity
    have : (0 : ℝ) < cell β c.depth c.index j := by
      have := mul_le_mul_of_nonneg_left hcb hP0
      unfold Leaf.low Leaf.width at this
      linarith
    exact_mod_cast this
  rcases hm' with rfl | rfl
  · refine key _ rfl (by simp only [pow_succ]; omega) ?_
    rw [child_left_low, child_width]
    exact (hb hjN hl0 hlow).trans hstrict.1
  · refine key _ rfl (by simp only [pow_succ]; omega) ?_
    rw [child_right_low, child_width]
    have hhigh' : δ ≤ p.eval (l.low + l.width) := hhigh
    exact (hb (Nat.sub_le N j) hl1 hhigh').trans hstrict.2.1

/-- Completeness in the form `2^N (e + N (Dw + 1)) < 2^P δ`. -/
theorem rounded_complete_of_lt {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {δ e : ℝ}
    (hδ : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ p.eval u) {β : Fin (N + 1) → ℤ}
    (herr : ∀ j, 2 ^ P * restricted N p 0 1 j - β j < e) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hpass : ∀ l ∈ leaves, LeafPositive N p l) {Dw : ℕ}
    (hdepth : ∀ l ∈ leaves, l.depth ≤ Dw) (hP : 2 ^ N * (e + N * (Dw + 1)) < 2 ^ P * δ) :
    DyadicTiling (split leaves) ∧ (split leaves).length = 2 * leaves.length ∧
      (∀ m ∈ split leaves, m.depth ≤ Dw + 1) ∧ Verifies β (split leaves) := by
  refine rounded_complete hN hδ herr ht hpass hdepth ?_
  have hpN : (0 : ℝ) ≤ 2 ^ N := by positivity
  have hND : (0 : ℝ) ≤ N * (Dw + 1) := by positivity
  rw [pow_succ]
  nlinarith

/-- Completeness for the floor root from integer coefficients (error below one unit), with
soundness: the split tiling is accepted and certifies `p > 0` on `[0, 1]`. -/
theorem rounded_floorRoot_complete {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    {c : Fin (N + 1) → ℤ} (hc : ∀ i : Fin (N + 1), p.coeff i = c i) {δ : ℝ}
    (hδ : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ p.eval u) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hpass : ∀ l ∈ leaves, LeafPositive N p l) {Dw : ℕ}
    (hdepth : ∀ l ∈ leaves, l.depth ≤ Dw) (hP : 2 ^ N * (2 + N * (Dw + 1)) ≤ 2 ^ (P + 1) * δ) :
    Verifies (floorRoot N P c) (split leaves) ∧
      (∀ l ∈ split leaves, LeafPositive N p l) := by
  have hb := floorRoot_bounds (P := P) hc
  have hv := (rounded_complete hN hδ (fun j => (hb j).2) ht hpass hdepth
    (by simpa [mul_one] using hP)).2.2.2
  exact ⟨hv, (rounded_sound hN (fun j => (hb j).1) (split_tiling ht) hv).1⟩

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.restricted_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.restricted_halves

/-- info: 'Navier.Semantics.UnitSign.rounded_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_error

/-- info: 'Navier.Semantics.UnitSign.rounded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_sound

/-- info: 'Navier.Semantics.UnitSign.rounded_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_certificate

/-- info: 'Navier.Semantics.UnitSign.passes_halves_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_halves_strict

/-- info: 'Navier.Semantics.UnitSign.split_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.split_strict

/-- info: 'Navier.Semantics.UnitSign.rounded_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_complete

/-- info: 'Navier.Semantics.UnitSign.rounded_complete_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_complete_of_lt

/-- info: 'Navier.Semantics.UnitSign.rounded_floorRoot_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_floorRoot_complete
