import Navier.UnitSignCapture.Capacity.Bridge
import Navier.Semantics.UnitSign.DepthLower

/-! The degree cap at the former `i128` word. Independent of the extracted code, stated for the
`i128` range, which the kernel no longer uses; the 35-limb kernel accepts `dip`
(`verify_dip_accepted`, `Capacity/Model/Accepted.lean`).

`dip = u^32 + (3u - 1)^2` (`dip_height`: coefficients below `2^4` in absolute value;
`dip_pos`: positive on `[0, ∞)`). `degree_cap_refused`: at formal degree 32 a word range bounded
above by `2^127 - 1` refuses every leaf of depth at least 4, for every factor.
`dip_tiling_refused`: every accepting dyadic tiling at formal degree 32 of a positive multiple of
`dip` has a leaf holding `1/3`, of depth at least 10, refused by such a range.
`degree_cap_cover`: a dyadic tiling whose leaves all satisfy `LeafFits` at degree 32 for such a
range has leaves of depth at most 3 and at most 8 leaves. -/

namespace Navier.UnitSignCapture.Capacity

open Polynomial Navier.Semantics.UnitSign

set_option autoImplicit false

/-- `u^32 + (3u - 1)^2`, ascending. -/
def dip (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then -6 else if i = 2 then 9 else if i = 32 then 1 else 0

theorem dip_height (i : ℕ) : |dip i| < 2 ^ 4 := by
  unfold dip
  split_ifs <;> norm_num

theorem realPoly_dip : realPoly dip 32 = X ^ 32 + (C (3 : ℝ) * X - 1) ^ 2 := by
  apply Polynomial.funext
  intro x
  rw [realPoly_eval]
  simp [Finset.sum_range_succ, dip]
  ring

theorem dip_pos (u : ℝ) (hu : 0 ≤ u) : 0 < (realPoly dip 32).eval u := by
  rw [realPoly_dip]
  exact DepthLower.dipR_pos 32 3 hu |>.trans_eq (by simp)

/-- With `∀ x, ok x → x ≤ 2 ^ 127 - 1` and `4 ≤ D`: `¬ LeafFits ok h 32 a (2 ^ D)` for every `h`
and `a`. -/
theorem degree_cap_refused {ok : ℤ → Prop} (hok : ∀ x, ok x → x ≤ 2 ^ 127 - 1) (h : ℕ → ℤ)
    (a : ℤ) {D : ℕ} (deep : 4 ≤ D) : ¬ LeafFits ok h 32 a (2 ^ D) := by
  intro fits
  have cap := leafFits_depth_cap hok fits (by norm_num) le_rfl
  have : (2 : ℤ) ^ 128 ≤ 2 ^ (D * 32) := pow_le_pow_right₀ (by norm_num) (by omega)
  have choose : (1 : ℤ) ≤ (32 : ℕ).choose (32 / 2) := by
    exact_mod_cast Nat.choose_pos (by norm_num)
  nlinarith

/-- With `∀ x, ok x → x ≤ 2 ^ 127 - 1`, `0 < c`, `realPoly h 32 = C c * realPoly dip 32`,
`DyadicTiling leaves` and `∀ l ∈ leaves, LeafPositive 32 (realPoly h 32) l`: some `l ∈ leaves`
has `1 / 3 ∈ [l.low, l.high]`, `10 ≤ l.depth`, `2 ^ 320 ≤ 2 ^ (l.depth * 32)` and
`¬ LeafFits ok h 32 l.index (2 ^ l.depth)`. -/
theorem dip_tiling_refused {ok : ℤ → Prop} (hok : ∀ x, ok x → x ≤ 2 ^ 127 - 1) {h : ℕ → ℤ}
    {c : ℝ} (hc : 0 < c) (multiple : realPoly h 32 = C c * realPoly dip 32) {leaves : List Leaf}
    (tiles : DyadicTiling leaves) (accepts : ∀ l ∈ leaves, LeafPositive 32 (realPoly h 32) l) :
    ∃ l ∈ leaves, (1 / 3 : ℝ) ∈ Set.Icc l.low l.high ∧ 10 ≤ l.depth ∧
      (2 : ℤ) ^ 320 ≤ 2 ^ (l.depth * 32) ∧ ¬ LeafFits ok h 32 l.index (2 ^ l.depth) := by
  obtain ⟨l, hl, third⟩ := tiles.covers (1 / 3) ⟨by norm_num, by norm_num⟩
  have pass : LeafPositive 32 (X ^ 32 + (C (3 : ℝ) * X - 1) ^ 2) l := by
    have := accepts l hl
    rw [multiple, realPoly_dip] at this
    exact (DepthLower.passes_C_mul_iff hc _ _ _).1 this
  have deep := (dip_thirtytwo_three l third pass).1
  exact ⟨l, hl, third, deep, pow_le_pow_right₀ (by norm_num) (by omega),
    degree_cap_refused hok h l.index (by omega)⟩

/-- `Contiguous start L stop` gives `(L.map Leaf.width).sum = stop - start`. -/
theorem contiguous_width_sum {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop) :
    (L.map Leaf.width).sum = stop - start := by
  induction L generalizing start with
  | nil =>
    have : start = stop := h
    simp [this]
  | cons l rest ih =>
    obtain ⟨low, rest'⟩ := h
    rw [List.map_cons, List.sum_cons, ih rest', ← low]
    unfold Leaf.high
    ring

/-- With `DyadicTiling L` and `l.depth ≤ D` for every `l ∈ L`: `L.length ≤ 2 ^ D`. -/
theorem tiling_length_le {L : List Leaf} (h : DyadicTiling L) {D : ℕ}
    (shallow : ∀ l ∈ L, l.depth ≤ D) : L.length ≤ 2 ^ D := by
  have sum := contiguous_width_sum h
  have each : ∀ l ∈ L, (1 : ℝ) / 2 ^ D ≤ l.width := by
    intro l hl
    unfold Leaf.width
    gcongr
    · norm_num
    · exact shallow l hl
  have lower : (L.length : ℝ) * (1 / 2 ^ D) ≤ (L.map Leaf.width).sum := by
    have := List.sum_le_sum (l := L) (f := fun _ => (1 : ℝ) / 2 ^ D) (g := Leaf.width)
      (fun l hl => each l hl)
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at this
    exact this
  rw [sum] at lower
  have pos : (0 : ℝ) < 2 ^ D := by positivity
  have : (L.length : ℝ) ≤ 2 ^ D := by
    rw [mul_one_div, div_le_iff₀ pos] at lower
    linarith
  exact_mod_cast this

/-- With `∀ x, ok x → x ≤ 2 ^ 127 - 1`, a dyadic tiling every leaf `l` of which satisfies
`LeafFits ok h 32 l.index (2 ^ l.depth)` has leaves of depth at most 3 and at most 8 leaves. -/
theorem degree_cap_cover {ok : ℤ → Prop} (hok : ∀ x, ok x → x ≤ 2 ^ 127 - 1) {h : ℕ → ℤ}
    {L : List Leaf} (tiles : DyadicTiling L)
    (fits : ∀ l ∈ L, LeafFits ok h 32 l.index (2 ^ l.depth)) :
    (∀ l ∈ L, l.depth ≤ 3) ∧ L.length ≤ 8 := by
  have shallow : ∀ l ∈ L, l.depth ≤ 3 := by
    intro l hl
    by_contra deep
    exact degree_cap_refused hok h l.index (by omega) (fits l hl)
  exact ⟨shallow, by simpa using tiling_length_le tiles shallow⟩

end Navier.UnitSignCapture.Capacity
