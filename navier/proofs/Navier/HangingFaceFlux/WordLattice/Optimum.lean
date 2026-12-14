import Navier.HangingFaceFlux.WordLattice.Admission
import Mathlib.Data.Rat.Floor

/-! W4, in the `ℤ` and `ℚ` models. Proved without word bounds:
`mismatch_shift`, `complete_square`, `latticeOptimum_le`, `rationalOptimum_le`,
`latticeOptimum_le_add_two`, `latticeOptimum_gap_eq_two_iff`, `le_mismatch_of_gap`. Proved with
word bounds: `clampShift_le`, `wordOptimum_spec`, `wordOptimum_of_rational_in_box`,
`clamp_sq_le_rat`, `wordOptimum_le_add_two`. Proved for facewise rounding:
`round_rationalOptimum`, `round_rationalOptimum_admitted_iff`, `round_rationalOptimum_eq`.
Witnesses in `Controls`: `tie_witness`, `saturation_control`. -/

namespace Navier.HangingFaceFlux.WordLattice

variable {α : Type*} [CommRing α]

/-- The coefficient of `k` in `mismatch q (shift c k)`, written in the differences `q - c`. -/
def slope (q c : Patch α) : α :=
  ((q.lower_left.west - c.lower_left.west) + 2 * (q.lower_left.east - c.lower_left.east) -
      (q.lower_left.south - c.lower_left.south) - 2 * (q.lower_left.north - c.lower_left.north)) +
    (2 * (q.lower_right.west - c.lower_right.west) + (q.lower_right.east - c.lower_right.east) +
      (q.lower_right.south - c.lower_right.south) +
      2 * (q.lower_right.north - c.lower_right.north)) -
    (2 * (q.upper_right.west - c.upper_right.west) + (q.upper_right.east - c.upper_right.east)) +
    (2 * (q.upper_right.south - c.upper_right.south) +
      (q.upper_right.north - c.upper_right.north)) -
    ((q.upper_left.west - c.upper_left.west) + 2 * (q.upper_left.east - c.upper_left.east)) -
    (2 * (q.upper_left.south - c.upper_left.south) + (q.upper_left.north - c.upper_left.north))

theorem mismatch_shift (q c : Patch α) (k : α) :
    mismatch q (shift c k) = mismatch q c + slope q c * k + 8 * k ^ 2 := by
  simp only [mismatch, cellForm, segment, shift, slope]
  ring

theorem slope_cast (q c : Patch ℤ) : slope q.cast c.cast = ((slope q c : ℤ) : ℚ) := by
  simp [slope, Patch.cast, Patch.map, Faces.map]

/-- Nearest integer to `-β / 16`, ties upward. -/
def roundShift (β : ℤ) : ℤ := (8 - β) / 16

theorem complete_square (q c : Patch ℤ) (k : ℤ) :
    32 * mismatch q (shift c k) = (16 * k + slope q c) ^ 2 + (32 * mismatch q c - slope q c ^ 2) :=
  by rw [mismatch_shift]; ring

theorem round_residue (β : ℤ) : -7 ≤ 16 * roundShift β + β ∧ 16 * roundShift β + β ≤ 8 := by
  unfold roundShift
  omega

theorem round_sq_le (β k : ℤ) : (16 * roundShift β + β) ^ 2 ≤ (16 * k + β) ^ 2 := by
  obtain ⟨h1, h2⟩ := round_residue β
  have hu := mul_nonneg (by linarith : (0 : ℤ) ≤ 16 * roundShift β + β + 8)
    (by linarith : (0 : ℤ) ≤ 8 - (16 * roundShift β + β))
  rcases lt_trichotomy k (roundShift β) with h | h | h
  · have hv : 16 * k + β ≤ -8 := by omega
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -8 - (16 * k + β))
      (by linarith : (0 : ℤ) ≤ 8 - (16 * k + β))]
  · rw [h]
  · have hv : 9 ≤ 16 * k + β := by omega
    nlinarith

theorem round_sq_le_64 (β : ℤ) : (16 * roundShift β + β) ^ 2 ≤ 64 := by
  obtain ⟨h1, h2⟩ := round_residue β
  nlinarith

theorem round_sq_eq_64_iff (β : ℤ) : (16 * roundShift β + β) ^ 2 = 64 ↔ β % 16 = 8 := by
  obtain ⟨h1, h2⟩ := round_residue β
  constructor
  · intro h
    have h' : (16 * roundShift β + β - 8) * (16 * roundShift β + β + 8) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h'' | h''
    · unfold roundShift at h''; omega
    · omega
  · intro h
    have : 16 * roundShift β + β = 8 := by unfold roundShift; omega
    rw [this]; norm_num

/-! ## Lattice and rational optima -/

variable {d : Data} {q c₀ : Patch ℤ}

/-- `c₀` shifted by `roundShift (slope q c₀)`. No word bounds
(`saturation_control`). -/
def latticeOptimum (q c₀ : Patch ℤ) : Patch ℤ := shift c₀ (roundShift (slope q c₀))

/-- `c₀` cast and shifted by `-slope q c₀ / 16`. -/
def rationalOptimum (q c₀ : Patch ℤ) : Patch ℚ := shift c₀.cast (-((slope q c₀ : ℤ) : ℚ) / 16)

theorem latticeOptimum_admitted (h₀ : Admitted d c₀) : Admitted d (latticeOptimum q c₀) :=
  admitted_shift h₀ _

theorem rationalOptimum_admitted (h₀ : Admitted d c₀) : Admitted d (rationalOptimum q c₀) :=
  admitted_shift (admitted_cast h₀) _

/-- For an admitted `c₀`, no admitted integer candidate has a smaller
mismatch than `latticeOptimum q c₀`. No word bounds. -/
theorem latticeOptimum_le (h₀ : Admitted d c₀) {c : Patch ℤ} (h : Admitted d c) :
    mismatch q (latticeOptimum q c₀) ≤ mismatch q c := by
  rw [eq_shift_of_admitted h₀ h]
  have a := complete_square q c₀ (roundShift (slope q c₀))
  have b := complete_square q c₀ (c.lower_left.north - c₀.lower_left.north)
  have r := round_sq_le (slope q c₀) (c.lower_left.north - c₀.lower_left.north)
  unfold latticeOptimum
  linarith

theorem rationalOptimum_mismatch :
    mismatch q.cast (rationalOptimum q c₀) =
      ((mismatch q c₀ : ℤ) : ℚ) - ((slope q c₀ : ℤ) : ℚ) ^ 2 / 32 := by
  rw [rationalOptimum, mismatch_shift, mismatch_cast, slope_cast]
  ring

/-- For an admitted `c₀`, no admitted rational candidate has a smaller
mismatch than `rationalOptimum q c₀`. -/
theorem rationalOptimum_le (h₀ : Admitted d c₀) {c : Patch ℚ} (h : Admitted d c) :
    mismatch q.cast (rationalOptimum q c₀) ≤ mismatch q.cast c := by
  rw [eq_shift_of_admitted_rat (admitted_cast h₀) h, rationalOptimum_mismatch, mismatch_shift,
    mismatch_cast, slope_cast]
  nlinarith [sq_nonneg (16 * (c.lower_left.north - c₀.cast.lower_left.north) +
    ((slope q c₀ : ℤ) : ℚ))]

theorem latticeOptimum_gap :
    (32 : ℚ) * ((mismatch q (latticeOptimum q c₀) : ℤ) : ℚ) =
      32 * mismatch q.cast (rationalOptimum q c₀) +
        (((16 * roundShift (slope q c₀) + slope q c₀) ^ 2 : ℤ) : ℚ) := by
  rw [rationalOptimum_mismatch]
  have h := complete_square q c₀ (roundShift (slope q c₀))
  have h' : ((32 * mismatch q (latticeOptimum q c₀) : ℤ) : ℚ) =
      (((16 * roundShift (slope q c₀) + slope q c₀) ^ 2 +
        (32 * mismatch q c₀ - slope q c₀ ^ 2) : ℤ) : ℚ) := by
    rw [latticeOptimum, h]
  push_cast at h' ⊢
  linarith

/-- W4, without word bounds. For an admitted `c₀`,
`latticeOptimum q c₀` exceeds every admitted rational candidate by at most `2`
mismatch-numerator units. -/
theorem latticeOptimum_le_add_two (h₀ : Admitted d c₀) {c : Patch ℚ} (h : Admitted d c) :
    ((mismatch q (latticeOptimum q c₀) : ℤ) : ℚ) ≤ mismatch q.cast c + 2 := by
  have g := latticeOptimum_gap (q := q) (c₀ := c₀)
  have r : (((16 * roundShift (slope q c₀) + slope q c₀) ^ 2 : ℤ) : ℚ) ≤ 64 := by
    exact_mod_cast round_sq_le_64 _
  have o := rationalOptimum_le (q := q) h₀ h
  linarith

/-- W4, sharpness. The gap of `latticeOptimum` to the rational optimum is exactly `2` iff
`slope q c₀ % 16 = 8`. -/
theorem latticeOptimum_gap_eq_two_iff :
    ((mismatch q (latticeOptimum q c₀) : ℤ) : ℚ) = mismatch q.cast (rationalOptimum q c₀) + 2 ↔
      slope q c₀ % 16 = 8 := by
  rw [← round_sq_eq_64_iff]
  have g := latticeOptimum_gap (q := q) (c₀ := c₀)
  constructor
  · intro h
    have : (((16 * roundShift (slope q c₀) + slope q c₀) ^ 2 : ℤ) : ℚ) = 64 := by linarith
    exact_mod_cast this
  · intro h
    have : (((16 * roundShift (slope q c₀) + slope q c₀) ^ 2 : ℤ) : ℚ) = 64 := by
      exact_mod_cast h
    linarith

/-- For an admitted `c₀` with `slope q c₀ % 16 = 8`, every admitted
integer candidate lies at least `2` above `rationalOptimum q c₀`. -/
theorem le_mismatch_of_gap (h₀ : Admitted d c₀) (hβ : slope q c₀ % 16 = 8) {c : Patch ℤ}
    (h : Admitted d c) : mismatch q.cast (rationalOptimum q c₀) + 2 ≤ ((mismatch q c : ℤ) : ℚ) := by
  have e := latticeOptimum_gap_eq_two_iff.2 hβ
  have l : ((mismatch q (latticeOptimum q c₀) : ℤ) : ℚ) ≤ ((mismatch q c : ℤ) : ℚ) := by
    exact_mod_cast latticeOptimum_le h₀ h
  linarith

/-- The rounded circulation clamped to `[lo, hi]`. -/
def clampShift (lo hi β : ℤ) : ℤ := max lo (min hi (roundShift β))

/-- Arithmetic only. For `lo ≤ hi` and `lo ≤ k ≤ hi`, the clamped rounding has a
mismatch at most that of `shift c k`. -/
theorem clampShift_le (q c : Patch ℤ) {lo hi : ℤ} (hlh : lo ≤ hi) {k : ℤ} (hk : lo ≤ k)
    (hk' : k ≤ hi) :
    mismatch q (shift c (clampShift lo hi (slope q c))) ≤ mismatch q (shift c k) := by
  have a := complete_square q c (clampShift lo hi (slope q c))
  have b := complete_square q c k
  obtain ⟨r1, r2⟩ := round_residue (slope q c)
  have key : (16 * clampShift lo hi (slope q c) + slope q c) ^ 2 ≤ (16 * k + slope q c) ^ 2 := by
    unfold clampShift
    rcases le_or_gt (roundShift (slope q c)) hi with h1 | h1
    · rcases le_or_gt lo (roundShift (slope q c)) with h2 | h2
      · rw [min_eq_right h1, max_eq_right h2]
        exact round_sq_le _ _
      · rw [min_eq_right h1, max_eq_left h2.le]
        have u : 9 ≤ 16 * lo + slope q c := by omega
        nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 16 * k - 16 * lo)
          (by omega : (0 : ℤ) ≤ 16 * k + 16 * lo + 2 * slope q c)]
    · rw [min_eq_left h1.le, max_eq_right hlh]
      have u : 16 * hi + slope q c ≤ -8 := by omega
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 16 * hi - 16 * k)
        (by omega : (0 : ℤ) ≤ -(16 * k + 16 * hi + 2 * slope q c))]
  linarith

/-- The family member at the rounded circulation clamped to the word interval. -/
def wordOptimum (lo hi : ℤ) (d : Data) (q : Patch ℤ) : Patch ℤ :=
  family d (clampShift (circLo lo hi d) (circHi lo hi d) (slope q (family d 0)))

/-- W4 with word bounds. For data whose exterior words lie in `[lo, hi]`, with even and
compatible fine sources, `coarseEast d` in `[lo, hi]` and `circLo ≤ circHi`, `wordOptimum` is an
admitted candidate with every face in `[lo, hi]`, and no such candidate has a smaller
mismatch. -/
theorem wordOptimum_spec {lo hi : ℤ} (hd : d.ExteriorIn lo hi) (he : FineEven d)
    (hc : Compatible d) (h1 : lo ≤ coarseEast d) (h2 : coarseEast d ≤ hi)
    (h3 : circLo lo hi d ≤ circHi lo hi d) :
    (wordOptimum lo hi d q).In lo hi ∧ Admitted d (wordOptimum lo hi d q) ∧
      ∀ c : Patch ℤ, c.In lo hi → Admitted d c →
        mismatch q (wordOptimum lo hi d q) ≤ mismatch q c := by
  set L := circLo lo hi d
  set U := circHi lo hi d
  set k₀ := clampShift L U (slope q (family d 0))
  have hk₀ : L ≤ k₀ ∧ k₀ ≤ U := by
    simp only [k₀, clampShift]
    omega
  have line : ∀ k, family d k = shift (family d 0) k := fun k => by
    rw [shift_family, zero_add]
  refine ⟨(family_in_iff hd _).2 ⟨h1, h2, hk₀.1, hk₀.2⟩, family_admitted he hc _,
    fun c hin hadm => ?_⟩
  obtain ⟨-, -, -, -, k, hk1, hk2, rfl⟩ := (word_candidate_iff hd c).1 ⟨hin, hadm⟩
  change mismatch q (family d k₀) ≤ mismatch q (family d k)
  rw [line k₀, line k]
  exact clampShift_le q (family d 0) h3 hk1 hk2

theorem wordOptimum_eq_shift (lo hi : ℤ) (d : Data) (q : Patch ℤ) :
    wordOptimum lo hi d q =
      shift (family d 0) (clampShift (circLo lo hi d) (circHi lo hi d) (slope q (family d 0))) :=
  by rw [wordOptimum, shift_family, zero_add]

/-- An admitted rational candidate with every face in `[lo, hi]`, for data with even fine
sources, makes `wordOptimum` an admitted candidate with every face in `[lo, hi]`. -/
theorem wordOptimum_of_rational_in_box {lo hi : ℤ} (he : FineEven d) {c : Patch ℚ}
    (h : Admitted d c) (hin : c.InQ lo hi) :
    (wordOptimum lo hi d q).In lo hi ∧ Admitted d (wordOptimum lo hi d q) := by
  obtain ⟨hc, -, h1, h2, h3, h4, hd⟩ := rational_in_box he h hin
  have hLU : circLo lo hi d ≤ circHi lo hi d := by exact_mod_cast h3.trans h4
  obtain ⟨w1, w2, -⟩ := wordOptimum_spec (q := q) hd he hc h1 h2 hLU
  exact ⟨w1, w2⟩

/-- Arithmetic only. For `L ≤ U` and a rational `x` in `[L, U]`, the clamped rounding satisfies
`(16 k + β)² ≤ (16 x + β)² + 64`. -/
theorem clamp_sq_le_rat {L U : ℤ} (hLU : L ≤ U) (β : ℤ) {x : ℚ} (hx : (L : ℚ) ≤ x)
    (hx' : x ≤ U) : (((16 * clampShift L U β + β) ^ 2 : ℤ) : ℚ) ≤ (16 * x + β) ^ 2 + 64 := by
  obtain ⟨r1, r2⟩ := round_residue β
  unfold clampShift
  rcases le_or_gt (roundShift β) U with h1 | h1
  · rcases le_or_gt L (roundShift β) with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
      have s : (((16 * roundShift β + β) ^ 2 : ℤ) : ℚ) ≤ 64 := by exact_mod_cast round_sq_le_64 β
      nlinarith [sq_nonneg (16 * x + β)]
    · rw [min_eq_right h1, max_eq_left h2.le]
      have u : (9 : ℚ) ≤ 16 * L + β := by exact_mod_cast (by omega : (9 : ℤ) ≤ 16 * L + β)
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ x - L)
        (by linarith : (0 : ℚ) ≤ 16 * x + 16 * L + 2 * β)]
  · rw [min_eq_left h1.le, max_eq_right hLU]
    have u : 16 * (U : ℚ) + β ≤ -8 := by exact_mod_cast (by omega : 16 * U + β ≤ -8)
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ U - x)
      (by linarith : (0 : ℚ) ≤ -(16 * x + 16 * U + 2 * β))]

/-- W4, bound with word bounds. For data with even fine sources, `wordOptimum` exceeds every
admitted rational candidate with every face in `[lo, hi]` by at most `2` mismatch-numerator
units. -/
theorem wordOptimum_le_add_two {lo hi : ℤ} (he : FineEven d) {c : Patch ℚ} (h : Admitted d c)
    (hin : c.InQ lo hi) :
    ((mismatch q (wordOptimum lo hi d q) : ℤ) : ℚ) ≤ mismatch q.cast c + 2 := by
  obtain ⟨-, e, -, -, h3, h4, -⟩ := rational_in_box he h hin
  have hLU : circLo lo hi d ≤ circHi lo hi d := by exact_mod_cast h3.trans h4
  have k := clamp_sq_le_rat hLU (slope q (family d 0)) h3 h4
  rw [wordOptimum_eq_shift, e]
  simp only [mismatch_shift, mismatch_cast, slope_cast]
  push_cast at k ⊢
  nlinarith [k]

/-! ## Rounding every face -/

/-- Nearest integer, ties upward. -/
def roundHalfUp (x : ℚ) : ℤ := ⌊x + 1 / 2⌋

/-- Every face rounded to the nearest integer, ties upward. -/
def Patch.round (c : Patch ℚ) : Patch ℤ := c.map roundHalfUp

private theorem round_int (m : ℤ) : roundHalfUp (m : ℚ) = m := by
  unfold roundHalfUp
  rw [Int.floor_intCast_add]
  norm_num

private theorem round_plus (m β : ℤ) :
    roundHalfUp ((m : ℚ) + -(β : ℚ) / 16) = m + (8 - β) / 16 := by
  unfold roundHalfUp
  have : (m : ℚ) + -(β : ℚ) / 16 + 1 / 2 = (m : ℚ) + (((8 - β : ℤ) : ℚ) / ((16 : ℕ) : ℚ)) := by
    push_cast
    ring
  rw [this, Int.floor_intCast_add, Rat.floor_intCast_div_natCast]
  rfl

private theorem round_minus (m β : ℤ) :
    roundHalfUp ((m : ℚ) - -(β : ℚ) / 16) = m + (8 + β) / 16 := by
  unfold roundHalfUp
  have : (m : ℚ) - -(β : ℚ) / 16 + 1 / 2 = (m : ℚ) + (((8 + β : ℤ) : ℚ) / ((16 : ℕ) : ℚ)) := by
    push_cast
    ring
  rw [this, Int.floor_intCast_add, Rat.floor_intCast_div_natCast]
  rfl

/-- The facewise rounding of the rational optimum, face by face. -/
theorem round_rationalOptimum (q c₀ : Patch ℤ) :
    (rationalOptimum q c₀).round =
      let β := slope q c₀
      let ll := c₀.lower_left
      let lr := c₀.lower_right
      let ur := c₀.upper_right
      let ul := c₀.upper_left
      ⟨c₀.coarse, ⟨ll.west, ll.east + (8 + β) / 16, ll.south, ll.north + (8 - β) / 16⟩,
        ⟨lr.west + (8 + β) / 16, lr.east, lr.south, lr.north + (8 + β) / 16⟩,
        ⟨ur.west + (8 - β) / 16, ur.east, ur.south + (8 + β) / 16, ur.north⟩,
        ⟨ul.west, ul.east + (8 - β) / 16, ul.south + (8 - β) / 16, ul.north⟩⟩ := by
  simp only [rationalOptimum, Patch.round, Patch.map, Faces.map, shift, Patch.cast, round_int,
    round_plus, round_minus]

/-- W4, rounding every face. For an admitted `c₀`, the
facewise rounding of `rationalOptimum q c₀` is admitted iff `slope q c₀ % 16 ≠ 8`. -/
theorem round_rationalOptimum_admitted_iff (h₀ : Admitted d c₀) :
    Admitted d (rationalOptimum q c₀).round ↔ slope q c₀ % 16 ≠ 8 := by
  rw [round_rationalOptimum]
  simp only [Admitted, net, Int.cast_id] at h₀ ⊢
  omega

/-- If `slope q c₀ % 16 ≠ 8`, the facewise rounding of
`rationalOptimum q c₀` is `latticeOptimum q c₀`. -/
theorem round_rationalOptimum_eq (hβ : slope q c₀ % 16 ≠ 8) :
    (rationalOptimum q c₀).round = latticeOptimum q c₀ := by
  rw [round_rationalOptimum, latticeOptimum]
  have h1 : (8 + slope q c₀) / 16 = -roundShift (slope q c₀) := by unfold roundShift; omega
  have h2 : (8 - slope q c₀) / 16 = roundShift (slope q c₀) := rfl
  ext <;> simp only [shift, h1, h2] <;> ring

end Navier.HangingFaceFlux.WordLattice
