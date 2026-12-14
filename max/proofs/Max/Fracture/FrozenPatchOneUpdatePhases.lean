import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalized certificates for one-update heat probes

Write `α` for the squared drive floor, `P` for the squared voltage cap,
and `e` for the error per read divided by the total mass. The radial
coordinate `z` is the squared drive.
-/

namespace Max.FrozenPatchOneUpdatePhases

set_option autoImplicit false

noncomputable section

/-- The early zero read, or an epoch-one opposite-voltage contrast.
A late contrast with square zero uses one zero-voltage read. -/
inductive Contrast
  | early
  | late (square : ℝ)
  | reversed (square : ℝ)

def Contrast.square : Contrast → ℝ
  | .early => 0
  | .late square | .reversed square => square

def Contrast.kernel : Contrast → ℝ → ℝ
  | .early, z => z
  | .late square, z => z * (1 - square / 2 - z / 2)
  | .reversed square, z => z * (z + square - 2) / 2

@[simp] theorem Contrast.kernel_zero (contrast : Contrast) : contrast.kernel 0 = 0 := by
  cases contrast <;> simp [Contrast.kernel]

/-- Difference of the normalized early read for the radial witness pair. -/
def D0 (α w β c : ℝ) : ℝ := w * α + (1 - w) - β * c

/-- Difference of the normalized late zero-voltage read. -/
def D1 (α w β c : ℝ) : ℝ :=
  w * α * (1 - α / 2) + (1 - w) / 2 - β * c * (1 - c / 2)

/-- The high patch has weights `w` at `α` and `1 - w` at one. The low patch
has weight `β` at `c` and its remaining weight at zero. -/
structure HardPair (α P e : ℝ) where
  w : ℝ
  β : ℝ
  c : ℝ
  w_nonneg : 0 ≤ w
  w_le_one : w ≤ 1
  beta_nonneg : 0 ≤ β
  beta_le_one : β ≤ 1
  c_ge_floor : α ≤ c
  c_le_one : c ≤ 1
  d0_bound : |D0 α w β c| ≤ 2 * e
  d1_bound : |D1 α w β c| ≤ 2 * e
  cap_bound : |D1 α w β c - P * D0 α w β c / 2| ≤ 2 * e

/-- The endpoint checks bound every allowed late read. -/
theorem HardPair.late_bound {α P e square : ℝ} (pair : HardPair α P e)
    (nonneg : 0 ≤ square) (le_cap : square ≤ P) :
    |D1 α pair.w pair.β pair.c - square * D0 α pair.w pair.β pair.c / 2| ≤ 2 * e := by
  have at_zero := abs_le.mp pair.d1_bound
  have at_cap := abs_le.mp pair.cap_bound
  apply abs_le.mpr
  rcases le_total 0 (D0 α pair.w pair.β pair.c) with h | h
  · have from_zero := mul_nonneg nonneg h
    have from_cap := mul_le_mul_of_nonneg_right le_cap h
    exact ⟨by linarith [at_cap.1], by linarith [at_zero.2]⟩
  · have from_zero := mul_nonpos_of_nonneg_of_nonpos nonneg h
    have from_cap := mul_le_mul_of_nonpos_right le_cap h
    exact ⟨by linarith [at_zero.1], by linarith [at_cap.2]⟩

/-- A legal contrast and pointwise kernel bounds give an affine upper radius. -/
structure AffineCertificate (α P e r : ℝ) where
  contrast : Contrast
  l : ℝ
  u : ℝ
  square_nonneg : 0 ≤ contrast.square
  square_le_cap : contrast.square ≤ P
  l_pos : 0 < l
  lower : ∀ z, α ≤ z → z ≤ 1 → l ≤ contrast.kernel z
  upper : ∀ z, α ≤ z → z ≤ 1 → contrast.kernel z ≤ u
  radius : 1 - l / u + 2 * e / u = r

theorem AffineCertificate.u_pos {α P e r : ℝ} (certificate : AffineCertificate α P e r)
    (floor_le_one : α ≤ 1) : 0 < certificate.u :=
  certificate.l_pos.trans_le ((certificate.lower α le_rfl floor_le_one).trans
    (certificate.upper α le_rfl floor_le_one))

inductive UpperCertificate (α P e r : ℝ)
  | affine (certificate : AffineCertificate α P e r)
  | constant (radius : r = 1)

/-- The hard pair and the available estimator certify the same radius. -/
structure Certificate (α P e r : ℝ) where
  pair : HardPair α P e
  radius : 1 - pair.β = r
  upper : UpperCertificate α P e r

private theorem late_difference (α w β c square : ℝ) :
    D1 α w β c - square * D0 α w β c / 2 =
      w * (Contrast.late square).kernel α + (1 - w) * (Contrast.late square).kernel 1 -
        β * (Contrast.late square).kernel c := by
  unfold D0 D1 Contrast.kernel
  ring

private theorem centered_bounds {α c z : ℝ} (midpoint_le : (1 + α) / 2 ≤ c)
    (floor_le : α ≤ z) (le_one : z ≤ 1) :
    α * (2 * c - α) / 2 ≤ z * (2 * c - z) / 2 ∧ z * (2 * c - z) / 2 ≤ c ^ 2 / 2 := by
  have nonneg := mul_nonneg (sub_nonneg.mpr floor_le) (show 0 ≤ 2 * c - z - α by linarith)
  exact ⟨by nlinarith only [nonneg], by nlinarith only [sq_nonneg (z - c)]⟩

/-- The balanced positive contrast at the lowest noise levels. -/
def regimeI {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (noise_nonneg : 0 ≤ e) (noise_le : e ≤ α * (1 - α) / 8) :
    Certificate α P e (((1 - α) ^ 2 + 16 * e) / (1 + α) ^ 2) := by
  let c := (1 + α) / 2
  let β := (α - 4 * e) / c ^ 2
  let b := β * c
  let w := (1 - b) / (1 - α)
  have c_pos : 0 < c := by dsimp only [c]; linarith
  have floor_le_c : α ≤ c := by dsimp only [c]; linarith
  have c_le_one : c ≤ 1 := by dsimp only [c]; linarith
  have c_sq_pos : 0 < c ^ 2 := pow_pos c_pos _
  have βc : β * c ^ 2 = α - 4 * e := div_mul_cancel₀ _ c_sq_pos.ne'
  have bc : b * c = α - 4 * e := by
    calc
      b * c = β * c ^ 2 := by dsimp only [b]; ring
      _ = α - 4 * e := βc
  have floor_mul_c : α * c ≤ α - 4 * e := by dsimp only [c]; nlinarith only [noise_le]
  have floor_le_b : α ≤ b := le_of_mul_le_mul_right (by rwa [bc]) c_pos
  have b_le_one : b ≤ 1 := le_of_mul_le_mul_right (by rw [bc, one_mul]; linarith) c_pos
  have β_nonneg : 0 ≤ β :=
    div_nonneg ((mul_nonneg floor_pos.le c_pos.le).trans floor_mul_c) c_sq_pos.le
  have β_le_one : β ≤ 1 := (div_le_iff₀ c_sq_pos).mpr (by
    dsimp only [c]
    nlinarith only [noise_nonneg, sq_nonneg (1 - α)])
  have w_eq : w * (1 - α) = 1 - b := div_mul_cancel₀ _ (by linarith)
  have w_nonneg : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have w_le_one : w ≤ 1 := (div_le_iff₀ (show 0 < 1 - α by linarith)).mpr (by linarith)
  have d0 : D0 α w β c = 0 := by
    change w * α + (1 - w) - b = 0
    nlinarith only [w_eq]
  have at_floor : (Contrast.late (1 - α)).kernel α = α / 2 := by
    unfold Contrast.kernel
    ring
  have at_one : (Contrast.late (1 - α)).kernel 1 = α / 2 := by
    unfold Contrast.kernel
    ring
  have centered (z : ℝ) : (Contrast.late (1 - α)).kernel z = z * (2 * c - z) / 2 := by
    dsimp only [Contrast.kernel, c]
    ring
  have at_c : (Contrast.late (1 - α)).kernel c = c ^ 2 / 2 := by rw [centered]; ring
  have d1 : D1 α w β c = 2 * e := by
    have difference := late_difference α w β c (1 - α)
    rw [d0, at_floor, at_one, at_c] at difference
    nlinarith only [difference, βc]
  have pair_radius : 1 - β = ((1 - α) ^ 2 + 16 * e) / (1 + α) ^ 2 := by
    dsimp only [β, c]
    field_simp [show 1 + α ≠ 0 by linarith]
    ring
  refine
    { pair :=
        { w := w, β := β, c := c
          w_nonneg := w_nonneg, w_le_one := w_le_one
          beta_nonneg := β_nonneg, beta_le_one := β_le_one
          c_ge_floor := floor_le_c, c_le_one := c_le_one
          d0_bound := by rw [d0, abs_zero]; linarith
          d1_bound := by rw [d1, abs_of_nonneg (by linarith)]
          cap_bound := by simp [d0, d1, abs_of_nonneg (show 0 ≤ 2 * e by linarith)] }
      radius := pair_radius
      upper := .affine
        { contrast := .late (1 - α), l := α / 2, u := c ^ 2 / 2
          square_nonneg := by change 0 ≤ 1 - α; linarith
          square_le_cap := cap
          l_pos := by linarith
          lower := ?_
          upper := ?_
          radius := ?_ } }
  · intro z hz_floor hz_one
    rw [centered, ← at_floor, centered α]
    exact (centered_bounds (le_refl c) hz_floor hz_one).1
  · intro z hz_floor hz_one
    rw [centered]
    exact (centered_bounds (le_refl c) hz_floor hz_one).2
  · rw [← pair_radius]
    dsimp only [β]
    field_simp [c_pos.ne']
    ring

private def floorPair {α P e β c : ℝ} (beta_nonneg : 0 ≤ β) (beta_le_one : β ≤ 1)
    (c_ge_floor : α ≤ c) (c_le_one : c ≤ 1) (d0_bound : |D0 α 1 β c| ≤ 2 * e)
    (d1_bound : |D1 α 1 β c| ≤ 2 * e)
    (cap_bound : |D1 α 1 β c - P * D0 α 1 β c / 2| ≤ 2 * e) : HardPair α P e where
  w := 1
  β := β
  c := c
  w_nonneg := zero_le_one
  w_le_one := le_rfl
  beta_nonneg := beta_nonneg
  beta_le_one := beta_le_one
  c_ge_floor := c_ge_floor
  c_le_one := c_le_one
  d0_bound := d0_bound
  d1_bound := d1_bound
  cap_bound := cap_bound

/-- The vertex of the positive contrast moves with the noise level. -/
def regimeII {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (noise_nonneg : 0 ≤ e)
    (noise_ge : α * (1 - α) / 8 ≤ e) (noise_le : e ≤ α * (1 - α) / 4) :
    Certificate α P e (4 * e / (α ^ 2 + 4 * e)) := by
  let c := α + 4 * e / α
  have αc : α * (c - α) = 4 * e := by
    dsimp only [c]
    field_simp [floor_pos.ne']
    ring
  have midpoint_le_c : (1 + α) / 2 ≤ c := by
    apply (mul_le_mul_iff_right₀ floor_pos).mp
    nlinarith only [αc, noise_ge]
  have floor_le_c : α ≤ c := by linarith
  have c_pos : 0 < c := floor_pos.trans_le floor_le_c
  have c_le_one : c ≤ 1 := by
    apply (mul_le_mul_iff_right₀ floor_pos).mp
    nlinarith only [αc, noise_le]
  let β := α / c
  have βc : β * c = α := div_mul_cancel₀ _ c_pos.ne'
  have β_nonneg : 0 ≤ β := div_nonneg floor_pos.le c_pos.le
  have β_le_one : β ≤ 1 := (div_le_one c_pos).mpr floor_le_c
  have d0 : D0 α 1 β c = 0 := by
    unfold D0
    rw [βc]
    ring
  have d1 : D1 α 1 β c = 2 * e := by
    unfold D1
    rw [βc]
    nlinarith only [αc]
  have pair_radius : 1 - β = 4 * e / (α ^ 2 + 4 * e) := by
    have denom : α ^ 2 + 4 * e = α * c := by nlinarith only [αc]
    rw [denom]
    dsimp only [β]
    field_simp [floor_pos.ne', c_pos.ne']
    nlinarith only [αc]
  have centered (z : ℝ) : (Contrast.late (2 - 2 * c)).kernel z = z * (2 * c - z) / 2 := by
    unfold Contrast.kernel
    ring
  refine
    { pair := floorPair β_nonneg β_le_one floor_le_c c_le_one
        (by rw [d0, abs_zero]; linarith)
        (by rw [d1, abs_of_nonneg (by linarith)])
        (by simp [d0, d1, abs_of_nonneg (show 0 ≤ 2 * e by linarith)])
      radius := pair_radius
      upper := .affine
        { contrast := .late (2 - 2 * c), l := α * (2 * c - α) / 2, u := c ^ 2 / 2
          square_nonneg := by change 0 ≤ 2 - 2 * c; linarith
          square_le_cap := by change 2 - 2 * c ≤ P; linarith
          l_pos := div_pos (mul_pos floor_pos (by linarith)) zero_lt_two
          lower := ?_
          upper := ?_
          radius := ?_ } }
  · intro z hz_floor hz_one
    rw [centered]
    exact (centered_bounds midpoint_le_c hz_floor hz_one).1
  · intro z hz_floor hz_one
    rw [centered]
    exact (centered_bounds midpoint_le_c hz_floor hz_one).2
  · rw [← pair_radius]
    dsimp only [β]
    field_simp [c_pos.ne']
    nlinarith only [αc]

/-- The late zero-voltage read is optimal until either the early read or
the cap contrast takes over. -/
def regimeIII {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (noise_nonneg : 0 ≤ e)
    (noise_ge : α * (1 - α) / 4 ≤ e) (noise_le : e ≤ α * (1 - α) / 2)
    (at_cap : P * (4 * e - α * (1 - α)) ≤ 8 * e) :
    Certificate α P e ((1 - α) ^ 2 + 4 * e) := by
  let β := α * (2 - α) - 4 * e
  have β_nonneg : 0 ≤ β := by
    dsimp only [β]
    nlinarith only [noise_le, sq_nonneg α]
  have β_le_one : β ≤ 1 := by
    dsimp only [β]
    nlinarith only [noise_nonneg, sq_nonneg (1 - α)]
  have d0 : D0 α 1 β 1 = 4 * e - α * (1 - α) := by
    unfold D0 β
    ring
  have d1 : D1 α 1 β 1 = 2 * e := by
    unfold D1 β
    ring
  have d0_nonneg : 0 ≤ 4 * e - α * (1 - α) := by linarith only [noise_ge]
  have P_nonneg : 0 ≤ P := by linarith
  have pair_radius : 1 - β = (1 - α) ^ 2 + 4 * e := by
    unfold β
    ring
  have centered (z : ℝ) : (Contrast.late 0).kernel z = z * (2 * 1 - z) / 2 := by
    unfold Contrast.kernel
    ring
  refine
    { pair := floorPair β_nonneg β_le_one floor_lt_one.le le_rfl
        (by rw [d0, abs_of_nonneg d0_nonneg]; linarith only [noise_le])
        (by rw [d1, abs_of_nonneg (by linarith)])
        (by
          rw [d0, d1]
          exact abs_le.mpr ⟨by linarith only [at_cap],
            by linarith only [mul_nonneg P_nonneg d0_nonneg]⟩)
      radius := pair_radius
      upper := .affine
        { contrast := .late 0, l := α * (2 - α) / 2, u := 1 / 2
          square_nonneg := le_rfl
          square_le_cap := P_nonneg
          l_pos := div_pos (mul_pos floor_pos (by linarith)) zero_lt_two
          lower := ?_
          upper := ?_
          radius := by ring } }
  · intro z hz_floor hz_one
    rw [centered]
    have midpoint_le_one : (1 + α) / 2 ≤ 1 := by linarith
    simpa only [mul_one] using (centered_bounds midpoint_le_one hz_floor hz_one).1
  · intro z hz_floor hz_one
    rw [centered]
    have midpoint_le_one : (1 + α) / 2 ≤ 1 := by linarith
    simpa only [one_pow] using (centered_bounds midpoint_le_one hz_floor hz_one).2

/-- The early zero-voltage read is optimal once the late zero read loses
its all-query witness, while the cap remains insensitive enough. -/
def regimeIV {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (noise_nonneg : 0 ≤ e)
    (noise_ge : α * (1 - α) / 2 ≤ e) (noise_le : e ≤ α / 2)
    (at_cap : 0 ≤ α * (1 - α) / 2 + (3 - P) * e) :
    Certificate α P e (1 - α + 2 * e) := by
  let β := α - 2 * e
  have β_nonneg : 0 ≤ β := by dsimp only [β]; linarith
  have β_le_one : β ≤ 1 := by dsimp only [β]; linarith
  have d0 : D0 α 1 β 1 = 2 * e := by unfold D0 β; ring
  have d1 : D1 α 1 β 1 = α * (1 - α) / 2 + e := by unfold D1 β; ring
  have d1_nonneg : 0 ≤ α * (1 - α) / 2 + e :=
    add_nonneg (div_nonneg (mul_nonneg floor_pos.le (by linarith)) zero_le_two) noise_nonneg
  have P_nonneg : 0 ≤ P := by linarith
  refine
    { pair := floorPair β_nonneg β_le_one floor_lt_one.le le_rfl
        (by rw [d0, abs_of_nonneg (by linarith)])
        (by rw [d1, abs_of_nonneg d1_nonneg]; linarith only [noise_ge])
        (by
          rw [d0, d1]
          exact abs_le.mpr ⟨by nlinarith only [at_cap],
            by linarith only [noise_ge, mul_nonneg P_nonneg (show 0 ≤ 2 * e by linarith)]⟩)
      radius := by change 1 - (α - 2 * e) = _; ring
      upper := .affine
        { contrast := .early, l := α, u := 1
          square_nonneg := le_rfl
          square_le_cap := P_nonneg
          l_pos := floor_pos
          lower := fun _ lower _ => lower
          upper := fun _ _ upper => upper
          radius := by simp } }

/-- At large voltage caps the reversed terminal contrast is optimal. -/
def regimeV {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap_large : 3 < P) (noise_nonneg : 0 ≤ e)
    (early_compatible : α * (1 - α) ≤ 2 * (P - 3) * e)
    (late_compatible : P * (α * (1 - α)) ≤ 4 * (P - 2) * e)
    (noise_le : e ≤ α * (α + P - 2) / 4) :
    Certificate α P e (1 - α * (α + P - 2) / (P - 1) + 4 * e / (P - 1)) := by
  have denom_pos : 0 < P - 1 := by linarith
  let β := (α * (α + P - 2) - 4 * e) / (P - 1)
  let d := (α * (1 - α) + 4 * e) / (P - 1)
  have β_mul : β * (P - 1) = α * (α + P - 2) - 4 * e :=
    div_mul_cancel₀ _ denom_pos.ne'
  have d0 : D0 α 1 β 1 = d := by
    symm
    apply (div_eq_iff denom_pos.ne').mpr
    unfold D0
    nlinarith only [β_mul]
  have d1 : D1 α 1 β 1 = P * d / 2 - 2 * e := by
    rw [← d0]
    unfold D0 D1
    nlinarith only [β_mul]
  have d_nonneg : 0 ≤ d := div_nonneg
    (add_nonneg (mul_nonneg floor_pos.le (by linarith)) (by linarith)) denom_pos.le
  have d_le : d ≤ 2 * e := (div_le_iff₀ denom_pos).mpr (by
    nlinarith only [early_compatible])
  have P_nonneg : 0 ≤ P := by linarith
  have P_mul_d_le : P * d ≤ 8 * e := by
    dsimp only [d]
    rw [← mul_div_assoc, div_le_iff₀ denom_pos]
    nlinarith only [late_compatible]
  have β_nonneg : 0 ≤ β := div_nonneg (by linarith only [noise_le]) denom_pos.le
  have β_le_one : β ≤ 1 := by
    unfold D0 at d0
    linarith only [d0, d_nonneg, floor_lt_one]
  refine
    { pair := floorPair β_nonneg β_le_one floor_lt_one.le le_rfl
        (by rwa [d0, abs_of_nonneg d_nonneg])
        (by
          rw [d1]
          exact abs_le.mpr ⟨by linarith only [mul_nonneg P_nonneg d_nonneg],
            by linarith only [P_mul_d_le]⟩)
        (by
          rw [d1, d0, show P * d / 2 - 2 * e - P * d / 2 = -(2 * e) by ring, abs_neg]
          rw [abs_of_nonneg (by linarith)])
      radius := ?_
      upper := .affine
        { contrast := .reversed P, l := α * (α + P - 2) / 2, u := (P - 1) / 2
          square_nonneg := P_nonneg
          square_le_cap := le_rfl
          l_pos := div_pos (mul_pos floor_pos (by linarith)) zero_lt_two
          lower := ?_
          upper := ?_
          radius := ?_ } }
  · change 1 - (α * (α + P - 2) - 4 * e) / (P - 1) = _
    rw [sub_div]
    ring
  · intro z hz_floor _
    unfold Contrast.kernel
    have nonneg := mul_nonneg (sub_nonneg.mpr hz_floor) (show 0 ≤ z + α + P - 2 by linarith)
    nlinarith only [nonneg]
  · intro z hz_floor hz_one
    unfold Contrast.kernel
    have nonneg := mul_nonneg (sub_nonneg.mpr hz_one) (show 0 ≤ 1 + z + P - 2 by linarith)
    nlinarith only [nonneg]
  · field_simp [denom_pos.ne']
    ring

/-- The fully active floor state and the inert state force radius one. -/
def regimeVI {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (early_compatible : α ≤ 2 * e)
    (late_compatible : α * (α + P - 2) ≤ 4 * e) : Certificate α P e 1 := by
  have d0 : D0 α 1 0 1 = α := by unfold D0; ring
  have d1 : D1 α 1 0 1 = α * (1 - α / 2) := by unfold D1; ring
  have d1_nonneg : 0 ≤ α * (1 - α / 2) := mul_nonneg floor_pos.le (by linarith)
  have d1_le : α * (1 - α / 2) ≤ 2 * e := by
    nlinarith only [sq_nonneg α, early_compatible]
  have P_mul_α_nonneg : 0 ≤ P * α := mul_nonneg (by linarith) floor_pos.le
  refine
    { pair := floorPair le_rfl zero_le_one floor_lt_one.le le_rfl
        (by rwa [d0, abs_of_nonneg floor_pos.le])
        (by rwa [d1, abs_of_nonneg d1_nonneg])
        (by
          rw [d1, d0]
          exact abs_le.mpr ⟨by nlinarith only [late_compatible],
            by linarith only [P_mul_α_nonneg, d1_le]⟩)
      radius := sub_zero _
      upper := .constant rfl }

/-- Last noise level for the late zero read. The two expressions agree at
`P = 4`. -/
def lateEnd (α P : ℝ) : ℝ :=
  if P < 4 then α * (1 - α) / 2 else P * (α * (1 - α)) / (4 * (P - 2))

/-- Last noise level for the early zero read. At `P ≥ 4` this phase is empty. -/
def earlyEnd (α P : ℝ) : ℝ :=
  if P ≤ 4 - α then α / 2
  else if P < 4 then α * (1 - α) / (2 * (P - 3))
  else lateEnd α P

/-- First noise level at which the extreme lifetimes are indistinguishable. -/
def saturation (α P : ℝ) : ℝ :=
  if P ≤ 4 - α then α / 2 else α * (α + P - 2) / 4

/-- The attained radius divided by the mass. At saturation choose the
constant estimate. The other shared endpoints choose the earlier phase. -/
def radius (α P e : ℝ) : ℝ :=
  if saturation α P ≤ e then 1
  else if e ≤ α * (1 - α) / 8 then ((1 - α) ^ 2 + 16 * e) / (1 + α) ^ 2
  else if e ≤ α * (1 - α) / 4 then 4 * e / (α ^ 2 + 4 * e)
  else if e ≤ lateEnd α P then (1 - α) ^ 2 + 4 * e
  else if e ≤ earlyEnd α P then 1 - α + 2 * e
  else 1 - α * (α + P - 2) / (P - 1) + 4 * e / (P - 1)

theorem thresholds_ordered {α P : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1) :
    α * (1 - α) / 8 ≤ α * (1 - α) / 4 ∧ α * (1 - α) / 4 ≤ lateEnd α P ∧
      lateEnd α P ≤ earlyEnd α P ∧ earlyEnd α P ≤ saturation α P := by
  have A_nonneg := mul_nonneg floor_pos.le (sub_nonneg.mpr floor_lt_one.le)
  refine ⟨by linarith only [A_nonneg], ?_⟩
  by_cases small : P ≤ 4 - α
  · have below_four : P < 4 := by linarith
    rw [earlyEnd, if_pos small, saturation, if_pos small, lateEnd, if_pos below_four]
    exact ⟨by linarith only [A_nonneg], by nlinarith only [sq_nonneg α], le_rfl⟩
  · have above : 4 - α < P := lt_of_not_ge small
    have P_sub_one_nonneg : 0 ≤ P - 1 := by linarith
    by_cases middle : P < 4
    · have denom_pos : 0 < 2 * (P - 3) := by linarith
      rw [earlyEnd, if_neg small, if_pos middle, saturation, if_neg small, lateEnd, if_pos middle]
      refine ⟨by linarith only [A_nonneg], (le_div_iff₀ denom_pos).mpr ?_,
        (div_le_iff₀ denom_pos).mpr ?_⟩
      · nlinarith only [mul_nonneg A_nonneg (sub_nonneg.mpr middle.le)]
      · have nonneg := mul_nonneg (mul_nonneg floor_pos.le P_sub_one_nonneg) (sub_nonneg.mpr above.le)
        nlinarith only [nonneg]
    · have at_least_four : 4 ≤ P := le_of_not_gt middle
      have denom_pos : 0 < 4 * (P - 2) := by linarith
      rw [earlyEnd, if_neg small, if_neg middle, saturation, if_neg small, lateEnd, if_neg middle]
      refine ⟨(le_div_iff₀ denom_pos).mpr ?_, le_rfl, (div_le_iff₀ denom_pos).mpr ?_⟩
      · nlinarith only [A_nonneg]
      · have nonneg := mul_nonneg (mul_nonneg floor_pos.le P_sub_one_nonneg)
          (show 0 ≤ P - 4 + 2 * α by linarith)
        nlinarith only [nonneg]

theorem lateEnd_at_four (α : ℝ) : lateEnd α 4 = α * (1 - α) / 2 := by
  simp only [lateEnd, lt_irrefl, if_false]
  ring

theorem radius_at_saturation {α P e : ℝ} (noise_ge : saturation α P ≤ e) :
    radius α P e = 1 := if_pos noise_ge

theorem balanced_calibrated_boundary {α : ℝ} (floor_pos : 0 < α) :
    let e := α * (1 - α) / 8
    ((1 - α) ^ 2 + 16 * e) / (1 + α) ^ 2 = 4 * e / (α ^ 2 + 4 * e) := by
  dsimp only
  rw [show α ^ 2 + 4 * (α * (1 - α) / 8) = α * (1 + α) / 2 by ring]
  field_simp [floor_pos.ne', show 1 + α ≠ 0 by linarith]
  ring

theorem calibrated_late_boundary {α : ℝ} (floor_pos : 0 < α) :
    let e := α * (1 - α) / 4
    4 * e / (α ^ 2 + 4 * e) = (1 - α) ^ 2 + 4 * e := by
  dsimp only
  rw [show α ^ 2 + 4 * (α * (1 - α) / 4) = α by ring]
  field_simp [floor_pos.ne']
  ring

theorem late_early_boundary (α : ℝ) :
    let e := α * (1 - α) / 2
    (1 - α) ^ 2 + 4 * e = 1 - α + 2 * e := by
  dsimp only
  ring

theorem early_reversed_boundary {α P : ℝ} (cap_large : 3 < P) :
    let e := α * (1 - α) / (2 * (P - 3))
    1 - α + 2 * e = 1 - α * (α + P - 2) / (P - 1) + 4 * e / (P - 1) := by
  dsimp only
  field_simp [show P - 3 ≠ 0 by linarith, show P - 1 ≠ 0 by linarith]
  ring

theorem late_reversed_boundary {α P : ℝ} (cap_large : 4 ≤ P) :
    let e := P * (α * (1 - α)) / (4 * (P - 2))
    (1 - α) ^ 2 + 4 * e = 1 - α * (α + P - 2) / (P - 1) + 4 * e / (P - 1) := by
  dsimp only
  field_simp [show P - 2 ≠ 0 by linarith, show P - 1 ≠ 0 by linarith]
  ring

theorem early_saturation_boundary (α : ℝ) : 1 - α + 2 * (α / 2) = 1 := by ring

theorem reversed_saturation_boundary (α P : ℝ) :
    1 - α * (α + P - 2) / (P - 1) + 4 * (α * (α + P - 2) / 4) / (P - 1) = 1 := by
  rw [show 4 * (α * (α + P - 2) / 4) = α * (α + P - 2) by ring]
  exact sub_add_cancel 1 _

private theorem late_conditions {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (noise_ge : α * (1 - α) / 4 ≤ e) (noise_le : e ≤ lateEnd α P) :
    e ≤ α * (1 - α) / 2 ∧ P * (4 * e - α * (1 - α)) ≤ 8 * e := by
  by_cases below : P < 4
  · rw [lateEnd, if_pos below] at noise_le
    have d0_nonneg : 0 ≤ 4 * e - α * (1 - α) := by linarith only [noise_ge]
    have product := mul_le_mul_of_nonneg_right below.le d0_nonneg
    exact ⟨noise_le, by linarith only [noise_le, product]⟩
  · rw [lateEnd, if_neg below] at noise_le
    have at_least_four : 4 ≤ P := le_of_not_gt below
    have denom_pos : 0 < 4 * (P - 2) := by linarith
    have end_le_half : P * (α * (1 - α)) / (4 * (P - 2)) ≤ α * (1 - α) / 2 := by
      apply (div_le_iff₀ denom_pos).mpr
      have nonneg := mul_nonneg (mul_nonneg floor_pos.le (sub_nonneg.mpr floor_lt_one.le))
        (sub_nonneg.mpr at_least_four)
      nlinarith only [nonneg]
    have product := (le_div_iff₀ denom_pos).mp noise_le
    exact ⟨noise_le.trans end_le_half, by nlinarith only [product]⟩

private theorem early_conditions {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (noise_nonneg : 0 ≤ e) (start : lateEnd α P < e) (finish : e ≤ earlyEnd α P) :
    α * (1 - α) / 2 ≤ e ∧ e ≤ α / 2 ∧ 0 ≤ α * (1 - α) / 2 + (3 - P) * e := by
  by_cases small : P ≤ 4 - α
  · have below_four : P < 4 := by linarith
    rw [lateEnd, if_pos below_four] at start
    rw [earlyEnd, if_pos small] at finish
    have product := mul_le_mul_of_nonneg_right (show P - 3 ≤ 1 - α by linarith) noise_nonneg
    have bound := mul_le_mul_of_nonneg_left finish (sub_nonneg.mpr floor_lt_one.le)
    exact ⟨start.le, finish, by nlinarith only [product, bound]⟩
  · by_cases middle : P < 4
    · have above : 4 - α < P := lt_of_not_ge small
      have denom_pos : 0 < 2 * (P - 3) := by linarith
      rw [lateEnd, if_pos middle] at start
      rw [earlyEnd, if_neg small, if_pos middle] at finish
      have end_le_half : α * (1 - α) / (2 * (P - 3)) ≤ α / 2 := by
        apply (div_le_iff₀ denom_pos).mpr
        have nonneg := mul_nonneg floor_pos.le (sub_nonneg.mpr above.le)
        nlinarith only [nonneg]
      have product := (le_div_iff₀ denom_pos).mp finish
      exact ⟨start.le, finish.trans end_le_half, by nlinarith only [product]⟩
    · rw [earlyEnd, if_neg small, if_neg middle] at finish
      exact (not_le_of_gt start finish).elim

private theorem reversed_conditions {α P e : ℝ} (floor_lt_one : α < 1) (noise_nonneg : 0 ≤ e)
    (start : earlyEnd α P < e) (finish : e < saturation α P) :
    3 < P ∧ α * (1 - α) ≤ 2 * (P - 3) * e ∧ P * (α * (1 - α)) ≤ 4 * (P - 2) * e ∧
      e ≤ α * (α + P - 2) / 4 := by
  have not_small : ¬ P ≤ 4 - α := by
    intro small
    rw [earlyEnd, if_pos small] at start
    rw [saturation, if_pos small] at finish
    exact (not_lt_of_ge start.le) finish
  have above : 4 - α < P := lt_of_not_ge not_small
  have P_gt_three : 3 < P := by linarith
  have P_pos : 0 < P := by linarith
  have P_sub_one_nonneg : 0 ≤ P - 1 := by linarith
  rw [saturation, if_neg not_small] at finish
  by_cases middle : P < 4
  · rw [earlyEnd, if_neg not_small, if_pos middle] at start
    have denom_pos : 0 < 2 * (P - 3) := by linarith
    have product := (div_lt_iff₀ denom_pos).mp start
    have scaled := mul_le_mul_of_nonneg_left product.le P_pos.le
    have nonneg := mul_nonneg (mul_nonneg P_sub_one_nonneg (sub_nonneg.mpr middle.le)) noise_nonneg
    exact ⟨P_gt_three, by nlinarith only [product], by nlinarith only [scaled, nonneg], finish.le⟩
  · rw [earlyEnd, if_neg not_small, if_neg middle, lateEnd, if_neg middle] at start
    have denom_pos : 0 < 4 * (P - 2) := by linarith
    have product := (div_lt_iff₀ denom_pos).mp start
    have nonneg := mul_nonneg (mul_nonneg P_sub_one_nonneg (sub_nonneg.mpr (le_of_not_gt middle)))
      noise_nonneg
    refine ⟨P_gt_three, ?_, by nlinarith only [product], finish.le⟩
    apply (mul_le_mul_iff_right₀ P_pos).mp
    nlinarith only [product, nonneg]

private theorem saturation_conditions {α P e : ℝ} (floor_pos : 0 < α)
    (noise_ge : saturation α P ≤ e) : α ≤ 2 * e ∧ α * (α + P - 2) ≤ 4 * e := by
  by_cases small : P ≤ 4 - α
  · rw [saturation, if_pos small] at noise_ge
    have nonneg := mul_nonneg floor_pos.le (sub_nonneg.mpr small)
    exact ⟨by linarith only [noise_ge], by nlinarith only [noise_ge, nonneg]⟩
  · rw [saturation, if_neg small] at noise_ge
    have nonneg := mul_nonneg floor_pos.le (sub_nonneg.mpr (le_of_not_ge small))
    exact ⟨by nlinarith only [noise_ge, nonneg], by linarith only [noise_ge]⟩

/-- Select matching lower and upper certificates for all allowed parameters. -/
def certify {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (noise_nonneg : 0 ≤ e) : Certificate α P e (radius α P e) := by
  unfold radius
  split
  next full =>
    obtain ⟨early, late⟩ := saturation_conditions floor_pos full
    exact regimeVI floor_pos floor_lt_one cap early late
  next not_full =>
    split
    next low => exact regimeI floor_pos floor_lt_one cap noise_nonneg low
    next not_low =>
      split
      next calibrated =>
        exact regimeII floor_pos floor_lt_one cap noise_nonneg (le_of_not_ge not_low) calibrated
      next not_calibrated =>
        split
        next late =>
          have start := le_of_not_ge not_calibrated
          obtain ⟨finish, at_cap⟩ := late_conditions floor_pos floor_lt_one start late
          exact regimeIII floor_pos floor_lt_one cap noise_nonneg start finish at_cap
        next not_late =>
          split
          next early =>
            obtain ⟨start, finish, at_cap⟩ :=
              early_conditions floor_pos floor_lt_one noise_nonneg (lt_of_not_ge not_late) early
            exact regimeIV floor_pos floor_lt_one cap noise_nonneg start finish at_cap
          next not_early =>
            obtain ⟨cap_large, early_compatible, late_compatible, finish⟩ :=
              reversed_conditions floor_lt_one noise_nonneg (lt_of_not_ge not_early) (lt_of_not_ge not_full)
            exact regimeV floor_pos floor_lt_one cap_large noise_nonneg early_compatible late_compatible finish

theorem coverage {α P e : ℝ} (floor_pos : 0 < α) (floor_lt_one : α < 1)
    (cap : 1 - α ≤ P) (noise_nonneg : 0 ≤ e) : Nonempty (Certificate α P e (radius α P e)) :=
  ⟨certify floor_pos floor_lt_one cap noise_nonneg⟩

end

end Max.FrozenPatchOneUpdatePhases
