import Max.Hypotheses.PolyMax.Offplane.Side.Place

/-! # The perpendicular wall and its three signed atoms

The line of the marked sites and the plane normal span a wall. Orthogonal
coordinates give a global estimate on its signed edge weights. Stewart's
identity expresses each squared distance to the wall as the sum of its atoms.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The point of the wall of coordinates σ: the midpoint of sites k and l, plus σ.1 times
half the displacement from site k to site l, plus σ.2 times v. -/
def wall (p : Fin n → Space) (k l : Fin n) (v : Space) (σ : ℝ × ℝ) : Space :=
  (1 / 2 : ℝ) • (p k + p l) + (σ.1 / 2) • (p l - p k) + σ.2 • v

/-- The three atoms of the point of the wall of coordinates σ at a point x: (1 - σ.1) / 2
times the squared distance from x to site k, (1 + σ.1) / 2 times the squared distance from x
to site l, and (σ.1² - 1) ‖p l - p k‖² / 4 + σ.2². -/
def atoms (p : Fin n → Space) (k l : Fin n) (x : Space) (σ : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(1 - σ.1) / 2 * dist x (p k) ^ 2, (1 + σ.1) / 2 * dist x (p l) ^ 2,
    (σ.1 ^ 2 - 1) * ‖p l - p k‖ ^ 2 / 4 + σ.2 ^ 2]

/-- The edge weight of atoms i and j of the point of the wall of coordinates σ at a point x:
the product of the two atoms over the fifth power of the distance from x to that point of
the wall. -/
def edge (p : Fin n → Space) (k l : Fin n) (v x : Space) (σ : ℝ × ℝ) (i j : Fin 3) : ℝ :=
  atoms p k l x σ i * atoms p k l x σ j / dist x (wall p k l v σ) ^ 5

/-- The three ratios of a base point x and a tip x': the distance from x to site k over that
from x' to site k, the same for site l, and 1. -/
def ratio (p : Fin n → Space) (k l : Fin n) (x x' : Space) : Fin 3 → ℝ :=
  ![dist x (p k) / dist x' (p k), dist x (p l) / dist x' (p l), 1]

/-! ## The frame of the plane, the wall and the normal -/

/-- The point of the wall is a continuous function of its coordinates. -/
theorem wall_continuous : Continuous (wall p k l v) := by
  unfold wall
  fun_prop

/-- The point of coordinates z, lifted by t v, minus the point of the wall of coordinates
σ. -/
theorem lift_sub_wall (z : ℝ × ℝ) (t : ℝ) (σ : ℝ × ℝ) :
    place p k l e z + t • v - wall p k l v σ =
      ((z.1 - σ.1) / 2) • (p l - p k) + z.2 • e + (t - σ.2) • v := by
  unfold place wall
  module

private theorem frame_norm_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (a c d : ℝ) :
    ‖a • (p l - p k) + c • e + d • v‖ ^ 2 =
      a ^ 2 * ‖p l - p k‖ ^ 2 + c ^ 2 * ‖e‖ ^ 2 + d ^ 2 := by
  rw [norm_add_sq_real, norm_combo_sq perp, real_inner_comm, real_inner_smul_left,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right, level,
    level, hve, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv]
  ring

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e orthogonal to v and to
p l - p k, the squared distance from the point of coordinates z lifted by t v to the point
of the wall of coordinates σ. -/
theorem dist_lift_wall_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) (t : ℝ) (σ : ℝ × ℝ) :
    dist (place p k l e z + t • v) (wall p k l v σ) ^ 2 =
      ((z.1 - σ.1) / 2) ^ 2 * ‖p l - p k‖ ^ 2 + z.2 ^ 2 * ‖e‖ ^ 2 + (t - σ.2) ^ 2 := by
  rw [dist_eq_norm, lift_sub_wall, frame_norm_sq hv level hve perp]

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e orthogonal to v and to
p l - p k, the squared distance from the point of coordinates z to the point of the wall of
coordinates σ. -/
theorem dist_place_wall_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z σ : ℝ × ℝ) :
    dist (place p k l e z) (wall p k l v σ) ^ 2 =
      ((z.1 - σ.1) / 2) ^ 2 * ‖p l - p k‖ ^ 2 + z.2 ^ 2 * ‖e‖ ^ 2 + σ.2 ^ 2 := by
  simpa using dist_lift_wall_sq hv level hve perp z 0 σ

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e orthogonal to v and to
p l - p k, the squared distance between the points of coordinates z and z₀ lifted by t v
and t₀ v. -/
theorem dist_lift_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z z₀ : ℝ × ℝ) (t t₀ : ℝ) :
    dist (place p k l e z + t • v) (place p k l e z₀ + t₀ • v) ^ 2 =
      ((z.1 - z₀.1) / 2) ^ 2 * ‖p l - p k‖ ^ 2 + (z.2 - z₀.2) ^ 2 * ‖e‖ ^ 2 + (t - t₀) ^ 2 := by
  rw [dist_eq_norm, show place p k l e z + t • v - (place p k l e z₀ + t₀ • v) =
    ((z.1 - z₀.1) / 2) • (p l - p k) + (z.2 - z₀.2) • e + (t - t₀) • v by
      unfold place
      module, frame_norm_sq hv level hve perp]

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l and e
nonzero and orthogonal to v and to p l - p k, every point x of space is the point of some
coordinates lifted by a multiple of v. -/
theorem lift_surj (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (x : Space) :
    ∃ (z : ℝ × ℝ) (t : ℝ), place p k l e z + t • v = x := by
  let t := ⟪v, x⟫ - b
  have on : ⟪v, x - t • v⟫ = b := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    unfold t
    ring
  obtain ⟨z, hz⟩ := place_surj hv level kl hve perp e0 on
  exact ⟨z, t, by rw [hz, sub_add_cancel]⟩

/-- For e orthogonal to v and to p l - p k, the inner product of e with the point of
coordinates z lifted by t v, minus site k, is z.2 ‖e‖². -/
theorem lift_side (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) (t : ℝ) :
    ⟪e, place p k l e z + t • v - p k⟫ = z.2 * ‖e‖ ^ 2 := by
  rw [add_sub_right_comm, inner_add_right, place_side perp, real_inner_smul_right,
    real_inner_comm v e, hve, mul_zero, add_zero]

private theorem wall_perp (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (σ : ℝ × ℝ) :
    ⟪e, wall p k l v σ - p k⟫ = 0 := by
  change ⟪e, place p k l v σ - p k⟫ = 0
  rw [place_sub_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    perp, real_inner_comm v e, hve]
  ring

/-- For e orthogonal to v and to p l - p k, the inner product of e with y - p k over ‖e‖ is
at most the distance from y to every point of the wall. -/
theorem height_le_dist (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (y : Space)
    (σ : ℝ × ℝ) : ⟪e, y - p k⟫ / ‖e‖ ≤ dist y (wall p k l v σ) := by
  by_cases he : e = 0
  · simp [he, dist_nonneg]
  rw [div_le_iff₀ (norm_pos_iff.mpr he), mul_comm, dist_eq_norm]
  have hh := wall_perp hve perp σ
  rw [← sub_zero ⟪e, y - p k⟫, ← hh, ← inner_sub_right, sub_sub_sub_cancel_right]
  exact real_inner_le_norm _ _

/-- For e orthogonal to v and to p l - p k, a point y with ⟪e, y - p k⟫ ≠ 0 is no point of
the wall. -/
theorem ne_wall (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) {y : Space}
    (off : ⟪e, y - p k⟫ ≠ 0) (σ : ℝ × ℝ) : y ≠ wall p k l v σ := by
  rintro rfl
  exact off (wall_perp hve perp σ)

/-! ## Stewart and the ratios -/

/-- The identity of Stewart. For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e
orthogonal to v and to p l - p k, the three atoms of the point of the wall of coordinates σ
at the point of coordinates z sum to the squared distance between the two points. -/
theorem stewart (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z σ : ℝ × ℝ) :
    ∑ i, atoms p k l (place p k l e z) σ i =
      dist (place p k l e z) (wall p k l v σ) ^ 2 := by
  rw [dist_place_wall_sq hv level hve perp]
  simp [Fin.sum_univ_three, atoms, dist_eq_norm, place_sub_left, place_sub_right,
    norm_combo_sq perp]
  ring

/-- For e nonzero and orthogonal to p l - p k and z, z' in the upper half-plane, the three
ratios of the points of z and z' are positive. -/
theorem ratio_pos (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z z' : ℝ × ℝ}
    (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) (i : Fin 3) :
    0 < ratio p k l (place p k l e z) (place p k l e z') i := by
  obtain ⟨hk, hl⟩ := place_ne_marked perp e0 hz
  obtain ⟨hk', hl'⟩ := place_ne_marked perp e0 hz'
  fin_cases i
  · exact div_pos (dist_pos.mpr hk) (dist_pos.mpr hk')
  · exact div_pos (dist_pos.mpr hl) (dist_pos.mpr hl')
  · exact one_pos

/-- For e nonzero and orthogonal to p l - p k, z in the upper half-plane and any z', an atom
at the point of z times the inverse square of the ratio of the points of z and z' is the
atom at the point of z'. -/
theorem atoms_ratio (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (z' σ : ℝ × ℝ) (i : Fin 3) :
    atoms p k l (place p k l e z) σ i *
        (ratio p k l (place p k l e z) (place p k l e z') i)⁻¹ ^ 2 =
      atoms p k l (place p k l e z') σ i := by
  obtain ⟨hk, hl⟩ := place_ne_marked perp e0 hz
  have h₁ := (dist_pos.mpr hk).ne'
  have h₂ := (dist_pos.mpr hl).ne'
  fin_cases i <;> simp [atoms, ratio, inv_div] <;> field_simp

/-! ## The edge weights along the wall -/

/-- For e nonzero and orthogonal to v and to p l - p k and z in the upper half-plane, each
edge weight at the point of z is a continuous function of the coordinates σ of the point of
the wall. -/
theorem edge_continuous (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (i j : Fin 3) :
    Continuous fun σ => edge p k l v (place p k l e z) σ i j := by
  have side : ⟪e, place p k l e z - p k⟫ ≠ 0 := by
    rw [place_side perp]
    exact (mul_pos hz (by positivity)).ne'
  have ha (a : Fin 3) : Continuous fun σ => atoms p k l (place p k l e z) σ a := by
    fin_cases a <;> simp [atoms] <;> fun_prop
  exact ((ha i).mul (ha j)).div ((continuous_const.dist wall_continuous).pow 5)
    (fun σ => pow_ne_zero _ (dist_pos.mpr (ne_wall hve perp side σ)).ne')

private theorem weight_lower {κ d h a : ℝ} (hk : 0 < κ) (hd : κ ≤ d / 8)
    (hh : κ ≤ h / (1 + 2 * a ^ 2)) (hu : κ ≤ 1) (s t : ℝ) :
    κ * (1 + s ^ 2 + t ^ 2) ≤ ((a - s) / 2) ^ 2 * d + h + t ^ 2 := by
  have hs : s ^ 2 ≤ 2 * (a - s) ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (s - 2 * a)]
  have h' := (le_div_iff₀ (by positivity : 0 < 1 + 2 * a ^ 2)).mp hh
  linarith only [mul_le_mul_of_nonneg_left hs hk.le,
    mul_le_mul_of_nonneg_right hd (sq_nonneg (a - s)), h',
    mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

private theorem weight_upper (p : Fin n → Space) (k l : Fin n) (x : Space)
    (σ : ℝ × ℝ) (i : Fin 3) :
    |atoms p k l x σ i| ≤
      max (max (dist x (p k) ^ 2) (dist x (p l) ^ 2)) (‖p l - p k‖ ^ 2 / 4 + 1) *
        (1 + σ.1 ^ 2 + σ.2 ^ 2) := by
  have hn : 0 ≤ 1 + σ.1 ^ 2 + σ.2 ^ 2 := by positivity
  have hs : |(1 - σ.1) / 2| ≤ 1 + σ.1 ^ 2 + σ.2 ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (σ.1 + 1), sq_nonneg (σ.1 - 1), sq_nonneg σ.2]
  have ht : |(1 + σ.1) / 2| ≤ 1 + σ.1 ^ 2 + σ.2 ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (σ.1 + 1), sq_nonneg (σ.1 - 1), sq_nonneg σ.2]
  fin_cases i
  · change |(1 - σ.1) / 2 * dist x (p k) ^ 2| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (dist x (p k))), mul_comm]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hs (abs_nonneg _)
      (by positivity)
  · change |(1 + σ.1) / 2 * dist x (p l) ^ 2| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (dist x (p l))), mul_comm]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) ht (abs_nonneg _)
      (by positivity)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
    simp [atoms]
    apply abs_le.mpr
    constructor <;> linarith only [sq_nonneg σ.1, sq_nonneg σ.2, sq_nonneg ‖p l - p k‖,
      mul_nonneg (sq_nonneg σ.1) (sq_nonneg ‖p l - p k‖),
      mul_nonneg (sq_nonneg σ.2) (sq_nonneg ‖p l - p k‖)]

private theorem quotient_bound {κ M N D a c : ℝ} (hk : 0 < κ) (hn : 1 ≤ N)
    (hd : 0 ≤ D) (hl : κ * N ≤ D ^ 2) (ha : |a| ≤ M * N) (hc : |c| ≤ M * N) :
    |a * c / D ^ 5| ≤ M ^ 2 / (κ ^ 2 * Real.sqrt κ) := by
  have hn' : 0 < N := lt_of_lt_of_le one_pos hn
  have hs : Real.sqrt κ ≤ D :=
    (Real.sqrt_le_iff).mpr ⟨hd, (le_mul_of_one_le_right hk.le hn).trans hl⟩
  have hl' : (κ * N) ^ 2 * Real.sqrt κ ≤ D ^ 5 := by
    calc
      _ ≤ (D ^ 2) ^ 2 * D :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) hs (by positivity) (by positivity)
      _ = D ^ 5 := by ring
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hd _)]
  calc
    _ ≤ (M * N) ^ 2 / ((κ * N) ^ 2 * Real.sqrt κ) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hl'
      rw [sq]
      exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
    _ = _ := by field_simp

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, and z in the upper half-plane, each edge weight at the
point of z is bounded over the wall. -/
theorem edge_bound (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (i j : Fin 3) :
    ∃ C : ℝ, ∀ σ, |edge p k l v (place p k l e z) σ i j| ≤ C := by
  let d := ‖p l - p k‖ ^ 2
  let h := z.2 ^ 2 * ‖e‖ ^ 2
  let κ := min (d / 8) (min (h / (1 + 2 * z.1 ^ 2)) 1)
  have hk : 0 < κ := by
    have hd := sub_ne_zero.mpr (Ne.symm kl)
    have hz' : 0 < z.2 := hz
    unfold κ d h
    positivity
  have low := weight_lower hk (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  let x := place p k l e z
  let M := max (max (dist x (p k) ^ 2) (dist x (p l) ^ 2)) (d / 4 + 1)
  refine ⟨M ^ 2 / (κ ^ 2 * Real.sqrt κ), fun σ => ?_⟩
  apply quotient_bound hk (N := 1 + σ.1 ^ 2 + σ.2 ^ 2)
    (by linarith [sq_nonneg σ.1, sq_nonneg σ.2]) dist_nonneg _
    (weight_upper p k l x σ i) (weight_upper p k l x σ j)
  rw [dist_place_wall_sq hv level hve perp]
  exact low σ.1 σ.2

end
end Max.Hypotheses.PolyMax.Offplane.Side
