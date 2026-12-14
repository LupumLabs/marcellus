import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor

/-! A conforming detector `T ≤ X` misses a nonnegative part of the weak energy. A feasible
gradient and stream pair bounds that part from above, and positive-form Cauchy-Schwarz
bounds the missed cross term by the two missed diagonal energies. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T X : Submodule ℝ E} [T.HasOrthogonalProjection] [X.HasOrthogonalProjection]

private theorem detector_factor (hT : T ≤ X) (u : E) :
    T.starProjection (X.starProjection u) = T.starProjection u :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hT) u

/-- The detector error is the part of the weak projection orthogonal to the detector. -/
theorem detector_error_eq (hT : T ≤ X) (u : E) :
    X.starProjection u - T.starProjection u = Tᗮ.starProjection (X.starProjection u) := by
  rw [Submodule.starProjection_orthogonal_val, detector_factor hT]

theorem detector_error_sq (hT : T ≤ X) (u : E) :
    ‖X.starProjection u - T.starProjection u‖ ^ 2 =
      ‖X.starProjection u‖ ^ 2 - ‖T.starProjection u‖ ^ 2 := by
  have h := T.norm_sq_eq_add_norm_sq_starProjection (X.starProjection u)
  rw [detector_factor hT] at h
  rw [detector_error_eq hT]
  linarith

/-- Any detector gradient `g` and weak stream `z` bound the missed weak energy with constant one. -/
theorem complementary_witness_upper (hT : T ≤ X) {g z : E} (hg : g ∈ T) (hz : z ∈ Xᗮ)
    (u : E) : ‖X.starProjection u - T.starProjection u‖ ^ 2 ≤ ‖u - g - z‖ ^ 2 := by
  have hX : X.starProjection (u - g - z) = X.starProjection u - g := by
    rw [map_sub, map_sub, X.starProjection_eq_self_iff.mpr (hT hg),
      (X.starProjection_apply_eq_zero_iff).2 hz, sub_zero]
  have hTo : Tᗮ.starProjection (X.starProjection u - g) =
      X.starProjection u - T.starProjection u := by
    rw [map_sub, (Tᗮ.starProjection_apply_eq_zero_iff).2 (T.le_orthogonal_orthogonal hg),
      sub_zero, detector_error_eq hT]
  have h1 := X.norm_starProjection_apply_le (u - g - z)
  have h2 := Tᗮ.norm_starProjection_apply_le (X.starProjection u - g)
  rw [hX] at h1
  rw [hTo] at h2
  exact pow_le_pow_left₀ (norm_nonneg _) (h2.trans h1) 2

/-- The detector error is unchanged by a shift in the weak streams, in particular by the
native kernel projection at any order. -/
theorem detector_error_shift_invariant (hT : T ≤ X) {z : E} (hz : z ∈ Xᗮ) (u : E) :
    X.starProjection (u - z) - T.starProjection (u - z) =
      X.starProjection u - T.starProjection u := by
  rw [map_sub, map_sub, (X.starProjection_apply_eq_zero_iff).2 hz,
    (T.starProjection_apply_eq_zero_iff).2 (Submodule.orthogonal_le hT hz), sub_zero, sub_zero]

/-- One paired witness on an old field with factor two bounds the detector core error by
`4ε` at every order whose native kernel lies in the weak streams. -/
theorem uniform_core_error (hT : T ≤ X) (Zk : Submodule ℝ E) [Zk.HasOrthogonalProjection]
    (hkernel : Zk ≤ Xᗮ) {v g z : E} (hg : g ∈ T) (hz : z ∈ Xᗮ) {ε : ℝ} (hε : 0 ≤ ε)
    (hold : ‖v‖ ^ 2 ≤ 4 * ‖X.starProjection v‖ ^ 2)
    (hres : ‖v - g - z‖ ^ 2 ≤ ε * ‖v‖ ^ 2) :
    ‖X.starProjection (v - Zk.starProjection v)‖ ^ 2 -
        ‖T.starProjection (v - Zk.starProjection v)‖ ^ 2 ≤
      4 * ε * ‖v - Zk.starProjection v‖ ^ 2 := by
  have hk := hkernel (Zk.starProjection_apply_mem v)
  have hshift : X.starProjection (v - Zk.starProjection v) = X.starProjection v := by
    rw [map_sub, (X.starProjection_apply_eq_zero_iff).2 hk, sub_zero]
  rw [← detector_error_sq hT, detector_error_shift_invariant hT hk]
  have hw := complementary_witness_upper hT hg hz v
  have hx := norm_sq_projection_le X (v - Zk.starProjection v)
  rw [hshift] at hx
  nlinarith

/-- Positive-form Cauchy-Schwarz for the projection difference `P_X - P_T`. -/
theorem cross_enclosure_form (hT : T ≤ X) (x y : E) :
    (inner ℝ (X.starProjection x) y - inner ℝ (T.starProjection x) y) ^ 2 ≤
      (‖X.starProjection x‖ ^ 2 - ‖T.starProjection x‖ ^ 2) *
        (‖X.starProjection y‖ ^ 2 - ‖T.starProjection y‖ ^ 2) := by
  rw [← inner_sub_left, ← detector_error_sq hT, ← detector_error_sq hT]
  have hmem : X.starProjection x - T.starProjection x ∈ X :=
    X.sub_mem (X.starProjection_apply_mem x) (hT (T.starProjection_apply_mem x))
  have hpair : inner ℝ (X.starProjection x - T.starProjection x) y =
      inner ℝ (X.starProjection x - T.starProjection x)
        (X.starProjection y - T.starProjection y) := by
    rw [detector_error_eq hT x, detector_error_eq hT y, inner_projection_projection,
      ← detector_error_eq hT x, ← X.inner_starProjection_left_eq_right,
      X.starProjection_eq_self_iff.mpr hmem]
  rw [hpair]
  exact inner_sq_le_norm_sq_mul _ _

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
