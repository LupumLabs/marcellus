import Navier.HangingFaceFlux.RepairContract.FiniteComparison.BudgetEvidence

/-! Relative source control. A weak source `g ∈ W` with projection `u = P_V g` bounds
`‖u‖²` by `‖g‖ ‖P_W u‖`. A relative tail then gives the comparison, and the scaled source passes
the witness rule on the projected residual `u`. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V W : Submodule ℝ E) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]

private theorem inner_projection_self (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x : E) :
    inner ℝ (K.starProjection x) x = ‖K.starProjection x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← Submodule.inner_starProjection_left_eq_right,
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)]

/-- The source identities `‖u‖² = ⟪u, g⟫ = ⟪P_W u, g⟫` and the bound `‖g‖ ‖P_W u‖`. -/
theorem projection_norm_sq_le_source_mul_weak {u g : E} (hg : g ∈ W)
    (hu : u = V.starProjection g) :
    ‖u‖ ^ 2 = inner ℝ u g ∧ inner ℝ u g = inner ℝ (W.starProjection u) g ∧
      inner ℝ (W.starProjection u) g ≤ ‖g‖ * ‖W.starProjection u‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, inner_projection_self]
  · rw [Submodule.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hg]
  · exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)

/-- The discarded source energy is the Pythagorean defect `‖g‖² - ‖u‖²`. -/
theorem source_norm_sq_split {u g : E} (hu : u = V.starProjection g) :
    ‖g‖ ^ 2 = ‖u‖ ^ 2 + ‖g - u‖ ^ 2 := by
  have h : inner ℝ u g = ‖u‖ ^ 2 := by rw [hu, inner_projection_self]
  rw [norm_sub_sq_real, real_inner_comm, h]
  ring

/-- For every weak lift `g`, `‖u‖⁴ ≤ ‖g‖² ‖P_W u‖²`: where both are defined, the angle
`‖u‖² / ‖P_W u‖²` is at most the lift cost `‖g‖² / ‖u‖²`. -/
theorem ray_factor_le_source_cost {g : E} (hg : g ∈ W) :
    ‖V.starProjection g‖ ^ 4 ≤ ‖g‖ ^ 2 * ‖W.starProjection (V.starProjection g)‖ ^ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := projection_norm_sq_le_source_mul_weak V W hg rfl
  have h := h₁.trans_le (h₂.trans_le h₃)
  rw [show ‖V.starProjection g‖ ^ 4 = (‖V.starProjection g‖ ^ 2) ^ 2 by ring, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h 2

/-- A relative tail `‖g - u‖² ≤ (c² - 1) ‖u‖²` gives `‖u‖ ≤ c ‖P_W u‖`. Only `0 ≤ c` is used;
for `c < 1` the tail forces `u = 0`. The sign is necessary: `Controls.AngleLift.tail_sign_control`
has the tail at `c = -2` and the conclusion false. -/
theorem comparison_of_relative_tail {g : E} (hg : g ∈ W) {c : ℝ} (hc : 0 ≤ c)
    (htail : ‖g - V.starProjection g‖ ^ 2 ≤ (c ^ 2 - 1) * ‖V.starProjection g‖ ^ 2) :
    ‖V.starProjection g‖ ≤ c * ‖W.starProjection (V.starProjection g)‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := projection_norm_sq_le_source_mul_weak V W hg rfl
  have hsplit := source_norm_sq_split V (g := g) rfl
  set u := V.starProjection g
  have hgu : ‖g‖ ≤ c * ‖u‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hc (norm_nonneg _))).2
    rw [mul_pow]
    linarith only [hsplit, htail]
  have hW := norm_nonneg (W.starProjection u)
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hc hW
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_right hgu hW]

/-- A completed square inside `W` bounds the weak energy from below. -/
theorem dualLower_le_weak_sq {ξ h : E} (hh : h ∈ W) :
    dualLower ξ h ≤ ‖W.starProjection ξ‖ ^ 2 := by
  have hpair : inner ℝ ξ h = inner ℝ (W.starProjection ξ) h := by
    rw [Submodule.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hh]
  rw [dualLower, hpair]
  nlinarith [norm_sub_sq_real (W.starProjection ξ) h, sq_nonneg ‖W.starProjection ξ - h‖]

/-- The scaled source `(‖u‖² / ‖g‖²) g` scores `‖u‖⁴ / ‖g‖²` against every target difference
`ξ` with the same weak part as `u`. -/
theorem dualLower_scaled_source {ξ g : E} (hg : g ∈ W)
    (hξ : ξ - V.starProjection g ∈ Wᗮ) :
    dualLower ξ ((‖V.starProjection g‖ ^ 2 / ‖g‖ ^ 2) • g) =
      ‖V.starProjection g‖ ^ 4 / ‖g‖ ^ 2 := by
  set u := V.starProjection g
  have hpair : inner ℝ ξ g = ‖u‖ ^ 2 := by
    have h0 : inner ℝ (ξ - u) g = 0 := Submodule.inner_left_of_mem_orthogonal hg hξ
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [h0, (projection_norm_sq_le_source_mul_weak V W hg rfl).1]
  rw [dualLower, real_inner_smul_right, hpair, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rcases eq_or_ne ‖g‖ 0 with h0 | hne
  · simp [h0]
  · field_simp
    ring

/-- The relative tail passes the witness rule with the scaled source, for the projected residual
`‖P_V g‖²`. Applying it to a submitted candidate needs the candidate's actual mismatch to equal
that residual; `htarget` in `minimumError_le_of_relative_tail` gives this for the native optimum.
See `Controls.ResidualIdentification.tail_witness_needs_residual_identification`. -/
theorem relative_tail_witness_check {ξ g : E} (hg : g ∈ W) (hξ : ξ - V.starProjection g ∈ Wᗮ)
    {c : ℝ} (htail : ‖g - V.starProjection g‖ ^ 2 ≤ (c ^ 2 - 1) * ‖V.starProjection g‖ ^ 2) :
    (‖V.starProjection g‖ ^ 2 / ‖g‖ ^ 2) • g ∈ W ∧
      ‖V.starProjection g‖ ^ 2 ≤
        c ^ 2 * dualLower ξ ((‖V.starProjection g‖ ^ 2 / ‖g‖ ^ 2) • g) := by
  refine ⟨W.smul_mem _ hg, ?_⟩
  rw [dualLower_scaled_source V W hg hξ]
  have hsplit := source_norm_sq_split V (g := g) rfl
  set u := V.starProjection g
  have hcost : ‖g‖ ^ 2 ≤ c ^ 2 * ‖u‖ ^ 2 := by linarith only [hsplit, htail]
  rcases eq_or_ne ‖g‖ 0 with h0 | hne
  · have hu : ‖u‖ ^ 2 = 0 := by
      have := sq_nonneg ‖g - u‖
      rw [h0] at hsplit
      linarith only [hsplit, sq_nonneg ‖u‖, this]
    rw [hu]
    positivity
  · have hg2 : 0 < ‖g‖ ^ 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hg2]
    nlinarith [mul_le_mul_of_nonneg_left hcost (sq_nonneg ‖u‖)]

/-- Native and weak optima of one target whose difference is `u = P_V g` plus a native field.
The relative tail gives `M_N ≤ c M_Z`; `0 ≤ c` is necessary as in `comparison_of_relative_tail`. -/
theorem minimumError_le_of_relative_tail (N Z : Submodule ℝ E)
    [N.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    (hNV : N ≤ V) (hNW : N ≤ Wᗮ) (hZW : Z ≤ Wᗮ) {a q g : E} (hg : g ∈ W)
    (htarget : q - a - V.starProjection g ∈ N) {c : ℝ} (hc : 0 ≤ c)
    (htail : ‖g - V.starProjection g‖ ^ 2 ≤ (c ^ 2 - 1) * ‖V.starProjection g‖ ^ 2) :
    minimumError N a q = ‖V.starProjection g‖ ∧ minimumError N a q ≤ c * minimumError Z a q := by
  have hun : V.starProjection g ∈ Nᗮ := by
    refine (Submodule.mem_orthogonal' N _).mpr fun m hm => ?_
    rw [Submodule.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr (hNV hm)]
    exact Submodule.inner_right_of_mem_orthogonal hg (hNW hm)
  set u := V.starProjection g
  set n := q - a - u with hn_def
  have hsum : q - a = u + n := by
    rw [hn_def]
    abel
  have hnative : minimumError N a q = ‖u‖ := by
    rw [minimumError, affineMinimizer_residual, hsum, map_add,
      N.starProjection_apply_eq_zero_iff.mpr hun, N.starProjection_eq_self_iff.mpr htarget]
    simp
  have hweak : ‖W.starProjection u‖ ≤ minimumError Z a q := by
    have hz : W.starProjection (Z.starProjection (q - a)) = 0 :=
      W.starProjection_apply_eq_zero_iff.mpr (hZW (Z.starProjection_apply_mem _))
    have hn : W.starProjection n = 0 := W.starProjection_apply_eq_zero_iff.mpr (hNW htarget)
    rw [minimumError, affineMinimizer_residual]
    calc ‖W.starProjection u‖ = ‖W.starProjection (q - a - Z.starProjection (q - a))‖ := by
          rw [map_sub, hz, sub_zero, hsum, map_add, hn, add_zero]
      _ ≤ _ := W.norm_starProjection_apply_le _
  refine ⟨hnative, ?_⟩
  rw [hnative]
  exact (comparison_of_relative_tail V W hg hc htail).trans
    (mul_le_mul_of_nonneg_left hweak hc)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage
