import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FloorForms
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.StrongLimit

/-! A strict model witness yields an eventual factor violation. A finite-order test needs
evaluated errors for both the recovered native-orthogonal field and the feasible stream. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Once the model spaces have been identified, a strict model stream bound transfers to an
eventual violation of the proposed factor on the exact finite native quotient. -/
theorem eventually_refutes_factor_of_model_trial [CompleteSpace E]
    (S N D : ℕ → Submodule ℝ E) (V Z : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [∀ i, (N i).HasOrthogonalProjection]
    [∀ i, (D i).HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hstrong : ∀ f : E, Tendsto (fun i => (S i).starProjection f) atTop (𝓝 (V.starProjection f)))
    (hNS : ∀ i, N i ≤ S i) (hNZ : ∀ i, N i ≤ Z)
    (hD : Monotone D) (exhausts : (⨆ i, D i).topologicalClosure = Z)
    {h z : E} (hV : h ∈ V) (horth : h ∈ (V ⊓ Z)ᗮ) (hne : h ≠ 0) (hz : z ∈ Z)
    {C : ℝ} (hC : 0 < C) (hmargin : ‖h - z‖ ^ 2 < (C ^ 2)⁻¹ * ‖h‖ ^ 2) :
    ∀ᶠ i in atTop, ∃ u ∈ S i ⊓ (N i)ᗮ, u ≠ 0 ∧ C * ‖(D i)ᗮ.starProjection u‖ < ‖u‖ := by
  let u := fun i => nativeTrial (S i) (N i) h
  obtain ⟨hmem, hnonzero, hlim⟩ :=
    nativeTrial_quotient_tendsto_of_exhaustion S N D V Z hstrong hNS hNZ hD exhausts hV horth hne
  have hq : ‖Zᗮ.starProjection h‖ ^ 2 / ‖h‖ ^ 2 < (C ^ 2)⁻¹ :=
    (div_lt_iff₀ (by positivity)).mpr
      ((projection_sq_le_dist_sq Zᗮ h (Z.le_orthogonal_orthogonal hz)).trans_lt hmargin)
  filter_upwards [hnonzero, hlim.eventually_lt_const hq] with i hi hratio
  refine ⟨u i, hmem i, hi, ?_⟩
  have hstrict := (div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hi))).mp hratio
  exact lt_of_not_ge fun hfloor => hstrict.not_ge ((floor_iff_comparison (D i)ᗮ (u i) hC).mpr hfloor)

omit [InnerProductSpace ℝ E] in
/-- The packet's simple rational quotient bound is already strict enough for the factor `421/200`. -/
theorem corner_floor_margin {h z : E} (hne : h ≠ 0)
    (hpacket : ‖h - z‖ ^ 2 ≤ 141 / 625 * ‖h‖ ^ 2) :
    ‖h - z‖ ^ 2 < (((421 : ℝ) / 200) ^ 2)⁻¹ * ‖h‖ ^ 2 :=
  hpacket.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne)))

/-- On a unit model field, `1/4096` in each physical norm is sufficient for a strict finite
refutation of `21/10`, given a feasible stream and a model error at most `19/40`. -/
theorem factor_two_point_one_fails_of_recovery_error (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] {h z u v : E} (hunit : ‖h‖ = 1) (hv : v ∈ Wᗮ)
    (hmodel : ‖h - z‖ ≤ 19 / 40) (hfield : ‖u - h‖ ≤ 1 / 4096)
    (hstream : ‖v - z‖ ≤ 1 / 4096) : (21 / 10 : ℝ) * ‖W.starProjection u‖ < ‖u‖ := by
  have hlow : 1 - 1 / 4096 ≤ ‖u‖ := by
    have htriangle := norm_add_le (h - u) u
    rw [sub_add_cancel, norm_sub_rev h u, hunit] at htriangle
    linarith
  have hproj : ‖W.starProjection u‖ ≤ ‖u - v‖ := by
    have h := W.norm_starProjection_apply_le (u - v)
    rwa [map_sub, W.starProjection_apply_eq_zero_iff.mpr hv, sub_zero] at h
  have hupp : ‖u - v‖ ≤ 19 / 40 + 2 / 4096 := by
    calc
      ‖u - v‖ = ‖(u - h) + (h - z) + (z - v)‖ := congrArg norm (by abel)
      _ ≤ (‖u - h‖ + ‖h - z‖) + ‖v - z‖ := by
        rw [norm_sub_rev v z]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  calc
    (21 / 10 : ℝ) * ‖W.starProjection u‖ ≤ (21 / 10 : ℝ) * (19 / 40 + 2 / 4096) :=
      mul_le_mul_of_nonneg_left (hproj.trans hupp) (by norm_num)
    _ < 1 - 1 / 4096 := by norm_num
    _ ≤ ‖u‖ := hlow

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
