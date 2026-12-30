import Max.Hypotheses.PolyMax.Index.Signed.Reflection
import Max.Hypotheses.PolyMax.Index.Degree
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Index correction at infinity

For a field pointing into a fixed half-space or its radial half-turn near
infinity, insert a single extra positive zero before switching to the
identity. This reduces its signed count to the usual index theorem.
-/

namespace Max.Hypotheses.PolyMax.Index

open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {F : Space → Space} {P : Space} {R : ℝ}

/-- A comparison field with one positive zero supplies the missing degree.
Interpolate where both fields pair positively with the same test vector. -/
private theorem compactify_aux {A : Space} {E T : Space → Space}
    (smooth : ContDiff ℝ 2 F) (pos : 0 < R) (hA : ‖A‖ = R + 2)
    (he : ContDiff ℝ 2 E) (extra : ∀ x, x ≠ 0 → (E x = 0 ↔ x = -A))
    (reg : 0 < (fderiv ℝ E (-A)).det)
    (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪T x, F x⟫)
    (test : ∀ x, x ≠ 0 → ‖x‖ < ‖A‖ → 0 < ⟪T x, E x⟫)
    (radial : ∀ x, ‖A‖ < ‖x‖ → 0 < ⟪x, E x⟫) :
    ∃ (g : Space → Space) (z : Space), ContDiff ℝ 2 g ∧ HasCompactSupport (g - id) ∧
      F z ≠ 0 ∧ (∀ x, g x = 0 ↔ x = z ∨ F x = 0) ∧ 0 < (fderiv ℝ g z).det ∧
      ∀ x, F x = 0 → g =ᶠ[𝓝 x] F := by
  let b : ContDiffBump (0 : Space) := ⟨R, R + 1, pos, by linarith⟩
  let H := fun x => b x • F x + (1 - b x) • E x
  have hg : ContDiff ℝ 2 H := by
    have hb : ContDiff ℝ 2 (b : Space → ℝ) := b.contDiff (n := 2)
    exact (hb.smul smooth).add ((contDiff_const.sub hb).smul he)
  have inside (x : Space) (hx : ‖x‖ < R) : H =ᶠ[𝓝 x] F := by
    have mem : x ∈ Metric.ball (0 : Space) b.rIn := by
      rwa [Metric.mem_ball, dist_zero_right]
    filter_upwards [b.eventuallyEq_one_of_mem_ball mem] with y hy
    change b y = 1 at hy
    simp [H, hy]
  have outside (x : Space) (hx : R + 1 < ‖x‖) : H x = E x := by
    have hz : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    simp [H, hz]
  have annulus (x : Space) (lo : R ≤ ‖x‖) (hi : ‖x‖ ≤ R + 1) : H x ≠ 0 := by
    have f := out x lo
    have e := test x (norm_pos_iff.mp (pos.trans_le lo)) (by linarith)
    have ht : 0 < ⟪T x, H x⟫ := by
      unfold H
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      by_cases he : b x = 1
      · simpa [he] using f
      exact add_pos_of_nonneg_of_pos (mul_nonneg b.nonneg f.le)
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne b.le_one he)) e)
    exact fun h => by simp [h] at ht
  have near (x : Space) (hx : F x = 0) : ‖x‖ < R := by
    by_contra! ge
    have ho := out x ge
    simp [hx] at ho
  have zeros (x : Space) : H x = 0 ↔ x = -A ∨ F x = 0 := by
    by_cases hx : ‖x‖ < R
    · have ne : x ≠ -A := by
        rintro rfl
        rw [norm_neg, hA] at hx
        linarith
      rw [(inside x hx).eq_of_nhds, or_iff_right ne]
    have lo := le_of_not_gt hx
    rw [or_iff_left (mt (near x) hx)]
    by_cases hi : R + 1 < ‖x‖
    · rw [outside x hi, extra x (norm_pos_iff.mp (pos.trans_le lo))]
    exact iff_of_false (annulus x lo (le_of_not_gt hi)) (fun he => by
      rw [he, norm_neg, hA] at hi
      linarith)
  obtain ⟨g, h, compact, eq, germ⟩ := compactify_outward hg (R := R + 3) (by linarith)
    (fun x hx => by rw [outside x (by linarith)]; exact radial x (by linarith))
  refine ⟨g, -A, h, compact, ?_, fun x => (eq x).trans (zeros x), ?_, ?_⟩
  · intro hz
    have hlt := near _ hz
    rw [norm_neg, hA] at hlt
    linarith
  · have ext : H =ᶠ[𝓝 (-A)] E := by
      have ge : R + 1 < ‖-A‖ := by rw [norm_neg, hA]; linarith
      exact (continuous_norm.continuousAt.eventually (lt_mem_nhds ge)).mono outside
    rw [(germ _ ((zeros _).mpr (Or.inl rfl))).fderiv_eq, ext.fderiv_eq]
    exact reg
  · exact fun x hx => (germ _ ((zeros x).mpr (Or.inr hx))).trans (inside x (near x hx))

/-- In the dipole case the price of compactification is one extra
positive zero. The original map is unchanged near all of its zeros. -/
theorem compactify_dipole (smooth : ContDiff ℝ 2 F) (hp : P ≠ 0) (pos : 0 < R)
    (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪turn x P, F x⟫) :
    ∃ (g : Space → Space) (z : Space), ContDiff ℝ 2 g ∧ HasCompactSupport (g - id) ∧
      F z ≠ 0 ∧ (∀ x, g x = 0 ↔ x = z ∨ F x = 0) ∧ 0 < (fderiv ℝ g z).det ∧
      ∀ x, F x = 0 → g =ᶠ[𝓝 x] F := by
  let c := (R + 2) / ‖P‖
  have hc : 0 < c := div_pos (by linarith) (norm_pos_iff.mpr hp)
  let A := c • P
  have hA : ‖A‖ = R + 2 := by
    rw [show A = c • P from rfl, norm_smul, Real.norm_of_nonneg hc.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)
  have hn : -A ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (by rw [hA]; linarith))
  refine compactify_aux (T := fun x => turn x A) smooth pos hA (contDiff_exterior A)
    (fun _ hx => exterior_zero hx A) ?_ ?_
    (fun _ hx h => exterior_inward_test hx h) (fun _ h => exterior_outward h)
  · rw [exterior_deriv]
    exact turn_det_pos hn
  · intro x lo
    rw [show A = c • P from rfl, map_smul, real_inner_smul_left]
    exact mul_pos hc (out x lo)

/-- A field pointing into a fixed open half-space near infinity has
the same correction, using translation instead of a half-turn. -/
theorem compactify_halfspace (smooth : ContDiff ℝ 2 F) (hp : P ≠ 0) (pos : 0 < R)
    (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪F x, P⟫) :
    ∃ (g : Space → Space) (z : Space), ContDiff ℝ 2 g ∧ HasCompactSupport (g - id) ∧
      F z ≠ 0 ∧ (∀ x, g x = 0 ↔ x = z ∨ F x = 0) ∧ 0 < (fderiv ℝ g z).det ∧
      ∀ x, F x = 0 → g =ᶠ[𝓝 x] F := by
  let c := (R + 2) / ‖P‖
  have hc : 0 < c := div_pos (by linarith) (norm_pos_iff.mpr hp)
  let A := c • P
  have hA : ‖A‖ = R + 2 := by
    rw [show A = c • P from rfl, norm_smul, Real.norm_of_nonneg hc.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)
  refine compactify_aux (T := fun _ => A) (E := fun x => x + A) smooth pos hA
    (contDiff_id.add contDiff_const) (fun _ _ => add_eq_zero_iff_eq_neg) ?_ ?_
    (fun x _ h => by rw [add_comm x A]; exact inner_add_pos h) (fun _ h => inner_add_pos h)
  · have d : HasFDerivAt (fun x => x + A) (ContinuousLinearMap.id ℝ Space) (-A) :=
      (hasFDerivAt_id (-A)).add_const A
    rw [d.fderiv]
    change 0 < LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space)
    simp
  · intro x lo
    rw [show A = c • P from rfl, real_inner_smul_left, real_inner_comm]
    exact mul_pos hc (out x lo)

theorem det_scale (c : ℝ) (L : Space →L[ℝ] Space) : (c • L).det = c ^ 3 * L.det := by
  change LinearMap.det (c • L.toLinearMap) = _
  rw [LinearMap.det_smul, show Module.finrank ℝ Space = 3 by simp [Space]]

theorem orientation_scale (c : ℝ) (L : Space →L[ℝ] Space) :
    orientation (c • L).det = orientation c * orientation L.det := by
  rw [det_scale]
  rcases lt_trichotomy c 0 with h | h | h
  · have hn := (show Odd 3 by decide).pow_neg h
    simp [orientation, h, h.not_gt, mul_neg_iff, mul_pos_iff, hn, hn.not_gt]
  · simp [orientation, h]
  · have hp := pow_pos h 3
    simp [orientation, h, h.not_gt, mul_neg_iff, hp, hp.not_gt]

/-- The sign of the radial test determines the index at infinity. -/
theorem signed_count_radial (smooth : ContDiff ℝ 2 F) {c : ℝ} (hc : c ≠ 0)
    (pos : 0 < R) (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪x, c • F x⟫)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ F x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ F x)) :
    ∑ x ∈ s, orientation (fderiv ℝ F x).det = orientation c := by
  obtain ⟨g, hg, compact, eq, near⟩ := compactify_outward (F := c • F)
    ((contDiff_const (c := c)).smul smooth) pos out
  have zero (x) : x ∈ s ↔ g x = 0 := by
    rw [zeros, eq, Pi.smul_apply, smul_eq_zero, or_iff_right hc]
  have der (x) (hx : x ∈ s) : fderiv ℝ g x = c • fderiv ℝ F x := by
    rw [(near x ((eq x).mp ((zero x).mp hx))).fderiv_eq,
      fderiv_const_smul (smooth.differentiable (by norm_num) x)]
  have reg (x) (hx : x ∈ s) : Function.Bijective (fderiv ℝ g x) := by
    rw [← det_ne_iff_bijective, der x hx, det_scale]
    exact mul_ne_zero (pow_ne_zero _ hc) ((det_ne_iff_bijective _).mpr (regular x hx))
  have h : orientation c * (∑ x ∈ s, orientation (fderiv ℝ F x).det) = 1 := by
    rw [← signed_count hg compact s zero reg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [der x hx, orientation_scale]
  rcases hc.lt_or_gt with hneg | hpos
  · simp [orientation, hneg, hneg.not_gt] at h ⊢
    linarith
  · simpa [orientation, hpos, hpos.not_gt] using h

private theorem signed_count_correction (correction :
    ∃ (g : Space → Space) (z : Space), ContDiff ℝ 2 g ∧ HasCompactSupport (g - id) ∧
      F z ≠ 0 ∧ (∀ x, g x = 0 ↔ x = z ∨ F x = 0) ∧ 0 < (fderiv ℝ g z).det ∧
      ∀ x, F x = 0 → g =ᶠ[𝓝 x] F)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ F x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ F x)) :
    ∑ x ∈ s, orientation (fderiv ℝ F x).det = 0 := by
  classical
  obtain ⟨g, z, hg, compact, ne, eq, hz, near⟩ := correction
  have zero (x) : x ∈ insert z s ↔ g x = 0 := by rw [Finset.mem_insert, zeros, eq]
  have der (x) (hx : x ∈ s) : fderiv ℝ g x = fderiv ℝ F x :=
    (near x ((zeros x).mp hx)).fderiv_eq
  have reg (x) (hx : x ∈ insert z s) : Function.Bijective (fderiv ℝ g x) := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact (det_ne_iff_bijective _).mp hz.ne'
    rw [der x h]
    exact regular x h
  have h := signed_count hg compact (insert z s) zero reg
  have sign : orientation (fderiv ℝ g z).det = 1 := by simp [orientation, hz, hz.not_gt]
  rw [Finset.sum_insert (mt (zeros z).mp ne), sign] at h
  rw [← show ∑ x ∈ s, orientation (fderiv ℝ g x).det = ∑ x ∈ s, orientation (fderiv ℝ F x).det
    from Finset.sum_congr rfl fun x hx => by rw [der x hx]]
  linarith

/-- An acute angle with a fixed half-turned vector at infinity forces
the signed count to vanish. -/
theorem signed_count_dipole (smooth : ContDiff ℝ 2 F) (hp : P ≠ 0)
    (pos : 0 < R) (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪turn x P, F x⟫)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ F x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ F x)) :
    ∑ x ∈ s, orientation (fderiv ℝ F x).det = 0 :=
  signed_count_correction (compactify_dipole smooth hp pos out) s zeros regular

theorem signed_count_halfspace (smooth : ContDiff ℝ 2 F) (hp : P ≠ 0)
    (pos : 0 < R) (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪F x, P⟫)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ F x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ F x)) :
    ∑ x ∈ s, orientation (fderiv ℝ F x).det = 0 :=
  signed_count_correction (compactify_halfspace smooth hp pos out) s zeros regular

end
end Max.Hypotheses.PolyMax.Index
