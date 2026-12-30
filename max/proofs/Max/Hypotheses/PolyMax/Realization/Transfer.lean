import Max.Hypotheses.PolyMax.Realization.Gradient
import Max.Hypotheses.PolyMax.Persistence

/-! # Transporting regular zeros and their orientations

A positive determinant of the field corresponds to a negative
determinant of the potential Hessian in dimension three.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics HarmonicJet Filter Topology

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {t : ℝ}

theorem spatial_det (f : V → V) (x : V) :
    (spatial f x).det = (fderiv ℝ f x).det := by
  rw [show spatial f x = LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap by
    ext i j
    rw [spatial, LinearMap.toMatrix'_apply]
    rfl]
  exact LinearMap.det_toMatrix' _

private theorem rescale_det {G : V → V} {T : Space → Space} {s : ℝ} {x : V}
    (hG : DifferentiableAt ℝ G x) (hT : DifferentiableAt ℝ T (point s x))
    (eq : ∀ᶠ y in 𝓝 x, s^D • G y = (-s) • pack.symm (T (point s y))) :
    (s^D)^3 * (fderiv ℝ G x).det = (-s*s)^3 * (fderiv ℝ T (point s x)).det := by
  have left := hG.hasFDerivAt.fun_const_smul (s^D)
  have right := (pack.symm.hasFDerivAt.comp x
    (hT.hasFDerivAt.comp x (pack.hasFDerivAt.fun_const_smul s))).fun_const_smul (-s)
  have der := left.unique (right.congr_of_eventuallyEq eq)
  let e := pack.symm.toLinearEquiv
  let L := (fderiv ℝ T (point s x)).toLinearMap
  have same : s^D • (fderiv ℝ G x).toLinearMap = (-s*s) •
      ((e : Space →ₗ[ℝ] V) ∘ₗ L ∘ₗ (e.symm : V →ₗ[ℝ] Space)) := by
    apply LinearMap.ext
    intro v
    have h := DFunLike.congr_fun der v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul] at h
    exact h
  have vol := congrArg (fun A : V →ₗ[ℝ] V => LinearMap.det A) same
  rw [LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_conj,
    show Module.finrank ℝ V = 3 by simp [V]] at vol
  exact vol

private theorem sign {a b c d : ℝ} (ha : 0 < a) (hb : b < 0) (eq : a*c = b*d)
    (ne : c ≠ 0) : d ≠ 0 ∧ (0 < d ↔ c < 0) := by
  refine ⟨right_ne_zero_of_mul (eq ▸ mul_ne_zero ha.ne' ne : b*d ≠ 0), ?_⟩
  have u : b*d < 0 ↔ 0 < d := by simp [mul_neg_iff, hb, hb.not_gt]
  have v : a*c < 0 ↔ c < 0 := by simp [mul_neg_iff, ha, ha.not_gt]
  rw [← u, ← eq, v]

namespace Model

variable (F : Model D N t)

private theorem restore {x : V} (hx : x ≠ 0) :
    ∀ᶠ z : ℝ × V in 𝓝 (0,x), 0 < z.1 → F.grad z.1 z.2 = 0 →
      Function.Bijective (fderiv ℝ (F.grad z.1) z.2) →
      Nondegenerate (F.p z.1) (F.charges z.1) (F.chart (point z.1 z.2)) ∧
      (0 < (fderiv ℝ (field (F.p z.1) (F.charges z.1)) (F.chart (point z.1 z.2))).det ↔
        (fderiv ℝ (F.grad z.1) z.2).det < 0) := by
  filter_upwards [(F.compare hx).eventually_nhds, F.admissible x,
    (F.grad_smooth hx).eventually (by simp)] with z hc ⟨hφ, bij, off⟩ hd hs hz hb
  have a := hc.self_of_nhds hs.ne'
  rw [hz, smul_zero, eq_comm, smul_eq_zero] at a
  have zero := a.resolve_left (neg_ne_zero.mpr hs.ne')
  have eq : ∀ᶠ y in 𝓝 z.2, z.1^D • F.grad z.1 y =
      (-z.1) • pack.symm (F.force z.1 (point z.1 y)) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hc).mono fun _ h => h hs.ne'
  obtain ⟨phys, smooth, volume⟩ := F.transfer z.1 hφ bij off (pack.symm.map_eq_zero_iff.mp zero)
  have det := rescale_det (lift_partial (hd.differentiableAt one_ne_zero)) smooth eq
  rw [volume, ← mul_assoc] at det
  have neg : (-z.1*z.1)^3 < 0 := by
    rw [neg_mul, show (-(z.1*z.1))^3 = -((z.1*z.1)^3) by ring]
    exact neg_neg_of_pos (by positivity)
  have pos := mul_pos (pow_pos F.data.positive 3) (sq_pos_of_ne_zero ((det_ne_iff_bijective _).mpr bij))
  obtain ⟨ne, iff⟩ := sign (by positivity) (mul_neg_of_neg_of_pos neg pos) det
    ((det_ne_iff_bijective _).mpr hb)
  exact ⟨⟨phys, (det_ne_iff_bijective _).mp ne⟩, iff⟩

/-- The singular scale has been removed from the local problem. Restore
it only after continuing the branch through zero. -/
theorem branch {x : V} (hx : x ≠ 0) (zero : fderiv ℝ (nested D t) x = 0)
    (bij : Function.Bijective (fderiv ℝ (gradient D t) x)) :
    ∃ g : ℝ → V, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), Nondegenerate (F.p s) (F.charges s) (F.chart (point s (g s))) ∧
        (0 < (fderiv ℝ (field (F.p s) (F.charges s)) (F.chart (point s (g s)))).det ↔
          (spatial (gradient D t) x).det < 0) := by
  have hz : F.grad 0 x = 0 := by
    rw [F.grad_zero]
    ext i
    simpa [zero] using (derivative_nested D t x (Pi.single i 1)).symm
  obtain ⟨g, base, cont, reg⟩ := signed_branch (F.grad_smooth hx) hz (by rwa [F.grad_zero])
  have near : Tendsto (fun s => (s,g s)) (𝓝 (0 : ℝ)) (𝓝 (0,x)) := by
    rw [← base]
    exact continuousAt_id.prodMk_nhds cont
  refine ⟨g, base, cont, ?_⟩
  filter_upwards [reg.filter_mono nhdsWithin_le_nhds,
    (near.eventually (F.restore hx)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hg ht hs
  obtain ⟨phys, signs⟩ := ht hs hg.1 hg.2.1
  refine ⟨phys, signs.trans ?_⟩
  rw [spatial_det]
  have same := hg.2.2
  rw [F.grad_zero] at same
  rcases mul_pos_iff.mp same with h | h
  · exact iff_of_false h.2.not_gt h.1.not_gt
  · exact iff_of_true h.2 h.1

end Model
end
end Max.Hypotheses.PolyMax.Realization
