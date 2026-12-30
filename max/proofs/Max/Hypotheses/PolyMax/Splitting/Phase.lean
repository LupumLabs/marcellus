import Max.Hypotheses.PolyMax.Splitting.PhaseMaximum
import Max.Hypotheses.PolyMax.Splitting.PhaseSphere

/-! # Every line meets the image of a nonsingular leading field

If the field misses a line away from the origin, its complex projection
has a continuous phase on the sphere. A phase maximum produces a scalar
component with a local maximum. The maximum principle makes the whole
field perpendicular to a fixed vector. Symmetry then forces a line of zeros.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace Phase

/-- A real quotient with the specified kernel, identified with the complex plane. -/
theorem exists_projection {b : Space} (hb : b ≠ 0) :
    ∃ P : Space →L[ℝ] ℂ, Function.Surjective P ∧
      ∀ y, P y = 0 ↔ ∃ t : ℝ, y = t • b := by
  let L := ℝ ∙ b
  have dim : Module.finrank ℝ (Space ⧸ L) = Module.finrank ℝ ℂ := by
    have h := L.finrank_quotient_add_finrank
    rw [show Module.finrank ℝ L = 1 from finrank_span_singleton hb] at h
    simp [Space] at h
    rw [Complex.finrank_real_complex]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ dim
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap.comp L.mkQ),
    e.surjective.comp L.mkQ_surjective, fun y => ?_⟩
  change e (L.mkQ y) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_span_singleton.trans (exists_congr fun _ => eq_comm)

private theorem normal {P : Space →L[ℝ] ℂ} (surj : Function.Surjective P)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ w : Space, w ≠ 0 ∧ ∀ y, ⟪w,y⟫ = (c * P y).im := by
  let L := Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ) c).comp P)
  let w := (InnerProductSpace.toDual ℝ Space).symm L
  have eq (y) : ⟪w,y⟫ = (c * P y).im := InnerProductSpace.toDual_symm_apply
  refine ⟨w, ?_, eq⟩
  obtain ⟨y,hy⟩ := surj (c⁻¹ * Complex.I)
  intro he
  have h := eq y
  rw [he, inner_zero_left, hy, mul_inv_cancel_left₀ hc, Complex.I_im] at h
  exact zero_ne_one h

private theorem zero_line {H : Space → Space} (an : ∀ x, AnalyticAt ℝ H x)
    (symm : ∀ x u v, ⟪fderiv ℝ H x u,v⟫ = ⟪u,fderiv ℝ H x v⟫)
    {w : Space} (h : ∀ z, ⟪w,H z⟫ = 0) : H w = H 0 := by
  have zero (x : Space) : fderiv ℝ H x w = 0 := by
    have d := (innerSL ℝ w).hasFDerivAt.comp x (an x).differentiableAt.hasFDerivAt
    rw [show (innerSL ℝ w) ∘ H = (fun _ => 0) from funext h] at d
    have z := d.unique (hasFDerivAt_const (0 : ℝ) x)
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [symm]
    exact DFunLike.congr_fun z (fderiv ℝ H x w)
  have der (r : ℝ) : HasDerivAt (fun s : ℝ => H (s • w)) 0 r := by
    have d := (an _).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).smul_const w)
    simpa only [one_smul, zero] using! d
  simpa using is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) 1 0

end Phase

/-- A nonvanishing homogeneous field of positive degree with symmetric
trace-free derivative attains a nonzero multiple of every direction. -/
theorem exists_parallel_of_homogeneous {H : Space → Space} {k : ℕ} (hk : 0 < k)
    (analytic : ∀ x, AnalyticAt ℝ H x) (hom : ∀ (r : ℝ) x, H (r • x) = r ^ k • H x)
    (symm : ∀ x u v, inner ℝ (fderiv ℝ H x u) v = inner ℝ u (fderiv ℝ H x v))
    (trace : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ H x).toLinearMap = 0)
    (nz : ∀ x, x ≠ 0 → H x ≠ 0) {b : Space} (hb : b ≠ 0) :
    ∃ x : Space, x ≠ 0 ∧ ∃ t : ℝ, t ≠ 0 ∧ H x = t • b := by
  obtain ⟨P,surj,ker⟩ := Phase.exists_projection hb
  by_contra! miss
  have ng (x : Space) (hx : x ≠ 0) : (P ∘ H) x ≠ 0 := by
    intro h
    obtain ⟨t,ht⟩ := (ker _).mp h
    by_cases he : t = 0
    · exact nz x hx (by simpa [he] using ht)
    exact miss x hx t he ht
  have cg : Continuous (P ∘ H) :=
    P.continuous.comp (continuous_iff_continuousAt.mpr fun x => (analytic x).continuousAt)
  obtain ⟨x,c,hc,e,m⟩ := Phase.exists_halfplane cg ng (k := k)
    (fun r y => by simp [hom])
  obtain ⟨w,hw,eq⟩ := Phase.normal surj hc
  have h := Phase.eq_zero_of_localMax analytic symm trace w x ((eq _).trans e)
    (m.mono fun y hy => (eq _).trans_le hy)
  have zero : H 0 = 0 := by simpa [zero_pow hk.ne'] using hom 0 0
  exact nz w hw ((Phase.zero_line analytic symm h).trans zero)

end
end Max.Hypotheses.PolyMax
