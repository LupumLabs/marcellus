import Max.Hypotheses.PolyMax.Realization.Fourier.Response
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Prescribing the low Fourier moments of alternating unit charges

The charges remain fixed at `±1`. For any orientation and any number
`D < L` of positive modes, there is a C² local choice of positions
on the circle, through the regular polygon with `2L` vertices.
-/

namespace Max.Hypotheses.PolyMax.Realization.Fourier

open Complex Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {D L : ℕ} {u : ℂ}

/-- Rotate the vertices by the angles from the real Fourier synthesis. -/
def rotate (u : ℂ) (z : Fin D → ℂ) (j : Fin (2*L)) : ℂ :=
  vertex u j * exp (I * shift u j z)

theorem rotate_zero (u : ℂ) : rotate (D := D) (L := L) u 0 = vertex u := by
  ext j
  simp [rotate]

theorem rotate_norm (hu : ‖u‖ = 1) (z : Fin D → ℂ) (j : Fin (2*L)) :
    ‖rotate u z j‖ = 1 := by
  simp [rotate, vertex_norm hu, norm_exp]

theorem rotate_smooth (u : ℂ) : ContDiff ℝ 2 (rotate (D := D) (L := L) u) := by
  unfold rotate
  simp_rw [← ofRealCLM_apply]
  fun_prop

/-- Positive Fourier moments, numbered from 1 through D. -/
def moments (D : ℕ) (v : Fin (2*L) → ℂ) (m : Fin D) :=
  ∑ j, (sign j : ℂ) * v j ^ (m.val+1)

theorem moments_zero (h : D < L) (u : ℂ) : moments D (vertex (L := L) u) = 0 := by
  ext m
  exact signed_sum u (Nat.succ_pos m.val) (by omega)

private def chart (D L : ℕ) (u : ℂ) (z : Fin D → ℂ) :=
  moments D (rotate (L := L) u z)

private theorem chart_smooth (D L : ℕ) (u : ℂ) : ContDiff ℝ 2 (chart D L u) := by
  have := rotate_smooth (D := D) (L := L) u
  unfold chart moments
  fun_prop

private theorem chart_zero (h : D < L) (u : ℂ) : chart D L u 0 = 0 := by
  rw [chart, rotate_zero, moments_zero h]

private theorem chart_derivative (h : D < L) (hu : ‖u‖ = 1) :
    HasFDerivAt (chart D L u)
      (ContinuousLinearEquiv.refl ℝ (Fin D → ℂ) : _ →L[ℝ] _) 0 := by
  let angle (j : Fin (2*L)) := I • ofRealCLM.comp (shift (D := D) u j)
  have changeVertex (j : Fin (2*L)) :
      HasFDerivAt (fun z : Fin D → ℂ => rotate u z j) (vertex u j • angle j) 0 := by
    have hc := ((angle j).hasFDerivAt (x := 0)).cexp.const_mul (vertex u j)
    rw [map_zero, exp_zero, one_smul] at hc
    exact hc
  have each (m : Fin D) : HasFDerivAt (fun z => chart D L u z m)
      (ContinuousLinearMap.proj m : (Fin D → ℂ) →L[ℝ] ℂ) 0 := by
    have hd := HasFDerivAt.fun_sum (u := (univ : Finset (Fin (2*L)))) fun j _ =>
      ((changeVertex j).pow (m.val+1)).const_mul (sign j : ℂ)
    refine hd.congr_fderiv ?_
    ext z
    rw [_root_.sum_apply, ContinuousLinearMap.proj_apply, ← response h hu m z]
    refine sum_congr rfl fun j _ => ?_
    simp only [angle, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
      rotate_zero, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, pow_succ]
    ring
  exact (hasFDerivAt_pi.mpr each).congr_fderiv (by ext; rfl)

/-- A smooth local right inverse at the regular polygon. The locations
remain on the unit circle everywhere and distinct near the base point. -/
theorem realize (h : D < L) (hu : ‖u‖ = 1) :
    ∃ p : (Fin D → ℂ) → Fin (2*L) → ℂ,
      p 0 = vertex u ∧ (∀ z j, ‖p z j‖ = 1) ∧
      ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 p z ∧ Function.Injective (p z) ∧
        ∀ m : Fin D, ∑ j, (sign j : ℂ) * p z j ^ (m.val+1) = z m := by
  have smooth := (chart_smooth D L u).contDiffAt (x := 0)
  have hd := chart_derivative h hu
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let g := smooth.localInverse hd hn
  have base : g 0 = 0 := by
    simpa only [chart_zero h] using smooth.localInverse_apply_image hd hn
  have cg : ContDiffAt ℝ 2 g 0 := by
    simpa only [chart_zero h] using smooth.to_localInverse hd hn
  have inv : ∀ᶠ z in 𝓝 0, chart D L u (g z) = z := by
    have right : ∀ᶠ z in 𝓝 (chart D L u 0), chart D L u (g z) = z :=
      (smooth.hasStrictFDerivAt' hd hn).eventually_right_inverse
    rwa [chart_zero h] at right
  let p := rotate (D := D) (L := L) u ∘ g
  have start : p 0 = vertex u := by rw [show p 0 = rotate u (g 0) from rfl, base, rotate_zero]
  have cp : ContDiffAt ℝ 2 p 0 := (rotate_smooth u).contDiffAt.comp 0 cg
  have disjoint : ∀ᶠ z in 𝓝 0, Function.Injective (p z) := by
    have hc (i : Fin (2*L)) : ContinuousAt (fun z => p z i) 0 :=
      (continuous_apply i).continuousAt.comp cp.continuousAt
    have aux (i j : Fin (2*L)) : ∀ᶠ z in 𝓝 0, p z i = p z j → i = j := by
      by_cases eq : i = j
      · exact Eventually.of_forall fun _ _ => eq
      have ne : p 0 i ≠ p 0 j := by rw [start]; exact (vertex_injective hu).ne eq
      exact (((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr ne)).mono fun _ e a =>
        (e (sub_eq_zero.mpr a)).elim
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (aux i)] with z hz
    exact fun i j e => hz i j e
  refine ⟨p, start, fun z j => rotate_norm hu _ j, ?_⟩
  filter_upwards [cp.eventually (by simp), disjoint, inv] with z cd inj hz
  exact ⟨cd, inj, congrFun hz⟩

end
end Max.Hypotheses.PolyMax.Realization.Fourier
