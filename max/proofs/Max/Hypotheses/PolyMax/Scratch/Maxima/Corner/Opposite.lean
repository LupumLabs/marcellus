import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Ellipse
import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Radial

/-! # Two opposite maxima are impossible for the cubic corner model

For two critical points, a trapezoid identity eliminates the polynomial gradient
from the sum of Hessians applied to the displacement. On weakly opposite sides
the resulting radial test is nonnegative. A pair of negative definite Hessians
would make it strictly negative. The general statement permits any background
satisfying that endpoint identity and a sign condition on the sum of two traces.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Opposite

open Cubic Family Local
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Add a negative unit pole to a background. -/
def withPole (f : Plane → ℝ) (z : Plane) : ℝ := f z - 1 / ‖z‖

/-- The trapezoid rule is exact for the derivative of the gradient along this chord.
Only its endpoint form is required. -/
def Trapezoid (f : Plane → ℝ) (z w : Plane) : Prop :=
  ∀ u, 2 * (fderiv ℝ f w u - fderiv ℝ f z u) =
    hess f z (w - z) u + hess f w (w - z) u

/-- The endpoint identity for the full class of cubic backgrounds from Probe. -/
theorem trapezoid_poly (p : Data) (z w : Plane) : Trapezoid (poly p) z w := by
  intro u
  rw [poly_deriv, poly_deriv, poly_hess, poly_hess]
  simp only [dx, dy, form, PiLp.sub_apply]
  ring

private def blank : Data := ⟨0, 0, 0, 0, 0, 0⟩

private theorem split (f : Plane → ℝ) : withPole f = f + model blank := by
  ext z
  simp [withPole, model, poly, blank, sub_eq_add_neg]

variable {f : Plane → ℝ} {z w : Plane}

/-- Off the pole, adding the pole preserves C² regularity. -/
theorem smooth (sm : ContDiffAt ℝ 2 f z) (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (withPole f) z := by
  rw [split]
  exact sm.add (model_smooth blank hz)

/-- First derivative of the potential with the pole added. -/
theorem derivative (sm : ContDiffAt ℝ 2 f z) (hz : z ≠ 0) (u : Plane) :
    fderiv ℝ (withPole f) z u = fderiv ℝ f z u + ⟪z, u⟫ / ‖z‖ ^ 3 := by
  rw [split, fderiv_add (sm.differentiableAt (by decide))
    ((model_smooth blank hz).differentiableAt (by decide)), add_apply, model_deriv _ hz,
    poly_deriv]
  simp [dx, dy, blank]

/-- Hessian of the potential with the pole added. -/
theorem second (sm : ContDiffAt ℝ 2 f z) (hz : z ≠ 0) (u v : Plane) :
    hess (withPole f) z u v = hess f z u v +
      (⟪u, v⟫ / ‖z‖ ^ 3 - 3 * ⟪z, u⟫ * ⟪z, v⟫ / ‖z‖ ^ 5) := by
  have eq := congrArg (fun A : Plane [×2]→L[ℝ] ℝ => A ![u, v])
    (iteratedFDeriv_add_apply (i := 2) sm (model_smooth blank hz))
  simp only [ContinuousMultilinearMap.add_apply, iteratedFDeriv_two_apply] at eq
  change hess (f + model blank) z u v = hess f z u v + hess (model blank) z u v at eq
  rw [split, eq, model_hess _ hz, poly_hess]
  simp [form, blank]

/-- The change in the weighted trace is exactly the vertical drop of the pole. -/
theorem trace (sm : ContDiffAt ℝ 2 f z) (hz : z ≠ 0) :
    weightedTrace (withPole f) z = weightedTrace f z - Ellipse.drop z := by
  simp only [weightedTrace, iteratedFDeriv_two_apply]
  change hess (withPole f) z ex ex + 2 * hess (withPole f) z ey ey =
    hess f z ex ex + 2 * hess f z ey ey - _
  rw [second sm hz, second sm hz]
  simp only [dot, Ellipse.drop]
  norm_num [ex, ey]
  have nz := norm_ne_zero_iff.mpr hz
  field_simp
  linear_combination 3 * Ellipse.norm_sq z

private theorem critical (sm : ContDiffAt ℝ 2 f z) (hz : z ≠ 0)
    (mx : NondegenerateLocalMax (withPole f) z) (u : Plane) :
    fderiv ℝ f z u = -(⟪z, u⟫ / ‖z‖ ^ 3) := by
  have h := derivative sm hz u
  rw [((nondegenerate_iff (smooth sm hz)).mp mx).1, zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- At two critical points the endpoint identity removes the whole background from the
action of the summed Hessian on the displacement. -/
theorem cancellation (sz : ContDiffAt ℝ 2 f z) (sw : ContDiffAt ℝ 2 f w)
    (hz : z ≠ 0) (hw : w ≠ 0) (trap : Trapezoid f z w)
    (mz : NondegenerateLocalMax (withPole f) z) (mw : NondegenerateLocalMax (withPole f) w)
    (u : Plane) :
    hess (withPole f) z (w - z) u + hess (withPole f) w (w - z) u =
      Radial.component ‖z‖ ‖w‖ ⟪z, w⟫ ⟪z, u⟫ ⟪w, u⟫ := by
  rw [second sz hz, second sw hw, add_add_add_comm, ← trap u,
    critical sw hw mw, critical sz hz mz]
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm w z, Radial.component]
  have nz := norm_ne_zero_iff.mpr hz
  have nw := norm_ne_zero_iff.mpr hw
  field_simp
  ring

private theorem coords (sm : ContDiffAt ℝ 2 f z) (u v : Plane) :
    hess f z u v = form (hess f z ex ex) (hess f z ex ey) (hess f z ey ey) u v := by
  have h (w : Plane) : w = w 0 • ex + w 1 • ey := by
    ext i
    fin_cases i <;> simp [ex, ey]
  conv_lhs => rw [h u, h v]
  have symm := (sm.isSymmSndFDerivAt (by simp)).eq ey ex
  simp only [hess, form, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, symm]
  ring

private theorem summed (sz : ContDiffAt ℝ 2 f z) (sw : ContDiffAt ℝ 2 f w) (u v : Plane) :
    hess f z u v + hess f w u v =
      form (hess f z ex ex + hess f w ex ex) (hess f z ex ey + hess f w ex ey)
        (hess f z ey ey + hess f w ey ey) u v := by
  rw [coords sz u v, coords sw u v]
  unfold form
  ring

private theorem obstruction {a b d U : ℝ} {v : Plane} (hv : v ≠ 0)
    (neg : ∀ u : Plane, u ≠ 0 → form a b d u u < 0) (tr : -U ≤ a + 2 * d) :
    Radial.value U (v 0) (v 1) (a * v 0 + b * v 1) (b * v 0 + d * v 1) < 0 := by
  have det := sub_pos.mpr ((Ellipse.form_negative_iff a b d).mp neg).2
  have m : 0 < 2 * v 0 ^ 2 + v 1 ^ 2 := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [Ellipse.norm_sq] at h
    linarith only [h, sq_nonneg (v 0)]
  have h := mul_le_mul_of_nonpos_right tr (neg v hv).le
  unfold Radial.value
  unfold form at h
  linarith only [h, mul_pos det m]

/-- General two-point obstruction. The trace hypothesis is on the sum of the two
background traces. No sign is required separately. Both points must avoid the pole.
The conclusion also covers the boundary where a point lies on the axis. -/
theorem no_pair (sz : ContDiffAt ℝ 2 f z) (sw : ContDiffAt ℝ 2 f w)
    (hz : z ≠ 0) (hw : w ≠ 0) (ne : z ≠ w) (op : z 1 * w 1 ≤ 0)
    (tr : 0 ≤ weightedTrace f z + weightedTrace f w) (trap : Trapezoid f z w)
    (mz : NondegenerateLocalMax (withPole f) z) (mw : NondegenerateLocalMax (withPole f) w) :
    False := by
  let g := withPole f
  let a := hess g z ex ex + hess g w ex ex
  let b := hess g z ex ey + hess g w ex ey
  let d := hess g z ey ey + hess g w ey ey
  let U := Ellipse.drop z + Ellipse.drop w
  have gz := smooth sz hz
  have gw := smooth sw hw
  have neg (u : Plane) (hu : u ≠ 0) : form a b d u u < 0 := by
    exact (summed gz gw u u).symm.trans_lt (add_neg (hess_neg gz mz u hu) (hess_neg gw mw u hu))
  have bound : -U ≤ a + 2 * d := by
    have h : -U ≤ weightedTrace g z + weightedTrace g w := by
      unfold g U
      rw [trace sz hz, trace sw hw]
      linarith only [tr]
    simp only [weightedTrace, iteratedFDeriv_two_apply] at h
    unfold a d hess
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith only [h]
  have img (u : Plane) : form a b d (w - z) u =
      Radial.component ‖z‖ ‖w‖ (z 0 * w 0 + z 1 * w 1) (z 0 * u 0 + z 1 * u 1)
        (w 0 * u 0 + w 1 * u 1) := by
    have e := (summed gz gw (w - z) u).symm.trans (cancellation sz sw hz hw trap mz mw u)
    simpa only [dot] using e
  have ix := img ex
  have iy := img ey
  norm_num [ex, ey, form, mul_comm] at ix iy
  have strict := obstruction (sub_ne_zero.mpr ne.symm) neg bound
  have radial := Radial.nonnegative (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
    (Ellipse.norm_sq z) (Ellipse.norm_sq w) op
  apply (not_lt.mpr radial)
  unfold Radial.test
  simp only [PiLp.sub_apply] at strict
  change Radial.value U _ _ _ _ < 0
  convert! strict using 2
  · linarith only [ix]
  · linarith only [iy]

/-- Every pair of nondegenerate maxima off the pole lies in the same open half-plane
when the cubic background has nonnegative weighted trace. The points may coincide. -/
theorem same_side {p : Data} (tr : 0 ≤ p.a + 2 * p.d) (hz : z ≠ 0) (hw : w ≠ 0)
    (mz : NondegenerateLocalMax (model p) z) (mw : NondegenerateLocalMax (model p) w) :
    0 < z 1 * w 1 := by
  by_cases ne : z = w
  · subst w
    have h := ((Ellipse.max_iff p hz).mp mz).2.1
    have ny : z 1 ≠ 0 := by
      intro eq
      simp only [Ellipse.drop, eq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at h
      exact tr.not_gt h
    exact mul_self_pos.mpr ny
  by_contra! op
  apply no_pair (poly_smooth p z) (poly_smooth p w) hz hw ne op _ (trapezoid_poly p z w) mz mw
  rw [trace_poly, trace_poly]
  exact add_nonneg tr tr

/-- Simultaneous nondegenerate maxima in strictly opposite half-planes are impossible
for the cubic corner model. No normalization of the cubic coefficient is needed. -/
theorem no_opposite {p : Data} (tr : 0 ≤ p.a + 2 * p.d) (op : z 1 * w 1 < 0)
    (mz : NondegenerateLocalMax (model p) z) (mw : NondegenerateLocalMax (model p) w) :
    False := by
  have hz : z ≠ 0 := by rintro rfl; simp at op
  have hw : w ≠ 0 := by rintro rfl; simp at op
  exact op.not_ge (same_side tr hz hw mz mw).le

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Opposite
