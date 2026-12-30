import Max.Hypotheses.PolyMax.Meridian.Regular
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The meridian Jacobian is negative at regular equilibria

At a total-weight zero, regularity excludes a vanishing first row.
The symmetric two-by-two block has trace zero there. Otherwise the
equilibrium is axial, with eigenvalues −2W and W.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {x : ℝ × ℝ}

def minor (A : Space →L[ℝ] Space) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  A (e 0) 0 * A (e 1) 1 - A (e 1) 0 * A (e 0) 1

theorem minor_smul (s : ℝ) (A : Space →L[ℝ] Space) :
    minor (s • A) = s ^ 2 * minor A := by
  simp [minor]
  ring

@[simp] theorem minor_id : minor (ContinuousLinearMap.id ℝ Space) = 1 := by
  simp [minor]

private abbrev e := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem transverse (q : Fin n → ℝ) (away : ∀ i, plane x ≠ axis (a i)) (j : Fin 3)
    (zero : ∀ i, (plane x - axis (a i)) j = 0) :
    fderiv ℝ (field (axis ∘ a) q) (plane x) (e j) = total a q x • e j := by
  rw [fderiv_field (p := axis ∘ a) away, jacobian_apply, total, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have h : ⟪plane x - (axis ∘ a) i, e j⟫ = 0 := by
    simp [e, EuclideanSpace.inner_single_right, zero i]
  rw [h, mul_zero, zero_smul, sub_zero]
  rfl

private theorem first_row (reg : Regular a q) (away : ∀ i, plane x ≠ axis (a i))
    (zero : system a q x = 0) :
    let A := fderiv ℝ (field (axis ∘ a) q) (plane x)
    A (e 0) 0 ≠ 0 ∨ A (e 1) 0 ≠ 0 := by
  intro A
  by_contra! vanish
  obtain ⟨w, hw⟩ := reg x away zero (1,0)
  have sys : DifferentiableAt ℝ (system a q) x :=
    ((system_smooth (z := (q,x)) away).differentiableAt one_ne_zero).comp x
      (hasFDerivAt_prodMk_right q x).differentiableAt
  have fieldDiff := (analyticAt_field (p := axis ∘ a) away q).differentiableAt
  have eq := (sys.hasFDerivAt.fst).unique ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.comp x
    (fieldDiff.hasFDerivAt.comp x includePlane.hasFDerivAt))
  have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) eq
  change (fderiv ℝ (system a q) x w).1 = A (plane w) 0 at h
  have dec : plane w = w.1 • e 0 + w.2 • e 1 := by
    ext i
    fin_cases i <;> simp [plane, e]
  rw [hw, dec, map_add, map_smul, map_smul] at h
  change (1 : ℝ) = w.1 * A (e 0) 0 + w.2 * A (e 1) 0 at h
  rw [vanish.1, vanish.2] at h
  norm_num at h

theorem minor_negative (reg : Regular a q) (eq : Equilibrium (axis ∘ a) q (plane x)) :
    minor (fderiv ℝ (field (axis ∘ a) q) (plane x)) < 0 := by
  let A := fderiv ℝ (field (axis ∘ a) q) (plane x)
  have off := eq.1
  have sym : A (e 0) 1 = A (e 1) 0 := by
    simpa [A, e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      symmetric_fderiv_field off q (e 0) (e 1)
  have norm := transverse q (a := a) (x := x) off 2 (by simp [plane, axis])
  have tr : A (e 0) 0 + A (e 1) 1 + total a q x = 0 := by
    have h := trace_fderiv_field off q
    rw [LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three] at h
    simp only [ContinuousLinearMap.coe_coe, norm] at h
    simpa [A, e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply] using h
  have z := (equilibrium_iff.mp eq).2
  change A (e 0) 0 * A (e 1) 1 - A (e 1) 0 * A (e 0) 1 < 0
  rw [sym]
  by_cases t : total a q x = 0
  · have s : system a q x = 0 := by simp [system, z, t]
    have alt : A (e 0) 0 ≠ 0 ∨ A (e 1) 0 ≠ 0 := first_row reg off s
    rw [show A (e 1) 1 = -A (e 0) 0 by linarith]
    rcases alt with h | h <;> nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (A (e 0) 0),
      sq_nonneg (A (e 1) 0)]
  · have ax : x.2 = 0 := (mul_eq_zero.mp (by rw [← force_second, z]; rfl :
        total a q x * x.2 = 0)).resolve_left t
    have side := transverse q (a := a) (x := x) off 1 (by simp [plane, axis, ax])
    have d : A (e 1) 1 = total a q x := by
      unfold A
      rw [side]
      simp [e]
    rw [d, show A (e 0) 0 = -2 * total a q x by linarith]
    nlinarith only [sq_pos_of_ne_zero t, sq_nonneg (A (e 1) 0)]

end
end Max.Hypotheses.PolyMax.Meridian
