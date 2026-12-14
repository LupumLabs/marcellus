import Navier.Analysis.ShearFourierHeat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Uniqueness of a forced Fourier mode

An integrating factor treats both choices of the data endpoint.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (b : Bool) (k : K)

theorem heatForce_unique (x f : Path T) (hx : x (heatTime hT b) = 0)
    (hd : ∀ t, t ∈ Icc 0 T → HasDerivWithinAt (heatEval hT x)
      (heatDir b • ((-d k) • heatEval hT x t + heatEval hT f t)) (Icc 0 T) t) :
    x = heatForce hT b k f := by
  let y := heatForce hT b k f
  let c := heatDir b * d k
  let g := fun s => Real.exp (c * s) • (heatEval hT x s - heatEval hT y s)
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt g (0 : Vec) (Icc 0 T) s := by
    have he := (((hasDerivAt_id' s).const_mul c).exp).hasDerivWithinAt (s := Icc 0 T)
    refine (he.smul ((hd s hs).sub (heatForce_deriv hT b k f hs))).congr_deriv ?_
    dsimp only [c, y, Pi.sub_apply]
    module
  have start : g (heatTime hT b) = 0 := by
    dsimp only [g, y]
    rw [heatEval_eq hT _ (heatTime hT b).property, heatEval_eq hT _ (heatTime hT b).property,
      hx, heatForce_start, sub_self, smul_zero]
  apply ContinuousMap.ext
  intro t
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : Vec)) (C := 0) hg (by simp) (heatTime hT b).property t.property
  rw [start, sub_zero, zero_mul, norm_le_zero_iff] at h
  dsimp only [g, y] at h
  rw [heatEval_eq hT _ t.property, heatEval_eq hT _ t.property] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne')

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.heatForce_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.heatForce_unique
