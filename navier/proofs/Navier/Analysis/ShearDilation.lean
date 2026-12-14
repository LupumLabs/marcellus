import Navier.Analysis.ShearDilationMap
import Navier.Analysis.ShearDilationHeat
import Navier.Analysis.ShearDilationClock

/-!
# Exact rescaling of the nonlinear Fourier branch

Subtract the homogeneous solution before integrating each row. This
leaves zero endpoint data in both time directions. Invert the shear
after the heat integral, so the perturbation acts on the same space
as the fixed point.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T S : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hS : S ∈ Icc (0.598 : ℝ) 0.7)

private theorem resolve_of_eq (b : Bool) (x a : Series T)
    (h : x = a + response hT b (shift b (decode x))) : x = resolve hT b a := by
  have hs := congrArg (fun z => shift b (decode z)) h
  rw [map_add, map_add, shift_response_shift, add_zero] at hs
  exact h.trans (by rw [hs, resolve_eq])

private theorem series_ext {x y : Series T} (h : ∀ k, coeff k x = coeff k y) :
    x = y := by
  apply lp.ext
  funext k
  exact (smul_right_injective _ (inv_ne_zero (wt_pos k).ne')) (h k)

private theorem rate_difference (r e a c : ℝ) (x y u v f : Vec) :
    r • c • (a • x + (u + e • f)) - c • (a • y + (v + 0)) =
    c • (a • (x - y) + ((r - 1) • (a • x + u) + (r * e) • f + (u - v))) := by
  module

private theorem scaled_mild (b : Bool) (r ε : ℝ) (x w f : Series T)
    (start : ∀ k, coeff k x (heatTime hT b) = coeff k w (heatTime hT b))
    (base : Equation hT b w 0)
    (eq : ∀ k t, ∀ ht : t ∈ Icc 0 T, HasDerivWithinAt (heatEval hT (coeff k x))
      (r • rate b x (ε • pressure f) k ⟨t,ht⟩) (Icc 0 T) t) :
    x = w + (r - 1) • resolve hT b (clockInput hT b x) + (r * ε) • duhamel hT b f := by
  rw [add_assoc, ← sub_eq_iff_eq_add', duhamel, LinearMap.comp_apply, LinearMap.comp_apply,
    ← map_smul (resolve hT b), ← map_smul (resolve hT b), ← map_add]
  apply resolve_of_eq
  apply series_ext
  intro k
  rw [map_add, map_add, map_smul, map_smul, clockInput_coeff, response_coeff,
    response_coeff, ← map_smul (heatForce hT b k), ← map_smul (heatForce hT b k),
    ← map_add, ← map_add]
  apply heatForce_unique
  · rw [map_sub, ContinuousMap.sub_apply, start, sub_self]
  intro t ht
  rw [map_sub]
  refine ((eq k t ht).sub (base k t ht)).congr_deriv ?_
  simp only [rate, heatEval_eq hT _ ht, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, map_sub, lp.coeFn_zero, Pi.zero_apply, ContinuousMap.zero_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
  exact rate_difference _ _ _ _ _ _ _ _ _

private theorem transfer (b : Bool) (ε : ℝ) (z x y w : Trajectory S) (v : Trajectory T)
    (sol : z = w + ε • interaction hS b x y) (baseS : Equation hS b w.val 0)
    (baseT : Equation hT b v.val 0)
    (matchData : ∀ k, coeff k w.val (heatTime hS b) = coeff k v.val (heatTime hT b)) :
    dilate hT hS z = v + (S / T - 1) • clock hT b (dilate hT hS z) +
      (S / T * ε) • interaction hT b (dilate hT hS x) (dilate hT hS y) := by
  have hs : z.val = w.val + ε • duhamel hS b (source b x.val y.val) :=
    congrArg Subtype.val sol
  have eq := baseS.add ((duhamel_equation hS b (source b x.val y.val)).smul ε)
  rw [← hs, zero_add] at eq
  apply Subtype.ext
  refine scaled_mild hT b (S / T) ε (dilate hT hS z).val v.val
    (source b (dilate hT hS x).val (dilate hT hS y).val) ?_ baseT
    (dilate_equation hT hS b ε z x y eq)
  intro k
  rw [coeff_dilate, dilateTime_start, hs, map_add, map_smul, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, duhamel_start, smul_zero, add_zero, matchData]

private theorem launch_equation (x : Trajectory T) :
    Equation hT false ((seed hT).launch x).val 0 := by
  have h := (linear_equation hT false x.val).smul ‖(seed hT).trace x‖⁻¹
  rw [smul_zero] at h
  exact h

private theorem launch_start (x : Trajectory T) (k : K) :
    coeff k ((seed hT).launch x).val (heatTime hT false) =
      ‖observe (heatTime hT false) x‖⁻¹ • coeff k x.val (heatTime hT false) := by
  change coeff k (‖observe (heatTime hT false) x‖⁻¹ • linear hT false x.val) _ = _
  rw [map_smul, ContinuousMap.smul_apply, linear_start]

theorem dilate_solves {ε : ℝ} {z : Trajectory S × Trajectory S} (sol : (system hS).Solves ε z) :
    let x := dilate hT hS z.1
    let y := dilate hT hS z.2
    x = (seed hT).launch y + (S / T - 1) • clock hT false x +
      (S / T * ε) • interaction hT false x x ∧
    y = (seed hT).p + (S / T - 1) • clock hT true y +
      (S / T * ε) • interaction hT true x y := by
  constructor
  · refine transfer hT hS false ε z.1 z.1 z.1 ((seed hS).launch z.2)
      ((seed hT).launch (dilate hT hS z.2)) sol.1 (launch_equation hS _) (launch_equation hT _) ?_
    intro k
    rw [launch_start, launch_start, observe_dilate, coeff_dilate, dilateTime_start]
  · refine transfer hT hS true ε z.2 z.1 z.2 (seed hS).p (seed hT).p sol.2
      (detector_equation hS) (detector_equation hT) ?_
    intro k
    exact (detectorPath_terminal hS k).trans (detectorPath_terminal hT k).symm

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.dilate_solves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dilate_solves
