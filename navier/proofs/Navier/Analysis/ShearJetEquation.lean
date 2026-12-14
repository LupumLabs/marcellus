import Navier.Analysis.ShearFourierBranch
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Uniqueness against a family of mode formulas

Applying one edge kills the shear forcing in the difference equation.
The resulting diagonal equations determine the edges, then the modes.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

def pointShift (b : Bool) (u : K → Vec) (k : K) : Vec :=
  edge b k (u (k - (0, 1))) + edge b k (u (k + (0, 1)))

variable {T : ℝ}

private theorem diagonal_zero (s : Icc (0 : ℝ) T) (a : ℝ) (z : ℝ → Vec)
    (hz : z s = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (a • z t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, z t = 0 := by
  let g := fun t => Real.exp (-a * t) • z t
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt g (0 : Vec) (Icc 0 T) t := by
    have he := ((hasDerivAt_id' t).const_mul (-a)).exp.hasDerivWithinAt (s := Icc 0 T)
    refine (he.smul (hd t ht)).congr_deriv ?_
    simp only [mul_one, smul_smul, mul_neg, neg_smul, add_neg_cancel]
  intro t ht
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : Vec)) (C := 0) hg (by simp) s.property ht
  rw [show g s = 0 by simp [g, hz], sub_zero, zero_mul, norm_le_zero_iff] at h
  exact (smul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

private theorem triangular_zero (s : Icc (0 : ℝ) T) (b : Bool) (z : K → ℝ → Vec)
    (hz : ∀ k, z k s = 0)
    (hd : ∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (z k)
      (heatDir b • ((-d k) • z k t + pointShift b (fun j => z j t) k)) (Icc 0 T) t) :
    ∀ k t, t ∈ Icc 0 T → z k t = 0 := by
  have kill (k j : K) : ∀ t ∈ Icc 0 T, edge b k (z j t) = 0 := by
    let L := (edge b k).mkContinuous 6 (edge_le b k)
    refine diagonal_zero s (heatDir b * (-d j)) (fun t => edge b k (z j t))
      (by rw [hz, map_zero]) ?_
    intro t ht
    refine (L.hasFDerivAt.comp_hasDerivWithinAt t (hd j t ht)).congr_deriv ?_
    simp [L, pointShift, smul_smul]
  intro k
  refine diagonal_zero s (heatDir b * (-d k)) (z k) (hz k) ?_
  intro t ht
  refine (hd k t ht).congr_deriv ?_
  rw [pointShift, kill _ _ t ht, kill _ _ t ht, add_zero, add_zero, smul_smul]

/-- A modewise candidate needs no summability or uniform bounds. -/
theorem equation_unique (hT : T ∈ Icc (0.598 : ℝ) 0.7) (b : Bool)
    {x f : Series T} (hx : Equation hT b x f) (y : K → ℝ → Vec)
    (hstart : ∀ k, y k (heatTime hT b).val = coeff k x (heatTime hT b))
    (hy : ∀ k t, ∀ ht : t ∈ Icc 0 T, HasDerivAt (y k)
      (heatDir b • ((-d k) • y k t + (pointShift b (fun j => y j t) k + f k ⟨t, ht⟩))) t) :
    ∀ k (t : Icc (0 : ℝ) T), coeff k x t = y k t.val := by
  let z := fun k t => heatEval hT (coeff k x) t - y k t
  have hz (k : K) : z k (heatTime hT b) = 0 := by
    simp only [z, heatEval_eq hT _ (heatTime hT b).property, hstart, sub_self]
  intro k t
  rw [← heatEval_eq hT (coeff k x) t.property, ← sub_eq_zero]
  refine triangular_zero (heatTime hT b) b z hz ?_ k t t.property
  intro j u hu
  refine ((hx j u hu).sub (hy j u hu).hasDerivWithinAt).congr_deriv ?_
  simp only [rate, ContinuousMap.smul_apply, ContinuousMap.add_apply, shift_apply,
    decode_apply, pointShift, z, heatEval_eq hT _ hu, map_sub]
  module

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.equation_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.equation_unique
