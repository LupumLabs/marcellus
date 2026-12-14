import Navier.Analysis.ShearFourierResolvent
import Navier.Analysis.ShearFourierDetector

/-!
# Mode equations, including the shear interaction

The solution has one summable spatial derivative. Its time derivative
has a summable majorant after division by one wave number. The latter
is the scale needed to test against finite dissipation.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (b : Bool)

/-- The signed time derivative with raw, projected source f. -/
def rate (x f : Series T) (k : K) : Path T :=
  heatDir b • ((-d k) • coeff k x + (shift b (decode x) k + f k))

def Equation (x f : Series T) : Prop :=
  ∀ k t, ∀ ht : t ∈ Icc 0 T, HasDerivWithinAt (heatEval hT (coeff k x))
    (rate b x f k ⟨t, ht⟩) (Icc 0 T) t

theorem rate_summable (x f : Series T) :
    Summable fun k => ‖rate b x f k‖ / wt k := by
  refine ((series_summable x).add ((series_summable (shift b (decode x))).add
    (series_summable f))).of_nonneg_of_le (fun k => div_nonneg (norm_nonneg _) (wt_pos k).le) ?_
  intro k
  have hw : d k ≤ wt k ^ 2 := by
    by_cases hk : k = 0
    · simp [hk, d, wt]
    exact (wt_sq hk).ge
  have dir : ‖heatDir b‖ = 1 := by cases b <;> simp [heatDir]
  rw [rate, norm_smul, dir, one_mul, div_le_iff₀ (wt_pos k), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
    (le_mul_of_one_le_right (by positivity) (one_le_wt k))))
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (d_nonneg _), ← coeff_norm]
  exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (by ring)

theorem linear_equation (x : Series T) : Equation hT b (linear hT b x) 0 := by
  intro k t ht
  let y := thermal hT b x
  let z := shift b (decode y)
  have a := heatFree_deriv hT b k (coeff k x (heatTime hT b)) ht
  rw [← thermal_coeff, heatEval_eq hT _ ht] at a
  have c := heatForce_deriv hT b k (z k) ht
  rw [← response_coeff, heatEval_eq hT _ ht, heatEval_eq hT _ ht] at c
  change HasDerivWithinAt (heatEval hT (coeff k (resolve hT b y)))
    (rate b (resolve hT b y) 0 k ⟨t,ht⟩) _ _
  rw [rate, shift_resolve, resolve_eq, map_add]
  refine (a.add c).congr_deriv ?_
  change heatDir b • ((-d k) • coeff k y ⟨t,ht⟩) +
    heatDir b • ((-d k) • coeff k (response hT b z) ⟨t,ht⟩ + z k ⟨t,ht⟩) =
    heatDir b • ((-d k) • (coeff k y ⟨t,ht⟩ + coeff k (response hT b z) ⟨t,ht⟩) +
      (z k ⟨t,ht⟩ + 0))
  rw [← smul_add, smul_add (-d k), add_zero, add_assoc]

theorem duhamel_equation (x : Series T) :
    Equation hT b (duhamel hT b x) (pressure x) := by
  intro k t ht
  let y := response hT b (pressure x)
  let z := shift b (decode y)
  have a := heatForce_deriv hT b k (pressure x k) ht
  rw [← response_coeff, heatEval_eq hT _ ht, heatEval_eq hT _ ht] at a
  have c := heatForce_deriv hT b k (z k) ht
  rw [← response_coeff, heatEval_eq hT _ ht, heatEval_eq hT _ ht] at c
  change HasDerivWithinAt (heatEval hT (coeff k (resolve hT b y)))
    (rate b (resolve hT b y) (pressure x) k ⟨t,ht⟩) _ _
  rw [rate, shift_resolve, resolve_eq, map_add]
  refine (a.add c).congr_deriv ?_
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_add, y, z]
  abel

theorem detector_equation : Equation hT true (detectorPath hT) 0 := by
  intro k t ht
  rw [rate, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, shift_apply]
  simpa only [lp.coeFn_zero, Pi.zero_apply, ContinuousMap.zero_apply, add_zero, decode_apply,
    heatDir, ↓reduceIte] using detectorPath_deriv hT k ht

variable {hT b} {x y f g : Series T}

theorem Equation.add (hx : Equation hT b x f) (hy : Equation hT b y g) :
    Equation hT b (x+y) (f+g) := by
  intro k t ht
  rw [map_add]
  refine ((hx k t ht).add (hy k t ht)).congr_deriv ?_
  change (rate b x f k + rate b y g k) ⟨t,ht⟩ = _
  apply congrArg (fun u : Path T => u ⟨t,ht⟩)
  simp only [rate, map_add, lp.coeFn_add, Pi.add_apply, smul_add]
  abel

theorem Equation.smul (hx : Equation hT b x f) (c : ℝ) :
    Equation hT b (c • x) (c • f) := by
  intro k t ht
  rw [map_smul]
  refine ((hx k t ht).const_smul c).congr_deriv ?_
  change (c • rate b x f k) ⟨t,ht⟩ = _
  apply congrArg (fun u : Path T => u ⟨t,ht⟩)
  simp only [rate, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_add]
  simp only [smul_comm c]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.rate_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.rate_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.linear_equation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.linear_equation

/-- info: 'Navier.Shear.Nonlinear.Fourier.duhamel_equation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.duhamel_equation
