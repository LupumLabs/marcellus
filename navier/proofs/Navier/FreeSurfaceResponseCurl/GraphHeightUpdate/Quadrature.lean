import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Spectrum

/-! The native rule integrates signed spatial coefficients before any
projection or squaring. Its time degree covers each Cartesian term. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (value rational value_rational)
open GraphWindImpulse (Trajectory TimeSpectrum timeValue)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

/-- The maximum combined degree in height from depth substitution and the
graph slope. The depth primitive for the horizontal discharge fits as well. -/
def chartDegree (c : Trajectory) : ℕ :=
  max (c.order .poloidal) (c.order .transverse) + 1

def nodeDegree (c : Trajectory) : ℕ :=
  (chartDegree c + 1) * c.temporalDegree

abbrev Node (c : Trajectory) := Fin (nodeDegree c + 1)

def node (c : Trajectory) (i : Node c) : ℚ := GraphWindImpulse.uniformNode i

private theorem nodeDegree_pos (c : Trajectory) : 0 < nodeDegree c := by
  unfold nodeDegree chartDegree Trajectory.temporalDegree
  cases c.receipt.method <;> positivity

theorem node_injective (c : Trajectory) : Function.Injective (node c) :=
  GraphWindImpulse.uniformNode_injective (nodeDegree_pos c)

def weight (c : Trajectory) (i : Node c) : ℚ :=
  GraphWindImpulse.weight (node c) i

/-- The native integer-factor loop gives the signed cardinal weights of
the same real quadrature rule used in the integral proof. -/
theorem weight_numerator (c : Trajectory) (i : Node c) :
    weight c i = ∑ j : Node c, ((GraphWindImpulse.uniformCardinalNumerator i).coeff j.val : ℚ) /
      ((GraphWindImpulse.uniformCardinalDenominator i : ℚ) * (j.val + 1 : ℚ)) :=
  GraphWindImpulse.uniformWeight_numerator (nodeDegree_pos c) i

theorem rateTime_degree (c : Trajectory) : (rateTime c).natDegree ≤ nodeDegree c := by
  have trace (a : Fin 3) :
      (traceTime c a (GraphWindImpulse.depthTime c)).natDegree ≤
        c.temporalDegree + profileDegree c a * c.temporalDegree :=
    (traceTime_degree _ _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (GraphWindImpulse.depthTime_degree c)) _)
  have hvertical : profileDegree c 2 ≤ chartDegree c := by
    change c.order .poloidal + 1 ≤ max (c.order .poloidal) (c.order .transverse) + 1
    omega
  have budget : c.temporalDegree + chartDegree c * c.temporalDegree = nodeDegree c := by
    simp [nodeDegree, Nat.add_mul, Nat.add_comm]
  unfold rateTime
  refine (natDegree_sub_le_of_le ?_ ?_).trans (max_le le_rfl le_rfl)
  · refine (natDegree_sub_le_of_le ?_ ?_).trans (max_le le_rfl le_rfl)
    · rw [← budget]
      exact (trace 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hvertical) _)
    · apply natDegree_sum_le_of_forall_le
      intro j _
      have term := natDegree_mul_le_of_le (trace j.castSucc) (GraphWindImpulse.slopeTime_degree c j)
      rw [profileDegree, Fin.lastCases_castSucc] at term
      simpa [← budget, chartDegree, Nat.add_mul, Nat.add_assoc] using term
  · have flat := traceTime_degree c 2 1
    rw [natDegree_one, Nat.mul_zero, Nat.add_zero] at flat
    rw [← budget]
    exact flat.trans (Nat.le_add_right _ _)

private def pointPolynomial (c : Trajectory) (x : Horizontal) (f : TimeSpectrum) : Polynomial ℝ :=
  f.sum fun j a => monomial j (value (c.parameters.fundamental • x) a).re

private theorem pointPolynomial_degree (c : Trajectory) (x : Horizontal) (f : TimeSpectrum) :
    (pointPolynomial c x f).natDegree ≤ f.natDegree := by
  unfold pointPolynomial Polynomial.sum
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp j hj)

private theorem pointPolynomial_eval (c : Trajectory) (θ : ℝ) (x : Horizontal) (f : TimeSpectrum) :
    (pointPolynomial c x f).eval θ = (timeValue c.parameters θ x f).re := by
  change _ = (f.eval₂ _ (θ : ℂ)).re
  simp only [pointPolynomial, eval₂_eq_sum, Polynomial.sum, eval_finsetSum, eval_monomial,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- The native accumulation uses the physical duration once and keeps every
signed wave, including any constant term that has to cancel. -/
def spectrum (c : Trajectory) : ExactSpectrum :=
  ∑ i : Node c, rational (c.duration * weight c i) * sampleRate c (node c i)

/-- The physical height impulse is the synthesis of the native signed
accumulator at every physical horizontal point. -/
theorem value_spectrum (c : Trajectory) (x : Horizontal) :
    value (c.parameters.fundamental • x) (spectrum c) = (impulse c x : ℂ) := by
  let f := pointPolynomial c x (rateTime c)
  have eval (θ : ℝ) : f.eval θ = rate c θ x := by
    rw [pointPolynomial_eval, timeValue_rateTime, Complex.ofReal_re]
  have degree : f.natDegree < nodeDegree c + 1 :=
    Nat.lt_succ_of_le ((pointPolynomial_degree _ _ _).trans (rateTime_degree c))
  simp only [spectrum, map_sum, map_mul, value_rational, value_sampleRate, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  unfold impulse
  simp_rw [← eval]
  rw [GraphWindImpulse.quadrature_exact (node_injective c) _ degree, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast [weight]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
