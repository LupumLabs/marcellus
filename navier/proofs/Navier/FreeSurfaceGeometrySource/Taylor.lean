import Navier.FreeSurfaceGeometrySource.Calculus

/-! Exact-real local variation bounds for the declared native-word graph.
The constants are concrete inequalities, discharged by the emitted rates. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Taylor

open free_surface.geometry Arithmetic Set

theorem clearance_remainder {graph : Graph} {words : RayWords} {center parameter bound : ℝ}
    (bounded : ∀ t, |Calculus.second graph words t| ≤ bound) :
    |Meaning.clearance graph words parameter-Meaning.clearance graph words center-
        Meaning.derivative graph words center*(parameter-center)| ≤
      bound*(parameter-center)^2/2 := by
  by_cases equal : center = parameter
  · subst parameter
    simp
  · have unique : UniqueDiffOn ℝ (uIcc center parameter) := by
      apply uniqueDiffOn_Icc
      exact min_lt_max.mpr equal
    have firstWithin : derivWithin (Meaning.clearance graph words) (uIcc center parameter) center =
        Meaning.derivative graph words center :=
      (Calculus.clearance_deriv graph words center).hasDerivWithinAt.derivWithin
        (unique center left_mem_uIcc)
    have first : deriv (Meaning.clearance graph words) = Meaning.derivative graph words :=
      deriv_eq (Calculus.clearance_deriv graph words)
    have second : iteratedDeriv 2 (Meaning.clearance graph words) = Calculus.second graph words := by
      rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, first]
      exact deriv_eq (Calculus.derivative_deriv graph words)
    have polynomial : taylorWithinEval (Meaning.clearance graph words) 1 (uIcc center parameter)
        center parameter = Meaning.clearance graph words center+
          (parameter-center)*Meaning.derivative graph words center := by
      rw [show (1 : ℕ) = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
        iteratedDerivWithin_one, firstWithin]
      simp
    obtain ⟨witness, _, formula⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := 1) equal (Calculus.clearance_contDiff graph words).contDiffOn
    rw [polynomial] at formula
    norm_num only [Nat.add_zero, Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat] at formula
    rw [second] at formula
    have same : Meaning.clearance graph words parameter-Meaning.clearance graph words center-
        Meaning.derivative graph words center*(parameter-center) =
        Calculus.second graph words witness*(parameter-center)^2/2 := by linarith
    rw [same, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (parameter-center))]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bounded witness) (sq_nonneg _)) (by norm_num)

theorem derivative_variation {graph : Graph} {words : RayWords} {center parameter bound : ℝ}
    (bounded : ∀ t, |Calculus.second graph words t| ≤ bound) :
    |Meaning.derivative graph words parameter-Meaning.derivative graph words center| ≤
      bound*|parameter-center| := by
  have included := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Meaning.derivative graph words) (f' := Calculus.second graph words)
    (s := Set.univ) (x := center) (y := parameter)
    (fun t _ => (Calculus.derivative_deriv graph words t).hasDerivWithinAt)
    (fun t _ => by simpa only [Real.norm_eq_abs] using bounded t)
    convex_univ (mem_univ center) (mem_univ parameter)
  simpa only [Real.norm_eq_abs] using included

theorem gradient_variation {graph : Graph} {words : RayWords} {axis : Fin 2}
    {center parameter bound : ℝ}
    (bounded : ∀ t, |Calculus.gradientChange graph words axis t| ≤ bound) :
    |Calculus.slopeAlong graph words axis parameter-Calculus.slopeAlong graph words axis center| ≤
      bound*|parameter-center| := by
  have included := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Calculus.slopeAlong graph words axis) (f' := Calculus.gradientChange graph words axis)
    (s := Set.univ) (x := center) (y := parameter)
    (fun t _ => (Calculus.slope_deriv graph words axis t).hasDerivWithinAt)
    (fun t _ => by simpa only [Real.norm_eq_abs] using bounded t)
    convex_univ (mem_univ center) (mem_univ parameter)
  simpa only [Real.norm_eq_abs] using included

theorem clearance_variation {graph : Graph} {words : RayWords}
    {center parameter bound radius : ℝ}
    (bounded : ∀ t, |Calculus.second graph words t| ≤ bound)
    (boundNonnegative : 0 ≤ bound) (radiusNonnegative : 0 ≤ radius)
    (distance : |parameter-center| ≤ radius) :
    |Meaning.clearance graph words parameter-Meaning.clearance graph words center| ≤
      |Meaning.derivative graph words center| * radius+bound*radius^2/2 := by
  have remainder := clearance_remainder (center := center) (parameter := parameter) bounded
  have squareDistance := (sq_le_sq₀ (abs_nonneg _) radiusNonnegative).mpr distance
  rw [sq_abs] at squareDistance
  have same : Meaning.clearance graph words parameter-Meaning.clearance graph words center =
      (Meaning.clearance graph words parameter-Meaning.clearance graph words center-
        Meaning.derivative graph words center*(parameter-center))+
        Meaning.derivative graph words center*(parameter-center) := by ring
  calc
    |Meaning.clearance graph words parameter-Meaning.clearance graph words center| ≤
        |Meaning.clearance graph words parameter-Meaning.clearance graph words center-
          Meaning.derivative graph words center*(parameter-center)|+
          |Meaning.derivative graph words center*(parameter-center)| := by
      conv_lhs => rw [same]
      exact abs_add_le _ _
    _ ≤ bound*(parameter-center)^2/2+|Meaning.derivative graph words center| * radius := by
      rw [abs_mul]
      exact add_le_add remainder (mul_le_mul_of_nonneg_left distance (abs_nonneg _))
    _ ≤ bound*radius^2/2+|Meaning.derivative graph words center| * radius := by
      gcongr
    _ = |Meaning.derivative graph words center| * radius+bound*radius^2/2 := by ring

#print axioms clearance_variation
#print axioms clearance_remainder
#print axioms derivative_variation
#print axioms gradient_variation

end Navier.FreeSurfaceGeometrySource.Taylor
