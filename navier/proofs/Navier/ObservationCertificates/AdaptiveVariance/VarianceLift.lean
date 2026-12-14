import Navier.ObservationCertificates.AdaptiveVariance.Moments
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! Linear polynomial tests for algebraic rows of total mass one. The full pair array keeps the
ordered-pair formula explicit. Its two off-diagonal entries represent the same
product of masses on a lifted cut. -/

namespace Navier.ObservationCertificates.AdaptiveVariance

variable {I O : Type*} [Fintype I]

/-- The mass outer product, centered first-moment row and variance polynomial. -/
abbrev LiftState (I : Type*) := (I × I → ℚ) × (I → ℚ) × ℚ

def MomentRows.lift (z : MomentRows I) : LiftState I :=
  (fun ij => z.mass ij.1 * z.mass ij.2, fun i => z.first i - z.mean * z.mass i, z.variancePolynomial)

/-- Extract the polynomial coordinate of a lifted signed row. -/
def variancePolynomialOutput : Module.Dual ℚ (LiftState I) :=
  (LinearMap.snd ℚ (I → ℚ) ℚ).comp (LinearMap.snd ℚ _ _)

private def weighted {J : Type*} [Fintype J] (f : J → ℚ) : Module.Dual ℚ (J → ℚ) where
  toFun p := ∑ i, p i * f i
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem weighted_apply {J : Type*} [Fintype J] (f p : J → ℚ) :
    weighted f p = ∑ i, p i * f i := rfl

private def pairTest (f g : I → ℚ) : Module.Dual ℚ (I × I → ℚ) :=
  weighted fun ij => f ij.1 * g ij.2

private theorem pairTest_lift (f g p : I → ℚ) :
    pairTest f g (fun ij => p ij.1 * p ij.2) = weighted f p * weighted g p := by
  rw [pairTest, weighted_apply, Fintype.sum_prod_type, weighted_apply f, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem sum_weighted (p : I → ℚ) (f : I → I → ℚ) :
    (∑ j, ∑ i, p i * f i j) = ∑ i, p i * ∑ j, f i j := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

variable [Fintype O] [DecidableEq I]

private def oneStepFirst (t : RoutedTable I O) (i : I) : ℚ := ∑ j, t.firstReward i j

private def oneStepSecond (t : RoutedTable I O) (i : I) : ℚ := ∑ j, t.secondReward i j

/-- The whole table acts on the lifted coordinates without using the accrued mean. -/
def liftAdvance (t : RoutedTable I O) : LiftState I →ₗ[ℚ] LiftState I :=
  let pairMass := LinearMap.fst ℚ (I × I → ℚ) ((I → ℚ) × ℚ)
  let centered := (LinearMap.fst ℚ (I → ℚ) ℚ).comp (LinearMap.snd ℚ _ _)
  let m := oneStepFirst t
  let q := oneStepSecond t
  let pairNext := LinearMap.pi fun jk : I × I =>
    (pairTest (fun i => t.transition i jk.1) (fun i => t.transition i jk.2)).comp pairMass
  let centeredNext := LinearMap.pi fun j =>
    (weighted (fun i => t.transition i j)).comp centered +
      (pairTest (fun i => t.firstReward i j) (fun _ => 1)).comp pairMass -
      (pairTest m (fun i => t.transition i j)).comp pairMass
  let varianceNext := variancePolynomialOutput + 2 • (weighted m).comp centered +
    (pairTest q (fun _ => 1)).comp pairMass - (pairTest m m).comp pairMass
  pairNext.prod (centeredNext.prod varianceNext)

private theorem step_mean (z : MomentRows I) {t : RoutedTable I O} (ht : t.Stochastic) :
    (z.step t).mean = z.mean + weighted (oneStepFirst t) z.mass := by
  simp only [MomentRows.mean, MomentRows.step, Finset.sum_add_distrib, sum_weighted,
    t.transition_row_sum ht, mul_one, weighted_apply, oneStepFirst]

private theorem step_second (z : MomentRows I) {t : RoutedTable I O} (ht : t.Stochastic) :
    (z.step t).totalSecond = z.totalSecond + 2 * weighted (oneStepFirst t) z.first +
      weighted (oneStepSecond t) z.mass := by
  simp only [MomentRows.totalSecond, MomentRows.step, Finset.sum_add_distrib, sum_weighted,
    t.transition_row_sum ht, mul_one, weighted_apply, oneStepFirst, oneStepSecond,
    ← Finset.mul_sum, mul_left_comm]

omit [DecidableEq I] in
private theorem centered_weighted (z : MomentRows I) (f : I → ℚ) :
    weighted f (fun i => z.first i - z.mean * z.mass i) =
      weighted f z.first - z.mean * weighted f z.mass := by
  simp only [weighted_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

/-- Stochasticity and unit total mass give this algebraic lift identity for signed rows. -/
theorem liftAdvance_lift (z : MomentRows I) (hz : z.totalMass = 1)
    {t : RoutedTable I O} (ht : t.Stochastic) :
    liftAdvance t z.lift = (z.step t).lift := by
  have one : weighted (fun _ => 1) z.mass = 1 := by
    simpa [weighted_apply, MomentRows.totalMass] using hz
  have mass_next (j) : (z.step t).mass j = weighted (fun i => t.transition i j) z.mass := rfl
  have first_next (j) : (z.step t).first j = weighted (fun i => t.transition i j) z.first +
      weighted (fun i => t.firstReward i j) z.mass := by
    simp only [MomentRows.step, weighted_apply, Finset.sum_add_distrib]
  refine Prod.ext (funext fun jk => ?_) (Prod.ext (funext fun j => ?_) ?_) <;>
    simp [liftAdvance, variancePolynomialOutput, MomentRows.lift, Function.prod]
  · rw [pairTest_lift, mass_next, mass_next]
  · rw [centered_weighted, pairTest_lift, pairTest_lift, one, mul_one, first_next, step_mean z ht,
      mass_next]
    ring
  · rw [centered_weighted, pairTest_lift, pairTest_lift, one, mul_one,
      MomentRows.variancePolynomial, MomentRows.variancePolynomial, step_second z ht, step_mean z ht]
    ring

end Navier.ObservationCertificates.AdaptiveVariance
