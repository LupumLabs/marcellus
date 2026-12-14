import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.GevreyTransport

/-! The coefficient energy of the capped Gevrey transport commutator. -/

namespace Navier.Stokes3Analytic.GevreyTransport

open Energy

/-- Ordinary finite enstrophy suffices at each finite cap. -/
theorem weightedCoeff_inD {θ K : ℝ} (radius : 0 ≤ θ) {L : Lengths} {e : Coeff}
    (derivative : InD L e) : InD L (weightedCoeff θ K L e) := by
  unfold InD at derivative ⊢
  refine (derivative.mul_left ((Real.exp (θ * K)) ^ 2)).of_nonneg_of_le
    (fun _ => by positivity) fun l => ?_
  have capped_le : cappedWeight θ K L l ≤ Real.exp (θ * K) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) radius)
  rw [norm_weightedCoeff]
  calc
    _ = cappedWeight θ K L l ^ 2 * (‖kappa L l‖ ^ 2 * ‖e l‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le capped_le 2) (by positivity)

/-- Weighted Cauchy–Schwarz and translation invariance give the squared `ℓ²` estimate
with the first weighted moment of the centre. -/
theorem commutator_inE_and_energy_le {θ K : ℝ} (radius : 0 ≤ θ) (cap : 0 ≤ K)
    {L : Lengths} {s : Finset Mode} {z e : Coeff} (centre : FiniteSupport s z)
    (derivative : InD L e) :
    InE (commutator θ K L z e) ∧
      energy (commutator θ K L z e) ≤ (θ * H θ L z) ^ 2 * enstrophy L (weightedCoeff θ K L e) := by
  let a : Mode → ℝ := fun j => ‖kappa L j‖ * weight θ L j * ‖z j‖
  let b : Mode → ℝ := fun l => ‖kappa L l‖ * ‖weightedCoeff θ K L e l‖
  let A : ℝ := ∑ j ∈ s, a j
  have ha (j : Mode) : 0 ≤ a j :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (weight_pos θ L j).le) (norm_nonneg _)
  have hb : Summable fun l => b l ^ 2 := by
    simpa only [InD, b, mul_pow] using weightedCoeff_inD (K := K) radius derivative
  have shifted (j : Mode) : Summable fun l => a j * b (l - j) ^ 2 :=
    ((Equiv.subRight j).summable_iff.mpr hb).mul_left _
  have sum_summable : Summable fun l => ∑ j ∈ s, a j * b (l - j) ^ 2 :=
    (hasSum_sum fun j (_ : j ∈ s) => (shifted j).hasSum).summable
  have major : Summable fun l => (θ ^ 2 * A) * ∑ j ∈ s, a j * b (l - j) ^ 2 :=
    sum_summable.mul_left _
  have pointwise (l : Mode) : ‖commutator θ K L z e l‖ ^ 2 ≤
      (θ ^ 2 * A) * ∑ j ∈ s, a j * b (l - j) ^ 2 := by
    have norm_le : ‖commutator θ K L z e l‖ ≤ θ * ∑ j ∈ s, a j * b (l - j) := by
      simpa only [a, b, norm_weightedCoeff, mul_assoc] using
        (norm_commutator_le (z := z) (e := e) radius cap s centre l)
    have square_le : (∑ j ∈ s, a j * b (l - j)) ^ 2 ≤
        A * ∑ j ∈ s, a j * b (l - j) ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j _ => ha j)
        (fun j _ => mul_nonneg (ha j) (sq_nonneg _)) fun j _ => ?_
      exact (by ring : (a j * b (l - j)) ^ 2 = a j * (a j * b (l - j) ^ 2)).le
    calc
      _ ≤ (θ * ∑ j ∈ s, a j * b (l - j)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) norm_le 2
      _ = θ ^ 2 * (∑ j ∈ s, a j * b (l - j)) ^ 2 := mul_pow _ _ _
      _ ≤ θ ^ 2 * (A * ∑ j ∈ s, a j * b (l - j) ^ 2) :=
        mul_le_mul_of_nonneg_left square_le (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have finiteEnergy : InE (commutator θ K L z e) :=
    major.of_nonneg_of_le (fun _ => sq_nonneg _) pointwise
  have sum_a : A = H θ L z := by
    rw [H, tsum_eq_sum (s := s) fun j outside => by simp [centre j outside]]
    exact Finset.sum_congr rfl fun j _ => by simp only [a, mul_comm (weight θ L j)]
  have sum_b : ∑' l, b l ^ 2 = enstrophy L (weightedCoeff θ K L e) := by
    simp only [b, mul_pow, enstrophy]
  have sum_major : ∑' l, (∑ j ∈ s, a j * b (l - j) ^ 2) =
      A * enstrophy L (weightedCoeff θ K L e) := by
    rw [Summable.tsum_finsetSum (fun j _ => shifted j), show A = ∑ j ∈ s, a j from rfl,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have reindex : (∑' l, b (l - j) ^ 2) = ∑' l, b l ^ 2 :=
      (Equiv.subRight j).tsum_eq fun l => b l ^ 2
    rw [tsum_mul_left, reindex, sum_b]
  refine ⟨finiteEnergy, ?_⟩
  calc
    energy (commutator θ K L z e) ≤ ∑' l, (θ ^ 2 * A) * ∑ j ∈ s, a j * b (l - j) ^ 2 :=
      Summable.tsum_le_tsum pointwise finiteEnergy major
    _ = (θ * H θ L z) ^ 2 * enstrophy L (weightedCoeff θ K L e) := by
      rw [tsum_mul_left, sum_major, sum_a]
      ring

end Navier.Stokes3Analytic.GevreyTransport

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.weightedCoeff_inD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.weightedCoeff_inD

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.commutator_inE_and_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.commutator_inE_and_energy_le
