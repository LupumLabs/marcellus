import Max.BackwardEuler.ImplicitEulerLossRelative

/-! # Three positive rates obstruct an identity-plus-flow mixture -/

namespace Max.BackwardEulerRankThreeControls

open Matrix LossRelative
open scoped Matrix NNReal

set_option autoImplicit false

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private def rates : Fin 3 → ℝ := ![1, 2, 3]

/-- Three distinct positive rates, with no stationary coordinate. -/
def generator : Matrix (Fin 3) (Fin 3) ℝ := diagonal rates

private theorem rate_pos (i : Fin 3) : 0 < rates i := by
  fin_cases i <;> norm_num [rates, Matrix.cons_val_two]

theorem generator_psd : generator.PosSemidef := Matrix.PosSemidef.diagonal fun i =>
  (rate_pos i).le

theorem generator_rank : generator.rank = 3 := by
  classical
  rw [generator, Matrix.rank_diagonal]
  have h (i : Fin 3) : rates i ≠ 0 := (rate_pos i).ne'
  simpa using Fintype.card_congr (Equiv.subtypeUnivEquiv h)

private noncomputable def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem eigen_axis (i : Fin 3) : generator.toEuclideanLin (axis i) = rates i • axis i := by
  apply WithLp.ofLp_injective 2
  change (diagonal rates) *ᵥ (axis i).ofLp = rates i • (axis i).ofLp
  funext j
  by_cases h : j = i
  · subst j
    simp [axis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  · simp [axis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, h]

private theorem incompatible_moments (s θ : ℝ) (first : 1 / 2 = (1 - θ) + θ * s)
    (second : 1 / 3 = (1 - θ) + θ * s ^ 2) (third : 1 / 4 = (1 - θ) + θ * s ^ 3) :
    False := by
  have hθ : θ * (1 - s) = 1 / 2 := by linarith only [first]
  have hs : s = 1 / 3 := by
    nlinarith only [hθ, congrArg (fun x : ℝ => x * s) hθ, second]
  have hθ' : θ = 3 / 4 := by
    rw [hs] at hθ
    linarith only [hθ]
  norm_num [hs, hθ'] at third

/-- Even arbitrary real weights summing to one cannot express this unit
backward Euler step using the identity and a single exact flow. -/
theorem no_identity_plus_one_flow :
    ¬ ∃ (t : ℝ≥0) (θ : ℝ), implicitEuler generator 1 =
      (1 - θ) • (1 : Module.End ℝ Space) + θ • exactFlow generator t := by
  rintro ⟨t, θ, mixture⟩
  have scalar (i : Fin 3) :
      (1 + rates i)⁻¹ = (1 - θ) + θ * Real.exp (-(t : ℝ) * rates i) := by
    have h := LinearMap.congr_fun mixture (axis i)
    change implicitEuler generator 1 (axis i) =
      (1 - θ) • axis i + θ • exactFlow generator t (axis i) at h
    rw [implicitEuler_apply_of_eigen generator_psd 1 (rate_pos i).le (eigen_axis i),
      exactFlow_apply_of_eigen t (eigen_axis i)] at h
    have atAxis := congrArg (fun z : Space => z.ofLp i) h
    simpa [axis, smul_smul, Pi.smul_apply, smul_eq_mul, neg_mul] using atAxis
  let s := Real.exp (-(t : ℝ))
  have exp2 : Real.exp (-((t : ℝ) * 2)) = s ^ 2 := by
    simpa [s, neg_mul, mul_comm] using (Real.exp_nat_mul (-(t : ℝ)) 2)
  have exp3 : Real.exp (-((t : ℝ) * 3)) = s ^ 3 := by
    simpa [s, neg_mul, mul_comm] using (Real.exp_nat_mul (-(t : ℝ)) 3)
  have h1 := scalar 0
  have h2 := scalar 1
  have h3 := scalar 2
  norm_num [rates, Matrix.cons_val_two, exp2, exp3] at h1 h2 h3
  exact incompatible_moments s θ (by simpa [s, one_div] using h1)
    (by simpa [one_div] using h2) (by simpa [one_div] using h3)

/-- info: 'Max.BackwardEulerRankThreeControls.no_identity_plus_one_flow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_identity_plus_one_flow

/-- Two strictly positive durations with equal weights match all three rates.
The exponential bases are the two-node quadrature points on the unit interval. -/
theorem exists_two_positive_flows :
    ∃ s t : ℝ≥0, 0 < s ∧ 0 < t ∧ implicitEuler generator 1 =
      (1 / 2 : ℝ) • exactFlow generator s + (1 / 2 : ℝ) • exactFlow generator t := by
  let offset := Real.sqrt (1 / 12)
  let left := 1 / 2 - offset
  let right := 1 / 2 + offset
  have hnonneg : 0 ≤ offset := Real.sqrt_nonneg _
  have hlt : offset < 1 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq : offset ^ 2 = 1 / 12 := Real.sq_sqrt (by norm_num)
  have hleft : left ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [left]
    constructor <;> linarith
  have hright : right ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [right]
    constructor <;> linarith
  let time (a : ℝ) (ha : a ∈ Set.Ioo 0 1) : ℝ≥0 :=
    ⟨-Real.log a, (neg_pos.mpr (Real.log_neg ha.1 ha.2)).le⟩
  have time_pos (a : ℝ) (ha : a ∈ Set.Ioo 0 1) : 0 < time a ha :=
    neg_pos.mpr (Real.log_neg ha.1 ha.2)
  have exp_time (a : ℝ) (ha : a ∈ Set.Ioo 0 1) (j : ℕ) :
      Real.exp (-((time a ha : ℝ) * (j : ℝ))) = a ^ j := by
    change Real.exp (-(-Real.log a * (j : ℝ))) = _
    rw [show -(-Real.log a * (j : ℝ)) = (j : ℝ) * Real.log a by ring, Real.exp_nat_mul,
      Real.exp_log ha.1]
  have rate_nat (i : Fin 3) : rates i = ((i.val + 1 : ℕ) : ℝ) := by
    fin_cases i <;> norm_num [rates, Matrix.cons_val_two]
  have moment (i : Fin 3) :
      (1 + ((i.val + 1 : ℕ) : ℝ))⁻¹ =
        1 / 2 * left ^ (i.val + 1) + 1 / 2 * right ^ (i.val + 1) := by
    fin_cases i <;> norm_num [left, right] <;> nlinarith only [hsq]
  refine ⟨time left hleft, time right hright, time_pos left hleft, time_pos right hright, ?_⟩
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change implicitEuler generator 1 (axis i) =
    ((1 / 2 : ℝ) • exactFlow generator (time left hleft) +
      (1 / 2 : ℝ) • exactFlow generator (time right hright)) (axis i)
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    implicitEuler_apply_of_eigen generator_psd 1 (rate_pos i).le (eigen_axis i),
    exactFlow_apply_of_eigen _ (eigen_axis i), NNReal.coe_one, one_mul, smul_smul, ← add_smul]
  congr 1
  rw [rate_nat, exp_time left hleft, exp_time right hright]
  exact moment i

/-- info: 'Max.BackwardEulerRankThreeControls.exists_two_positive_flows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_two_positive_flows

end Max.BackwardEulerRankThreeControls
