import Max.BackwardEuler.BackwardEulerTransformedCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Euler moment regeneration from cutoff slack

Keep the Euler density on the upper interval. A scaled finite law supplies the
remaining mass and moments. Any nonnegative support deficit therefore bounds
its own integral on a cap of controlled width.
-/

namespace Max.LossRelative

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false
noncomputable section

/-- Euler's density on the positive unit interval. -/
def eulerMomentDensity (γ x : ℝ) : ℝ := γ⁻¹ * x ^ (γ⁻¹ - 1)

private theorem intervalIntegrable_eulerMomentDensity_mul {γ a b : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => eulerMomentDensity γ x * f x) volume a b := by
  have hp : -1 < γ⁻¹ - 1 := by linarith only [inv_pos.mpr hγ]
  exact ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul γ⁻¹).mul_continuousOn
    hf.continuousOn

/-- The restriction to `[κ,1]` supplies the complement of the scaled Euler moment. -/
theorem eulerMomentDensity_integral_power {γ κ : ℝ} (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (d : ℕ) :
    (∫ x in κ..1, eulerMomentDensity γ x * x ^ d) =
      eulerPowerMoment γ d * (1 - κ ^ (γ⁻¹ + (d : ℝ))) := by
  have hexp : 0 < γ⁻¹ + (d : ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hγ) (Nat.cast_nonneg d)
  have hcoeff : γ⁻¹ / (γ⁻¹ + (d : ℝ)) = eulerPowerMoment γ d := by
    have hden : 0 < 1 + γ * (d : ℝ) := by positivity
    unfold eulerPowerMoment
    field_simp [hγ.ne', hexp.ne', hden.ne']
  calc
    _ = γ⁻¹ * (∫ x in κ..1, x ^ (γ⁻¹ + (d : ℝ) - 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hκ1
      intro x hx
      have hx0 := hκ.trans_lt hx.1
      change eulerMomentDensity γ x * x ^ d = γ⁻¹ * x ^ (γ⁻¹ + (d : ℝ) - 1)
      rw [eulerMomentDensity, mul_assoc, ← Real.rpow_add_natCast hx0.ne',
        show γ⁻¹ - 1 + (d : ℝ) = γ⁻¹ + (d : ℝ) - 1 by ring]
    _ = _ := by
      rw [integral_rpow (Or.inl (by linarith only [hexp])), sub_add_cancel, Real.one_rpow,
        ← mul_div_assoc, mul_div_right_comm, hcoeff]

variable {J I : Type*} [Fintype J] [Fintype I]

/-- Integration on the Euler tail and evaluation against the scaled finite law. -/
def regeneratedEulerIntegral {γ : ℝ} (hγ : 0 < γ) (κ : ℝ) (node weight : J → ℝ) :
    C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ x in κ..1, eulerMomentDensity γ x * f x) +
    κ ^ γ⁻¹ * ∑ j, weight j * f (κ * node j)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib,
      intervalIntegral.integral_add (intervalIntegrable_eulerMomentDensity_mul hγ f.continuous)
        (intervalIntegrable_eulerMomentDensity_mul hγ g.continuous)]
    abel
  map_smul' r f := by
    simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ r, intervalIntegral.integral_const_mul, ← Finset.mul_sum]
    ring

theorem regeneratedEulerIntegral_apply {γ : ℝ} (hγ : 0 < γ) (κ : ℝ)
    (node weight : J → ℝ) (f : C(ℝ, ℝ)) :
    regeneratedEulerIntegral hγ κ node weight f =
      (∫ x in κ..1, eulerMomentDensity γ x * f x) +
        κ ^ γ⁻¹ * ∑ j, weight j * f (κ * node j) := rfl

/-- Scaling the nodes by `κ` and the mass by `κ^(1/γ)` exactly restores a matched moment. -/
theorem regeneratedEulerIntegral_power {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (node weight : J → ℝ) (d : ℕ)
    (moment : ∑ j, weight j * node j ^ d = eulerPowerMoment γ d) :
    regeneratedEulerIntegral hγ κ node weight (ContinuousMap.id ℝ ^ d) =
      eulerPowerMoment γ d := by
  have hexp : 0 < γ⁻¹ + (d : ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hγ) (Nat.cast_nonneg d)
  have scaled : (∑ j, weight j * (κ * node j) ^ d) = κ ^ d * eulerPowerMoment γ d := by
    simp_rw [mul_pow, mul_left_comm _ (κ ^ d), ← Finset.mul_sum, moment]
  simp only [regeneratedEulerIntegral_apply, ContinuousMap.pow_apply, ContinuousMap.id_apply]
  rw [eulerMomentDensity_integral_power hγ hκ hκ1, scaled, ← mul_assoc,
    ← Real.rpow_add_natCast' hκ hexp.ne']
  ring

/-- Regeneration preserves normalization, the degree-zero moment. -/
theorem regeneratedEulerIntegral_mass {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (node weight : J → ℝ) (mass : ∑ j, weight j = 1) :
    regeneratedEulerIntegral hγ κ node weight 1 = 1 := by
  simpa [eulerPowerMoment] using
    regeneratedEulerIntegral_power hγ hκ hκ1 node weight 0 (by simpa [eulerPowerMoment] using mass)

omit [Fintype J] in
/-- At cutoff `b`, both the continuous tail and every scaled atom remain admissible. -/
theorem eulerRegeneration_support {b c Δ : ℝ} (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hc : c ≤ 1)
    (slack : b + Δ ≤ c) {node : J → ℝ} (support : ∀ j, node j ∈ Icc c 1) :
    b ≤ (1 - Δ) * c ∧ Icc (1 - Δ) 1 ⊆ Icc b 1 ∧
      ∀ j, (1 - Δ) * node j ∈ Icc b 1 := by
  have hκ : 0 ≤ 1 - Δ := by linarith only [hb, hc, slack]
  have hκc : b ≤ (1 - Δ) * c := by
    have h := mul_le_mul_of_nonneg_left hc hΔ
    linarith only [h, slack]
  have hκ1 : (1 - Δ) * c ≤ 1 - Δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hκ
  refine ⟨hκc, fun x hx => ⟨hκc.trans (hκ1.trans hx.1), hx.2⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hκc.trans (mul_le_mul_of_nonneg_left (support j).1 hκ)
  · have h := mul_le_mul_of_nonneg_left (support j).2 hκ
    linarith only [h, hΔ]

/-- The Euler density is at least `1 / (2 * γ)` within `γ / 2` of one. -/
theorem eulerMomentDensity_floor {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hnear : 1 - x ≤ γ / 2) : (2 * γ)⁻¹ ≤ eulerMomentDensity γ x := by
  rw [show (2 * γ)⁻¹ = γ⁻¹ * (1 / 2) by simp, eulerMomentDensity]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hγ.le)
  by_cases hbig : 1 ≤ γ
  · have hp : γ⁻¹ - 1 ≤ 0 := sub_nonpos.mpr ((inv_le_one₀ hγ).2 hbig)
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans
      (by simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hx hx1 hp)
  · have hp := (one_le_inv₀ hγ).2 (le_of_not_ge hbig)
    have hBernoulli := one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith only [hx]) hp
    rw [show 1 + (x - 1) = x by ring] at hBernoulli
    have hnear' : (1 - x) / γ ≤ 1 / 2 := (div_le_iff₀ hγ).2 (by linarith only [hnear])
    rw [div_eq_mul_inv] at hnear'
    have hpow : 1 / 2 ≤ x ^ γ⁻¹ := by linarith only [hnear', hBernoulli]
    rw [Real.rpow_sub_one hx.ne', le_div_iff₀ hx]
    have hxhalf : 1 / 2 * x ≤ 1 / 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 (by norm_num : 0 ≤ (1 / 2 : ℝ))
    exact hxhalf.trans hpow

/-- The tail of a regenerated law dominates the ordinary integral of a
nonnegative continuous function on every subinterval of a thin cap. -/
theorem regeneratedEulerIntegral_ge_interval {γ b c Δ : ℝ} (hγ : 0 < γ)
    (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hc : c ≤ 1) (slack : b + Δ ≤ c)
    (node weight : J → ℝ) (support : ∀ j, node j ∈ Icc c 1) (nonneg : ∀ j, 0 ≤ weight j)
    (f : C(ℝ, ℝ)) (hf : ∀ x ∈ Icc b 1, 0 ≤ f x)
    {width lower upper : ℝ} (hcap : width ≤ min Δ γ / 2)
    (hlower : 1 - width ≤ lower) (hinterval : lower ≤ upper) (hupper : upper ≤ 1) :
    (2 * γ)⁻¹ * (∫ x in lower..upper, f x) ≤
      regeneratedEulerIntegral hγ (1 - Δ) node weight f := by
  obtain ⟨_, tailSupport, scaledSupport⟩ := eulerRegeneration_support hb hΔ hc slack support
  have hκ : 0 ≤ 1 - Δ := by linarith only [hb, hc, slack]
  have hwidth := le_min_iff.mp ((le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mp hcap)
  have hκlo : 1 - Δ ≤ lower := by linarith only [hwidth.1, hΔ, hlower]
  have density_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eulerMomentDensity γ x :=
    mul_nonneg (inv_nonneg.mpr hγ.le) (Real.rpow_nonneg hx _)
  have weighted_nonneg :
      0 ≤ᵐ[volume.restrict (Ioc (1 - Δ) 1)] (fun x => eulerMomentDensity γ x * f x) := by
    change ∀ᵐ x ∂volume.restrict (Ioc (1 - Δ) 1), 0 ≤ eulerMomentDensity γ x * f x
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => mul_nonneg
      (density_nonneg (hκ.trans hx.1.le)) (hf x (tailSupport (Ioc_subset_Icc_self hx)))
  calc
    _ = ∫ x in lower..upper, (2 * γ)⁻¹ * f x := by rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ x in lower..upper, eulerMomentDensity γ x * f x := by
      apply intervalIntegral.integral_mono_on hinterval
        ((continuous_const.mul f.continuous).intervalIntegrable _ _)
        (intervalIntegrable_eulerMomentDensity_mul hγ f.continuous)
      intro x hx
      have hxtail : x ∈ Icc (1 - Δ) 1 := ⟨hκlo.trans hx.1, hx.2.trans hupper⟩
      apply mul_le_mul_of_nonneg_right _ (hf x (tailSupport hxtail))
      exact eulerMomentDensity_floor hγ
        (by linarith only [hκ, hwidth.1, hlower, hx.1]) hxtail.2
        (by linarith only [hwidth.2, hlower, hx.1])
    _ ≤ ∫ x in (1 - Δ)..1, eulerMomentDensity γ x * f x :=
      intervalIntegral.integral_mono_interval hκlo hinterval hupper weighted_nonneg
        (intervalIntegrable_eulerMomentDensity_mul hγ f.continuous)
    _ ≤ _ := by
      rw [regeneratedEulerIntegral_apply]
      exact le_add_of_nonneg_right
        (mul_nonneg (Real.rpow_nonneg hκ _)
          (Finset.sum_nonneg fun j _ => mul_nonneg (nonneg j) (hf _ (scaledSupport j))))

/-- The difference between a support level and the sparse power curve in a direction. -/
def eulerMomentDeficit (degree : I → ℕ) (coeff : I → ℝ) (level : ℝ) : C(ℝ, ℝ) :=
  level • 1 - ∑ i, coeff i • (ContinuousMap.id ℝ ^ degree i)

@[simp]
theorem eulerMomentDeficit_apply (degree : I → ℕ) (coeff : I → ℝ) (level x : ℝ) :
    eulerMomentDeficit degree coeff level x = level - ∑ i, coeff i * x ^ degree i := by
  simp [eulerMomentDeficit, ContinuousMap.sum_apply, smul_eq_mul]

/-- A support deficit at the Euler target dominates the cap integral. The
interval can be chosen around a sample of the support polynomial. -/
theorem eulerPowerMoment_support_deficit_ge_interval {γ b c Δ : ℝ} (hγ : 0 < γ)
    (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hc : c ≤ 1) (slack : b + Δ ≤ c)
    (degree : I → ℕ) (node weight : J → ℝ) (support : ∀ j, node j ∈ Icc c 1)
    (nonneg : ∀ j, 0 ≤ weight j) (mass : ∑ j, weight j = 1)
    (moments : ∀ i, ∑ j, weight j * node j ^ degree i = eulerPowerMoment γ (degree i))
    (coeff : I → ℝ) (level : ℝ) (majorizes : ∀ x ∈ Icc b 1, ∑ i, coeff i * x ^ degree i ≤ level)
    {width lower upper : ℝ} (hcap : width ≤ min Δ γ / 2)
    (hlower : 1 - width ≤ lower) (hinterval : lower ≤ upper) (hupper : upper ≤ 1) :
    (2 * γ)⁻¹ * (∫ x in lower..upper, eulerMomentDeficit degree coeff level x) ≤
      level - ∑ i, coeff i * eulerPowerMoment γ (degree i) := by
  have hκ : 0 ≤ 1 - Δ := by linarith only [hb, hc, slack]
  have hκ1 : 1 - Δ ≤ 1 := by linarith only [hΔ]
  have weightIntegral := regeneratedEulerIntegral_ge_interval hγ hb hΔ hc slack node weight
    support nonneg (eulerMomentDeficit degree coeff level)
    (fun x hx => eulerMomentDeficit_apply degree coeff level x ▸ sub_nonneg.mpr (majorizes x hx))
    hcap hlower hinterval hupper
  have exactPower (i : I) := regeneratedEulerIntegral_power hγ hκ hκ1 node weight (degree i) (moments i)
  simpa only [eulerMomentDeficit, map_sub, map_smul, map_sum, exactPower,
    regeneratedEulerIntegral_mass hγ hκ hκ1 node weight mass, smul_eq_mul, mul_one] using weightIntegral

/-- The full cap of width at most `min Δ γ / 2` gives a support-deficit lower bound. -/
theorem eulerPowerMoment_support_deficit_ge_cap {γ b c Δ : ℝ} (hγ : 0 < γ)
    (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hc : c ≤ 1) (slack : b + Δ ≤ c)
    (degree : I → ℕ) (node weight : J → ℝ) (support : ∀ j, node j ∈ Icc c 1)
    (nonneg : ∀ j, 0 ≤ weight j) (mass : ∑ j, weight j = 1)
    (moments : ∀ i, ∑ j, weight j * node j ^ degree i = eulerPowerMoment γ (degree i))
    (coeff : I → ℝ) (level : ℝ) (majorizes : ∀ x ∈ Icc b 1, ∑ i, coeff i * x ^ degree i ≤ level)
    {width : ℝ} (hwidth : 0 ≤ width) (hcap : width ≤ min Δ γ / 2) :
    (2 * γ)⁻¹ * (∫ x in (1 - width)..1, eulerMomentDeficit degree coeff level x) ≤
      level - ∑ i, coeff i * eulerPowerMoment γ (degree i) :=
  eulerPowerMoment_support_deficit_ge_interval hγ hb hΔ hc slack degree node weight support
    nonneg mass moments coeff level majorizes hcap le_rfl (sub_le_self 1 hwidth) le_rfl

private def powerSumWithFactors (node coeff : I → ℝ) (s : Finset I) (j : ℕ) : ℝ :=
  ∑ i, coeff i * node i ^ j * ∏ k ∈ s, (node i - node k)

private theorem powerSumWithFactors_bound (node coeff : I → ℝ) {n : ℕ} {M : ℝ}
    (hnodes : ∀ i, |node i| ≤ 1)
    (hsamples : ∀ j ≤ n, |∑ i, coeff i * node i ^ j| ≤ M)
    (s : Finset I) (j : ℕ) (hcard : j + s.card ≤ n) :
    |powerSumWithFactors node coeff s j| ≤ (2 : ℝ) ^ s.card * M := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa [powerSumWithFactors] using hsamples j (by simpa using hcard)
  | insert k s hks ih =>
    rw [Finset.card_insert_of_notMem hks] at hcard ⊢
    have step : powerSumWithFactors node coeff (insert k s) j =
        powerSumWithFactors node coeff s (j + 1) - node k * powerSumWithFactors node coeff s j := by
      unfold powerSumWithFactors
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.prod_insert hks, pow_succ]
      ring
    have hnext := ih (j + 1) (by omega)
    have hcurrent := ih j (by omega)
    have hscaled : |node k * powerSumWithFactors node coeff s j| ≤ (2 : ℝ) ^ s.card * M := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hnodes k) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hcurrent)
    rw [step]
    calc
      _ ≤ |powerSumWithFactors node coeff s (j + 1)| +
          |node k * powerSumWithFactors node coeff s j| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (powerSumWithFactors node coeff s (j + 1))
            (-(node k * powerSumWithFactors node coeff s j))
      _ ≤ (2 : ℝ) ^ s.card * M + (2 : ℝ) ^ s.card * M := add_le_add hnext hscaled
      _ = _ := by rw [pow_succ]; ring

/-- Each first difference eliminates one node from the power sum and costs at
most a factor of two. After all other nodes are eliminated, their gaps bound
the remaining coefficient. -/
theorem powerSum_coefficient_bound {n : ℕ} (card : Fintype.card I = n + 1)
    (node coeff : I → ℝ) (hnodes : ∀ i, |node i| ≤ 1) {gap M : ℝ} (hgap : 0 ≤ gap)
    (separation : ∀ i k, i ≠ k → gap ≤ |node i - node k|)
    (hsamples : ∀ j ≤ n, |∑ i, coeff i * node i ^ j| ≤ M) (k : I) :
    gap ^ n * |coeff k| ≤ (2 : ℝ) ^ n * M := by
  classical
  let s := Finset.univ.erase k
  have hs : s.card = n := by simp [s, card]
  have remaining : powerSumWithFactors node coeff s 0 = coeff k * ∏ i ∈ s, (node k - node i) := by
    unfold powerSumWithFactors
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      have his : i ∈ s := by simp [s, hi]
      rw [Finset.prod_eq_zero his (sub_self (node i)), mul_zero]
    · simp
  have bound := powerSumWithFactors_bound node coeff hnodes hsamples s 0 (by simp [hs])
  rw [remaining, hs, abs_mul, Finset.abs_prod] at bound
  have lower : gap ^ n ≤ ∏ i ∈ s, |node k - node i| := by
    calc
      _ = ∏ _ ∈ s, gap := by rw [Finset.prod_const, hs]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hgap) (fun i hi =>
        separation k i (Finset.ne_of_mem_erase hi).symm)
  exact (mul_le_mul_of_nonneg_right lower (abs_nonneg _)).trans
    (by simpa only [mul_comm (|coeff k|)] using bound)

private theorem one_sub_mul_le_pow_one_sub {h : ℝ} (hh : h ≤ 1) (j : ℕ) :
    1 - (j : ℝ) * h ≤ (1 - h) ^ j := by
  simpa only [mul_neg, ← sub_eq_add_neg] using
    one_add_mul_le_pow (a := -h) (by linarith only [hh]) j

/-- A geometric grid captures one value of a nonnegative sparse deficit at
least `(h/4)^m` times the magnitude of any nonconstant coefficient. -/
theorem eulerMomentDeficit_geometric_sample {m D : ℕ} (degree : Fin m → ℕ)
    (positive : ∀ i, 0 < degree i) (bounded : ∀ i, degree i ≤ D)
    (distinct : Function.Injective degree) (coeff : Fin m → ℝ) (level : ℝ)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hdegree : (D : ℝ) * h ≤ 1 / 2)
    (nonneg : ∀ j : Fin (m + 1), 0 ≤ eulerMomentDeficit degree coeff level ((1 - h) ^ (j : ℕ)))
    (p : Fin m) :
    ∃ j : Fin (m + 1), (h / 4) ^ m * |coeff p| ≤
      eulerMomentDeficit degree coeff level ((1 - h) ^ (j : ℕ)) := by
  let e : Fin (m + 1) → ℕ := Fin.cons 0 degree
  let a : Fin (m + 1) → ℝ := Fin.cons level fun i => -coeff i
  let y (i : Fin (m + 1)) : ℝ := (1 - h) ^ e i
  have einj : Function.Injective e := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · exact fun he => ((positive j).ne' he.symm).elim
    · exact fun he => ((positive i).ne' he).elim
    · exact fun he => congrArg Fin.succ (distinct he)
  have eD (i : Fin (m + 1)) : e i ≤ D := Fin.cases (Nat.zero_le D) bounded i
  have hbase : 0 ≤ 1 - h := sub_nonneg.mpr hh1
  have hbase1 : 1 - h ≤ 1 := sub_le_self 1 hh.le
  have ylo (i : Fin (m + 1)) : 1 / 2 ≤ y i := by
    have hi : (e i : ℝ) ≤ D := by exact_mod_cast eD i
    have hih := mul_le_mul_of_nonneg_right hi hh.le
    exact (by linarith only [hih, hdegree] : 1 / 2 ≤ 1 - (e i : ℝ) * h).trans
      (one_sub_mul_le_pow_one_sub hh1 (e i))
  have yupper (i : Fin (m + 1)) : |y i| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hbase _)]
    exact pow_le_one₀ hbase hbase1
  have gap_of_lt {i k : Fin (m + 1)} (hik : e i < e k) : h / 2 ≤ y i - y k := by
    have hyk : y k ≤ y i * (1 - h) := by
      change (1 - h) ^ e k ≤ (1 - h) ^ e i * (1 - h)
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hbase hbase1 (Nat.succ_le_of_lt hik)
    have lower := mul_le_mul_of_nonneg_left (ylo i) hh.le
    linarith only [hyk, lower]
  have separation (i k : Fin (m + 1)) (hik : i ≠ k) : h / 2 ≤ |y i - y k| := by
    rcases lt_or_gt_of_ne (fun he => hik (einj he)) with hlt | hgt
    · exact (gap_of_lt hlt).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (gap_of_lt hgt).trans (le_abs_self _)
  let sample (j : Fin (m + 1)) := eulerMomentDeficit degree coeff level ((1 - h) ^ (j : ℕ))
  have identity (j : Fin (m + 1)) : (∑ i, a i * y i ^ (j : ℕ)) = sample j := by
    simp only [a, y, e, sample, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.zero_mul, pow_zero,
      mul_one, eulerMomentDeficit_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, ← pow_mul]
    congr 1
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_comm]
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ sample Finset.univ_nonempty
  have hsample (j : ℕ) (hj : j ≤ m) : |∑ i, a i * y i ^ j| ≤ sample j₀ := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    change |∑ i, a i * y i ^ (k : ℕ)| ≤ sample j₀
    rw [identity, abs_of_nonneg (nonneg k)]
    exact hmax k (Finset.mem_univ _)
  have hnorming := powerSum_coefficient_bound (by simp : Fintype.card (Fin (m + 1)) = m + 1)
    y a yupper (show 0 ≤ h / 2 by positivity) separation hsample p.succ
  simp only [a, Fin.cons_succ, abs_neg, mul_comm ((2 : ℝ) ^ m)] at hnorming
  refine ⟨j₀, ?_⟩
  have bound := (div_le_iff₀ (pow_pos (by norm_num : 0 < (2 : ℝ)) m)).2 hnorming
  rw [mul_div_right_comm, ← div_pow, show h / 2 / 2 = h / 4 by ring] at bound
  exact bound

private theorem unit_coeff_bounds {m : ℕ} (hm : 0 < m) (coeff : Fin m → ℝ)
    (unit : ∑ i, coeff i ^ 2 = 1) :
    (∀ i, |coeff i| ≤ 1) ∧ ∃ i, 1 / (m : ℝ) ≤ |coeff i| := by
  have hcoord (i : Fin m) : |coeff i| ≤ 1 := by
    have hsquare := Finset.single_le_sum (f := fun j => coeff j ^ 2)
      (fun j _ => sq_nonneg (coeff j)) (Finset.mem_univ i)
    rw [unit] at hsquare
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).1 (by simpa only [sq_abs, one_pow] using hsquare)
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun i => |coeff i|) Finset.univ_nonempty
  refine ⟨hcoord, p, (div_le_iff₀ (Nat.cast_pos.mpr hm)).2 ?_⟩
  calc
    1 = ∑ i, coeff i ^ 2 := unit.symm
    _ ≤ ∑ _ : Fin m, |coeff p| := Finset.sum_le_sum fun i hi => by
      calc
        coeff i ^ 2 = |coeff i| * |coeff i| := by rw [← pow_two, sq_abs]
        _ ≤ |coeff i| := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg (coeff i))
        _ ≤ _ := hp i hi
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private theorem eulerMomentDeficit_lipschitz {m D : ℕ} (degree : Fin m → ℕ)
    (bounded : ∀ i, degree i ≤ D) (coeff : Fin m → ℝ) (hcoeff : ∀ i, |coeff i| ≤ 1)
    (level : ℝ) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |eulerMomentDeficit degree coeff level x - eulerMomentDeficit degree coeff level y| ≤
      (m : ℝ) * (D : ℝ) * |x - y| := by
  have diff : eulerMomentDeficit degree coeff level x - eulerMomentDeficit degree coeff level y =
      ∑ i, coeff i * (y ^ degree i - x ^ degree i) := by
    simp only [eulerMomentDeficit_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hmax : max |x| |y| ≤ 1 := by
    simpa only [abs_of_nonneg hx.1, abs_of_nonneg hy.1] using max_le hx.2 hy.2
  rw [diff]
  calc
    _ ≤ ∑ i, |coeff i * (y ^ degree i - x ^ degree i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (D : ℝ) * |x - y| := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_sub_comm (y ^ degree i)]
      have hi : (degree i : ℝ) ≤ D := by exact_mod_cast bounded i
      have hpow : (max |x| |y|) ^ (degree i - 1) ≤ 1 :=
        pow_le_one₀ ((abs_nonneg x).trans (le_max_left _ _)) hmax
      calc
        _ ≤ |x ^ degree i - y ^ degree i| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoeff i) (abs_nonneg _)
        _ ≤ |x - y| * (degree i : ℝ) * (max |x| |y|) ^ (degree i - 1) :=
          abs_pow_sub_pow_le x y (degree i)
        _ ≤ |x - y| * (degree i : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ _ := by
          rw [mul_comm |x - y|]
          exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The elementary moment bound `E₁` on each support deficit in a raw
Euclidean unit direction. The geometric grid gives a sample and the
power-curve Lipschitz bound supplies an interval of large deficit. -/
theorem eulerPowerMoment_support_deficit_ge_E1 {γ b c Δ : ℝ} (hγ : 0 < γ)
    (hb : 0 ≤ b) (hΔ : 0 < Δ) (hc : c ≤ 1) (slack : b + Δ ≤ c)
    {m D : ℕ} (hm : 0 < m) (degree : Fin m → ℕ) (positive : ∀ i, 0 < degree i)
    (bounded : ∀ i, degree i ≤ D) (distinct : Function.Injective degree)
    (node weight : J → ℝ) (support : ∀ j, node j ∈ Icc c 1)
    (nonneg : ∀ j, 0 ≤ weight j) (mass : ∑ j, weight j = 1)
    (moments : ∀ i, ∑ j, weight j * node j ^ degree i = eulerPowerMoment γ (degree i))
    (coeff : Fin m → ℝ) (unit : ∑ i, coeff i ^ 2 = 1)
    (level : ℝ) (majorizes : ∀ x ∈ Icc b 1, ∑ i, coeff i * x ^ degree i ≤ level) :
    let h := min (min Δ γ) (D : ℝ)⁻¹ / (2 * (m : ℝ))
    (h / 4) ^ (2 * m) / (8 * γ * (m : ℝ) ^ 3 * (D : ℝ)) ≤
      level - ∑ i, coeff i * eulerPowerMoment γ (degree i) := by
  dsimp only
  let scale := min (min Δ γ) (D : ℝ)⁻¹
  let h := scale / (2 * (m : ℝ))
  let width := (m : ℝ) * h
  let L := (m : ℝ) * (D : ℝ)
  let ζ := (h / 4) ^ m / (m : ℝ)
  let len := ζ / (2 * L)
  change (h / 4) ^ (2 * m) / (8 * γ * (m : ℝ) ^ 3 * (D : ℝ)) ≤ _
  have hD : 0 < D := (positive ⟨0, hm⟩).trans_le (bounded ⟨0, hm⟩)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hL : 0 < L := mul_pos hm' hD'
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hm1 hD1
  have hh : 0 < h := div_pos (lt_min (lt_min hΔ hγ) (inv_pos.mpr hD')) (by positivity)
  have hscale : width = scale / 2 := by
    dsimp [width, h]
    field_simp [hm'.ne']
  have hwidth : width ≤ min Δ γ / 2 := by
    rw [hscale]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hDwidth : (D : ℝ) * width ≤ 1 / 2 := by
    rw [hscale, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hD'.le).trans_eq
      (mul_inv_cancel₀ hD'.ne')
  have hwidth_h : h ≤ width := le_mul_of_one_le_left hh.le hm1
  have hDh : (D : ℝ) * h ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hwidth_h hD'.le).trans hDwidth
  have hh1 : h ≤ 1 := by
    have hd := le_mul_of_one_le_left hh.le hD1
    linarith only [hd, hDh]
  have capSupport : Icc (1 - width) 1 ⊆ Icc b 1 := by
    have hwidthΔ : width ≤ Δ / 2 :=
      hwidth.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    exact fun x hx => ⟨by linarith only [hx.1, hwidthΔ, hΔ, hc, slack], hx.2⟩
  let sample (j : Fin (m + 1)) := (1 - h) ^ (j : ℕ)
  have grid (j : Fin (m + 1)) : sample j ∈ Icc (1 - width) 1 := by
    have hindex : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
    have hindex' : ((j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hindex
    exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right hindex' hh.le) 1).trans
      (one_sub_mul_le_pow_one_sub hh1 _),
      pow_le_one₀ (sub_nonneg.mpr hh1) (sub_le_self 1 hh.le)⟩
  let p := eulerMomentDeficit degree coeff level
  have hnonneg (j : Fin (m + 1)) : 0 ≤ p (sample j) := by
    simpa only [p, eulerMomentDeficit_apply] using sub_nonneg.mpr (majorizes _ (capSupport (grid j)))
  obtain ⟨hcoeff, k, hk⟩ := unit_coeff_bounds hm coeff unit
  obtain ⟨j, hj⟩ := eulerMomentDeficit_geometric_sample degree positive bounded distinct coeff level
    hh hh1 hDh hnonneg k
  have hsample : ζ ≤ p (sample j) := by
    calc
      ζ = (h / 4) ^ m * (1 / (m : ℝ)) := by simp [ζ, div_eq_mul_inv]
      _ ≤ (h / 4) ^ m * |coeff k| := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ p (sample j) := hj
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hlen : 0 < len := div_pos hζ (by positivity)
  have hlenh : len ≤ h := by
    have hpow : (h / 4) ^ m ≤ h / 4 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ h / 4)
        (by linarith only [hh1] : h / 4 ≤ 1) (Nat.succ_le_of_lt hm)
    calc
      len ≤ ζ := div_le_self hζ.le (by linarith only [hL1])
      _ ≤ (h / 4) ^ m := div_le_self (by positivity) hm1
      _ ≤ h / 4 := hpow
      _ ≤ h := by linarith only [hh]
  let lower := min (sample j) (1 - len)
  let upper := lower + len
  have hlower : 1 - width ≤ lower :=
    le_min (grid j).1 (sub_le_sub_left (hlenh.trans hwidth_h) 1)
  have hupper : upper ≤ 1 := by
    have h := min_le_right (sample j) (1 - len)
    change lower ≤ 1 - len at h
    dsimp only [upper]
    linarith only [h]
  have hinterval : lower ≤ upper := le_add_of_nonneg_right hlen.le
  have curve_bound (x : ℝ) (hx : x ∈ Icc lower upper) : ζ / 2 ≤ p x := by
    have hleft : lower ≤ sample j := min_le_left _ _
    have hright : sample j ≤ upper := by
      change sample j ≤ lower + len
      exact (sub_le_iff_le_add).1
        (le_min (sub_le_self _ hlen.le) (sub_le_sub_right (grid j).2 _))
    have hdist : |sample j - x| ≤ len := by
      have hxu : x ≤ lower + len := hx.2
      change sample j ≤ lower + len at hright
      exact abs_le.mpr ⟨by linarith only [hleft, hxu], by linarith only [hright, hx.1]⟩
    have xsupport := capSupport ⟨hlower.trans hx.1, hx.2.trans hupper⟩
    have jsupport := capSupport (grid j)
    have hdiff := eulerMomentDeficit_lipschitz degree bounded coeff hcoeff level
      (show sample j ∈ Icc 0 1 from ⟨hb.trans jsupport.1, jsupport.2⟩)
      (show x ∈ Icc 0 1 from ⟨hb.trans xsupport.1, xsupport.2⟩)
    have hdrop : p (sample j) - p x ≤ L * len :=
      (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hdist hL.le))
    have hprod : L * len = ζ / 2 := by
      dsimp only [len]
      field_simp [hL.ne']
    linarith only [hsample, hdrop, hprod]
  have integral_bound : ζ / 2 * len ≤ ∫ x in lower..upper, p x := by
    have interval_length : upper - lower = len := by dsimp [upper]; ring
    simpa only [intervalIntegral.integral_const, interval_length, smul_eq_mul, mul_comm len] using
      intervalIntegral.integral_mono_on (μ := volume) hinterval
        (continuous_const.intervalIntegrable _ _) (p.continuous.intervalIntegrable _ _) curve_bound
  calc
    _ = (2 * γ)⁻¹ * (ζ / 2 * len) := by
      rw [Nat.mul_comm 2 m, pow_mul]
      dsimp only [len, ζ, L]
      field_simp [hγ.ne', hm'.ne', hD'.ne']
      ring
    _ ≤ (2 * γ)⁻¹ * (∫ x in lower..upper, p x) :=
      mul_le_mul_of_nonneg_left integral_bound (by positivity)
    _ ≤ _ := eulerPowerMoment_support_deficit_ge_interval hγ hb hΔ.le hc slack degree node weight
      support nonneg mass moments coeff level majorizes hwidth hlower hinterval hupper

/-- The two-node law at cutoff `1/3` certifies the deficit bound on the
cap of maximum allowed width `1/24` at the target cutoff `1/4`. -/
theorem two_node_moment_max_cap (coeff : Fin 2 → ℝ) (level : ℝ)
    (majorizes : ∀ x ∈ Icc (1 / 4 : ℝ) 1, coeff 0 * x + coeff 1 * x ^ 2 ≤ level) :
    (1 / 2) * (∫ x in (23 / 24 : ℝ)..1, level - (coeff 0 * x + coeff 1 * x ^ 2)) ≤
      level - (coeff 0 * (1 / 2) + coeff 1 * (1 / 3)) := by
  let degree : Fin 2 → ℕ := ![1, 2]
  let node : Fin 2 → ℝ := ![1 / 3, 1]
  let weight : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have support (j : Fin 2) : node j ∈ Icc (1 / 3 : ℝ) 1 := by
    fin_cases j <;> norm_num [node, mem_Icc]
  have nonneg (j : Fin 2) : 0 ≤ weight j := by
    fin_cases j <;> norm_num [weight]
  have mass : ∑ j, weight j = 1 := by norm_num [Fin.sum_univ_two, weight]
  have moments (i : Fin 2) : ∑ j, weight j * node j ^ degree i = eulerPowerMoment 1 (degree i) := by
    fin_cases i <;> norm_num [Fin.sum_univ_two, weight, node, degree, eulerPowerMoment]
  have bound := eulerPowerMoment_support_deficit_ge_cap (γ := 1) (b := 1 / 4) (c := 1 / 3)
    (Δ := 1 / 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    degree node weight support nonneg mass moments coeff level
    (by simpa [Fin.sum_univ_two, degree] using majorizes) (width := 1 / 24) (by norm_num)
    (by norm_num [min_def])
  norm_num [eulerMomentDeficit_apply, Fin.sum_univ_two, degree, eulerPowerMoment] at bound ⊢
  exact bound

/-- info: 'Max.LossRelative.eulerMomentDensity_integral_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerMomentDensity_integral_power

/-- info: 'Max.LossRelative.regeneratedEulerIntegral_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regeneratedEulerIntegral_power

/-- info: 'Max.LossRelative.regeneratedEulerIntegral_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regeneratedEulerIntegral_mass

/-- info: 'Max.LossRelative.eulerRegeneration_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerRegeneration_support

/-- info: 'Max.LossRelative.eulerMomentDensity_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerMomentDensity_floor

/-- info: 'Max.LossRelative.regeneratedEulerIntegral_ge_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regeneratedEulerIntegral_ge_interval

/-- info: 'Max.LossRelative.eulerPowerMoment_support_deficit_ge_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPowerMoment_support_deficit_ge_interval

/-- info: 'Max.LossRelative.eulerPowerMoment_support_deficit_ge_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPowerMoment_support_deficit_ge_cap

/-- info: 'Max.LossRelative.powerSum_coefficient_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powerSum_coefficient_bound

/-- info: 'Max.LossRelative.eulerMomentDeficit_geometric_sample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerMomentDeficit_geometric_sample

/-- info: 'Max.LossRelative.eulerPowerMoment_support_deficit_ge_E1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPowerMoment_support_deficit_ge_E1

/-- info: 'Max.LossRelative.two_node_moment_max_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_node_moment_max_cap

end

end Max.LossRelative
