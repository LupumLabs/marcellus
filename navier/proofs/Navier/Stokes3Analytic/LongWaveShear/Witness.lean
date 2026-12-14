import Navier.Stokes3Analytic.LongWaveShear.Trial
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.IntermediateValue

/-! A growing normal mode of the full Kolmogorov stream-function chain.

The scalar root proof uses the explicit shear and its weighted shifts, retaining
the mean of the periodic factor and all its nonzero harmonics. For the `2π` cube
repeated `M` times in the streamwise direction, the first streamwise wave number
is `a = 1/M`.
-/

namespace Navier.Stokes3Analytic.LongWaveShear

open scoped NNReal

noncomputable section

private def meanMap {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10) (lam : ℝ≥0) : ℝ :=
  meanFlux a (fastSolution ha₀ ha lam.property)

private theorem continuous_meanMap {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10) :
    Continuous (meanMap ha₀ ha) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * a ^ 2, by positivity⟩) ?_).continuous
  intro lam mu
  rw [Real.dist_eq]
  change |meanFlux a (fastSolution ha₀ ha lam.property) -
    meanFlux a (fastSolution ha₀ ha mu.property)| ≤
    2 * a ^ 2 * |(lam : ℝ) - (mu : ℝ)|
  exact (abs_meanFlux_sub_le ha₀ _ _).trans
    ((mul_le_mul_of_nonneg_left
      (fastSolution_parameter_le ha₀ ha lam.property mu.property) ha₀).trans_eq (by
        ring_nf
        rfl))

/-- The full fast solution and the scalar mean equation have a common root. -/
theorem exists_mean_root {a : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 10) :
    ∃ lam : ℝ≥0, meanFlux a (fastSolution ha₀.le ha lam.property) = lam ∧
      |(lam : ℝ) - (7 / 30) * a ^ 2| ≤ 4 * a ^ 4 ∧ (29 / 150) * a ^ 2 ≤ (lam : ℝ) := by
  let lo : ℝ≥0 := ⟨(3 / 20) * a ^ 2, by positivity⟩
  let hi : ℝ≥0 := ⟨(7 / 20) * a ^ 2, by positivity⟩
  have hlohi : lo ≤ hi := by
    change (3 / 20) * a ^ 2 ≤ (7 / 20) * a ^ 2
    nlinarith [sq_nonneg a]
  have hsq : a ^ 2 ≤ 1 / 100 := by nlinarith [pow_le_pow_left₀ ha₀.le ha 2]
  have hfour : 4 * a ^ 4 ≤ (1 / 25) * a ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]
  let f : ℝ≥0 → ℝ := fun lam => meanMap ha₀.le ha lam - (lam : ℝ)
  have hf : Continuous f := (continuous_meanMap ha₀.le ha).sub NNReal.continuous_coe
  have hlow : 0 ≤ f lo := by
    have he := (abs_le.mp (meanFlux_error ha₀.le ha lo.property
      (show (lo : ℝ) ≤ (7 / 20) * a ^ 2 from hlohi))).1
    change 0 ≤ meanFlux a (fastSolution ha₀.le ha lo.property) - (3 / 20) * a ^ 2
    nlinarith [sq_nonneg a]
  have hhigh : f hi ≤ 0 := by
    have he := (abs_le.mp (meanFlux_error ha₀.le ha hi.property
      (show (hi : ℝ) ≤ (7 / 20) * a ^ 2 from le_rfl))).2
    change meanFlux a (fastSolution ha₀.le ha hi.property) - (7 / 20) * a ^ 2 ≤ 0
    nlinarith [sq_nonneg a]
  obtain ⟨lam, hlam, hzero⟩ := intermediate_value_Icc' hlohi hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f hi) (f lo) from ⟨hhigh, hlow⟩)
  have hmean : meanFlux a (fastSolution ha₀.le ha lam.property) = lam :=
    sub_eq_zero.mp hzero
  have he := meanFlux_error ha₀.le ha lam.property
    (show (lam : ℝ) ≤ (7 / 20) * a ^ 2 from hlam.2)
  rw [hmean] at he
  exact ⟨lam, hmean, he, by linarith [(abs_le.mp he).1]⟩

private def streamFunction (a : ℝ) (w : Chain) (m : ℤ) : ℝ :=
  if m = 0 then 1 else w m / laplaceSymbol a m

private theorem abs_fastSolution_le_div {a lam : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 10)
    (hlam : 0 ≤ lam) {m : ℤ} (hm : m ≠ 0) :
    |fastSolution ha₀.le ha hlam m| ≤ a / laplaceSymbol a m := by
  let w := fastSolution ha₀.le ha hlam
  have hA := laplaceSymbol_pos ha₀ m
  have hnu : 0 < viscosity := by norm_num [viscosity]
  have hD : viscosity * laplaceSymbol a m ≤ harmonicDiagonal a lam m :=
    le_add_of_nonneg_left hlam
  have hw := norm_fastSolution_le ha₀.le ha hlam
  have hs : |harmonicSource a m| ≤ a / 2 := by
    have ha₂ : a ^ 2 ≤ 1 := by nlinarith [pow_le_pow_left₀ ha₀.le ha 2]
    refine (abs_harmonicSource_le a m).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ a * (1 - a ^ 2) / 2)]
    nlinarith [pow_nonneg ha₀.le 3]
  have hsum : harmonicDiagonal a lam m * w m =
      harmonicSource a m - a * harmonicShift a w m := by
    have h := fastSolution_residual_zero ha₀.le ha hlam hm
    change harmonicDiagonal a lam m * w m + a * harmonicShift a w m -
      harmonicSource a m = 0 at h
    linarith
  have hmul : harmonicDiagonal a lam m * |w m| ≤ viscosity * a := by
    rw [← abs_of_nonneg ((mul_pos hnu hA).le.trans hD), ← abs_mul, hsum]
    have hsub := abs_sub_le (harmonicSource a m) 0 (a * harmonicShift a w m)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg ha₀.le] at hsub
    have hk := (abs_harmonicShift_le_norm a w m).trans hw
    have hk' := mul_le_mul_of_nonneg_left hk ha₀.le
    norm_num [viscosity]
    nlinarith [mul_le_mul_of_nonneg_left ha ha₀.le]
  apply (le_div_iff₀ hA).2
  apply le_of_mul_le_mul_left ?_ hnu
  calc
    viscosity * (|w m| * laplaceSymbol a m) =
        (viscosity * laplaceSymbol a m) * |w m| := by ring
    _ ≤ harmonicDiagonal a lam m * |w m| := mul_le_mul_of_nonneg_right hD (abs_nonneg _)
    _ ≤ viscosity * a := hmul

private theorem streamFunction_domain {a lam : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 10)
    (hlam : 0 ≤ lam) :
    Summable (fun m : ℤ => laplaceSymbol a m ^ 3 *
      streamFunction a (fastSolution ha₀.le ha hlam) m ^ 2) := by
  have hs : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have h₀ : Summable fun m : ℤ => if m = 0 then a ^ 6 else 0 := by
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    simp at hm
    simp [hm]
  apply ((hs.mul_left (a ^ 2)).add h₀).of_nonneg_of_le
  · intro m
    have hA := laplaceSymbol_nonneg a m
    positivity
  intro m
  by_cases hm : m = 0
  · subst m
    simp [streamFunction, laplaceSymbol]
    ring_nf
    exact le_rfl
  simp only [streamFunction, if_neg hm, add_zero]
  have hA := laplaceSymbol_pos ha₀ m
  have hmw := abs_fastSolution_le_div ha₀ ha hlam hm
  have hpow : (fastSolution ha₀.le ha hlam m / laplaceSymbol a m) ^ 2 ≤
      (a / laplaceSymbol a m ^ 2) ^ 2 := by
    rw [← sq_abs]
    have hh : |fastSolution ha₀.le ha hlam m / laplaceSymbol a m| ≤
        a / laplaceSymbol a m ^ 2 := by
      rw [abs_div, abs_of_pos hA, pow_two, ← div_div]
      exact div_le_div_of_nonneg_right hmw hA.le
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  calc
    _ ≤ laplaceSymbol a m ^ 3 * (a / laplaceSymbol a m ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg hA.le _)
    _ = a ^ 2 * (1 / laplaceSymbol a m) := by field_simp [hA.ne']
    _ ≤ a ^ 2 * (1 / (m : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hmR)
        (le_add_of_nonneg_right (sq_nonneg _))

/-- The domain is the square-summable `H²` velocity domain. The velocity
coefficients in mode `m` are `(-i m φₘ, i a φₘ, 0)`, with square norm
`(m² + a²) φₘ²`. The condition `φ₀ = 1` fixes the transverse mean to `i a`. -/
structure StreamEigenmode (a lam : ℝ) (phi : ℤ → ℝ) : Prop where
  wave_ne_zero : a ≠ 0
  mean : phi 0 = 1
  velocityDomain : Summable fun m : ℤ => laplaceSymbol a m ^ 3 * phi m ^ 2
  equation : ∀ m : ℤ,
    harmonicDiagonal a lam m * (laplaceSymbol a m * phi m) +
      (a / 2) * ((laplaceSymbol a (m - 1) - 1) * phi (m - 1) -
        (laplaceSymbol a (m + 1) - 1) * phi (m + 1)) = 0

theorem zero_not_streamEigenmode (lam : ℝ) (phi : ℤ → ℝ) :
    ¬StreamEigenmode 0 lam phi := fun h => h.wave_ne_zero rfl

private theorem streamFunction_weighted {a : ℝ} (ha₀ : 0 < a) (w : Chain) (m : ℤ) :
    (laplaceSymbol a m - 1) * streamFunction a w m =
      harmonicWeight a m * w m + (a ^ 2 - 1) * (if m = 0 then 1 else 0) := by
  by_cases hm : m = 0
  · subst m
    simp [streamFunction, harmonicWeight, laplaceSymbol]
  · simp only [streamFunction, harmonicWeight, if_neg hm, mul_zero, add_zero]
    field_simp [(laplaceSymbol_pos ha₀ m).ne']

private theorem firstPair_shift (m : ℤ) :
    (if m - 1 = 0 then 1 else (0 : ℝ)) - (if m + 1 = 0 then 1 else 0) = firstPair m := by
  have h₁ : m - 1 = 0 ↔ m = 1 := by omega
  have h₂ : m + 1 = 0 ↔ m = -1 := by omega
  rw [if_congr h₁ rfl rfl, if_congr h₂ rfl rfl]
  by_cases hm₁ : m = 1
  · subst m
    norm_num [firstPair]
  · by_cases hm₂ : m = -1 <;> simp [firstPair, hm₁, hm₂]

private theorem harmonicWeight_first (a : ℝ) :
    harmonicWeight a 1 = a ^ 2 / (1 + a ^ 2) ∧
    harmonicWeight a (-1) = a ^ 2 / (1 + a ^ 2) := by
  have h : (1 + a ^ 2) ≠ 0 := by positivity
  constructor <;> norm_num [harmonicWeight, laplaceSymbol] <;> field_simp [h] <;> ring

private theorem streamFunction_equation {a lam : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 10)
    (hlam : 0 ≤ lam) (hmean : meanFlux a (fastSolution ha₀.le ha hlam) = lam) :
    StreamEigenmode a lam (streamFunction a (fastSolution ha₀.le ha hlam)) := by
  let w := fastSolution ha₀.le ha hlam
  refine ⟨ha₀.ne', by simp [streamFunction], streamFunction_domain ha₀ ha hlam, ?_⟩
  intro m
  change harmonicDiagonal a lam m * (laplaceSymbol a m * streamFunction a w m) +
      (a / 2) * ((laplaceSymbol a (m - 1) - 1) * streamFunction a w (m - 1) -
        (laplaceSymbol a (m + 1) - 1) * streamFunction a w (m + 1)) = 0
  rw [streamFunction_weighted ha₀, streamFunction_weighted ha₀]
  have hshift :
      (a / 2) * ((harmonicWeight a (m - 1) * w (m - 1) +
          (a ^ 2 - 1) * (if m - 1 = 0 then 1 else 0)) -
        (harmonicWeight a (m + 1) * w (m + 1) +
          (a ^ 2 - 1) * (if m + 1 = 0 then 1 else 0))) =
      a * harmonicShift a w m - harmonicSource a m := by
    unfold harmonicShift harmonicSource
    rw [← firstPair_shift m]
    ring
  rw [hshift]
  by_cases hm : m = 0
  · subst m
    change meanFlux a w = lam at hmean
    rw [← hmean]
    norm_num [streamFunction, harmonicDiagonal, laplaceSymbol, harmonicSource, firstPair,
      harmonicShift, (harmonicWeight_first a).1, (harmonicWeight_first a).2, meanFlux]
    have h : 0 < 1 + a ^ 2 := by positivity
    have h' : 0 < 2 * (1 + a ^ 2) := by positivity
    field_simp [h.ne', h'.ne']
    ring
  · simp only [streamFunction, if_neg hm,
      mul_div_cancel₀ _ (laplaceSymbol_pos ha₀ m).ne']
    have h := fastSolution_residual_zero ha₀.le ha hlam hm
    change harmonicDiagonal a lam m * w m + a * harmonicShift a w m -
      harmonicSource a m = 0 at h
    linarith

/-- The infinite chain itself has a growing eigenmode with an explicit error
from its leading diffusive coefficient. -/
theorem exists_growing_streamEigenmode {a : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 10) :
    ∃ (lam : ℝ) (phi : ℤ → ℝ), StreamEigenmode a lam phi ∧
      |lam - (7 / 30) * a ^ 2| ≤ 4 * a ^ 4 ∧ (29 / 150) * a ^ 2 ≤ lam ∧ 0 < lam := by
  obtain ⟨lam, hmean, he, hlow⟩ := exists_mean_root ha₀ ha
  exact ⟨lam, _, streamFunction_equation ha₀ ha lam.property hmean, he, hlow,
    (by positivity : 0 < (29 / 150) * a ^ 2).trans_le hlow⟩

theorem exists_growing_repetition (M : ℕ) (hM : 10 ≤ M) :
    ∃ (lam : ℝ) (phi : ℤ → ℝ), StreamEigenmode (1 / (M : ℝ)) lam phi ∧
      29 / (150 * (M : ℝ) ^ 2) ≤ lam ∧ 0 < lam := by
  have hM' : (10 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  obtain ⟨lam, phi, he, _, hl, hp⟩ :=
    exists_growing_streamEigenmode (one_div_pos.mpr hMp)
      (one_div_le_one_div_of_le (by norm_num) hM')
  refine ⟨lam, phi, he, le_trans (le_of_eq ?_) hl, hp⟩
  field_simp [hMp.ne']

theorem repetition_ten_enclosure :
    ∃ (lam : ℝ) (phi : ℤ → ℝ), StreamEigenmode (1 / 10) lam phi ∧
      29 / 15000 ≤ lam ∧ lam ≤ 41 / 15000 := by
  obtain ⟨lam, phi, he, hd, _, _⟩ :=
    exists_growing_streamEigenmode (a := 1 / 10) (by norm_num) le_rfl
  refine ⟨lam, phi, he, ?_, ?_⟩
  · linarith [(abs_le.mp hd).1]
  · linarith [(abs_le.mp hd).2]

end

end Navier.Stokes3Analytic.LongWaveShear
