import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Max.Remeshing.SimplexBernsteinDiamond

/-! # Fields of the diamond strip model

All parameters are doubled coordinates. `μ` is Lebesgue measure on `[-1, 1]`, the range of the
strip coordinate `w`, and `Model` is `L²(μ)⁴`, four copies of `L²(μ)` with the sum of the four
inner products.

**What is checked.** `massDensity w` is the stated closed form `m(w)` of `∫_0^1 Y Fᵀ F dY` for
`F = [(1, 0), (0, 1), (-Y, w Y)]`, and `readDensity w` the stated closed form of
`∫_0^1 Y Fᵀ (w Y, 0) dY`. For every real `r`, every entry of `moment r` and of `readMoment r`
(`Max.SimplexBernsteinDiamond`) is the `w` integral `∫_r^1` of the entry of these densities
(`moment_eq_integral`, `readMoment_eq_integral`); the Bernstein modules only stated those closed
forms. For every real `w`, the rational matrix `factor w = Λ(w)` satisfies
`(factor w)ᵀ * factor w = massDensity w` (`factor_transpose_mul`) and
`(factor w)ᵀ *ᵥ readProfile w = readDensity w` (`factor_transpose_readProfile`).
**What is not checked.** Lean does not check the `Y` integrals behind `massDensity` and
`readDensity`; `factor` represents the `Y` integration.

For every real `r` and `n : Fin 3 → ℝ`, `tail r n` is the class of `w ↦ 1_{w ≥ r} Λ(w) n`.
For `r, s ∈ [-1, 1]`, `⟪tail r n, tail s n'⟫_ℝ = n ⬝ᵥ (moment (max r s) *ᵥ n')` (`inner_tail`).
`read` is the class of `w ↦ readProfile w = (w/3, w/3, -w/6, 0)`; for `r ∈ [-1, 1]`,
`⟪read, tail r n⟫_ℝ = readMoment r ⬝ᵥ n` (`inner_read_tail`), and `‖read‖ ^ 2 = 1/6`
(`read_norm_sq`). `moment_bridge` is the matrix identity that turns four such inner products
into `(jump s)ᵀ (moment t - moment s momentInverse moment t) jump t`.

`activeNormSq a = (1 - a^2) (9 a^4 - 7 a^2 + 34) / (36 (a^6 + 4 a^4 + 3 a^2 + 8))` is at most
`17/144` for every real `a` (`activeNormSq_le`), equals `17/144` at `0` (`activeNormSq_zero`), and
`activeNormSq b < activeNormSq a` whenever `|a| < |b| ≤ 1` (`activeNormSq_lt`).
-/

namespace Max.DiamondStripModel

open MeasureTheory Set Matrix SimplexBernsteinDiamond
open scoped InnerProductSpace

set_option autoImplicit false

local notation "μ" => volume.restrict (Icc (-1 : ℝ) 1)

section Densities

/-- `∫ w in m..1, (α + β w + γ w^2)` in closed form, for all real `m`, `α`, `β`, `γ`. -/
theorem integral_quadratic (m α β γ : ℝ) :
    ∫ w in m..1, (α + β * w + γ * w ^ 2) =
      α * (1 - m) + β * (1 - m ^ 2) / 2 + γ * (1 - m ^ 3) / 3 := by
  have i1 : IntervalIntegrable (fun w : ℝ => α + β * w) volume m 1 :=
    (by fun_prop : Continuous fun w : ℝ => α + β * w).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun w : ℝ => γ * w ^ 2) volume m 1 :=
    (by fun_prop : Continuous fun w : ℝ => γ * w ^ 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun w : ℝ => β * w) volume m 1 :=
    (by fun_prop : Continuous fun w : ℝ => β * w).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_add intervalIntegrable_const i3,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul]
  ring

/-- `m(w) = !![1/2, 0, -1/3; 0, 1/2, w/3; -1/3, w/3, (1 + w^2)/4]`, the closed form of
`∫_0^1 Y Fᵀ F dY` with `F = [(1, 0), (0, 1), (-Y, w Y)]`, for every real `w`; Lean does not check
the `Y` integral. -/
noncomputable def massDensity (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, -1 / 3; 0, 1 / 2, w / 3; -1 / 3, w / 3, (1 + w ^ 2) / 4]

/-- `(w/3, 0, -w/4)`, the closed form of `∫_0^1 Y Fᵀ (w Y, 0) dY`, for every real `w`; Lean does
not check the `Y` integral. -/
noncomputable def readDensity (w : ℝ) : Fin 3 → ℝ := ![w / 3, 0, -w / 4]

/-- The rational matrix `Λ(w)` with rows `(1/2, 1/2, (w - 1)/3)`, `(1/2, -1/2, -(1 + w)/3)`,
`(0, 0, 1/6)` and `(0, 0, w/6)`, for every real `w`. -/
noncomputable def factor (w : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, (w - 1) / 3; 1 / 2, -1 / 2, -(1 + w) / 3; 0, 0, 1 / 6; 0, 0, w / 6]

/-- `(w/3, w/3, -w/6, 0)`, for every real `w`. -/
noncomputable def readProfile (w : ℝ) : Fin 4 → ℝ := ![w / 3, w / 3, -w / 6, 0]

/-- `Λ(w)ᵀ Λ(w) = m(w)` for every real `w`. -/
theorem factor_transpose_mul (w : ℝ) : (factor w)ᵀ * factor w = massDensity w := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [factor, massDensity, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `Λ(w)ᵀ (w/3, w/3, -w/6, 0) = (w/3, 0, -w/4)` for every real `w`. -/
theorem factor_transpose_readProfile (w : ℝ) :
    (factor w)ᵀ *ᵥ readProfile w = readDensity w := by
  funext k
  fin_cases k <;>
    simp [factor, readProfile, readDensity, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- The constant term of `massDensity`. -/
private noncomputable def massConst : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, -1 / 3; 0, 1 / 2, 0; -1 / 3, 0, 1 / 4]

/-- The coefficient of `w` in `massDensity`. -/
private noncomputable def massLinear : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 1 / 3; 0, 1 / 3, 0]

/-- The coefficient of `w^2` in `massDensity`. -/
private noncomputable def massQuad : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; 0, 0, 1 / 4]

private theorem massDensity_apply (w : ℝ) (k l : Fin 3) :
    massDensity w k l = massConst k l + massLinear k l * w + massQuad k l * w ^ 2 := by
  fin_cases k <;> fin_cases l <;> simp [massDensity, massConst, massLinear, massQuad] <;> ring

private theorem moment_apply (r : ℝ) (k l : Fin 3) :
    moment r k l = massConst k l * (1 - r) + massLinear k l * (1 - r ^ 2) / 2 +
      massQuad k l * (1 - r ^ 3) / 3 := by
  fin_cases k <;> fin_cases l <;> simp [moment, massConst, massLinear, massQuad] <;> ring

/-- Every entry of `moment r` is the integral `∫_r^1` of the entry of `massDensity`, for every
real `r`. -/
theorem moment_eq_integral (r : ℝ) (k l : Fin 3) :
    moment r k l = ∫ w in r..1, massDensity w k l := by
  simp only [massDensity_apply]
  rw [integral_quadratic, moment_apply]

/-- Every entry of `readMoment r` is the integral `∫_r^1` of the entry of `readDensity`, for every
real `r`. -/
theorem readMoment_eq_integral (r : ℝ) (k : Fin 3) :
    readMoment r k = ∫ w in r..1, readDensity w k := by
  have e : ∀ w : ℝ, readDensity w k =
      0 + (![1 / 3, 0, -1 / 4] : Fin 3 → ℝ) k * w + 0 * w ^ 2 := by
    intro w
    fin_cases k <;> simp [readDensity] <;> ring
  simp only [e]
  rw [integral_quadratic]
  fin_cases k <;> simp [readMoment] <;> ring

end Densities

section Tails

/-- `c * c' * (1 - m) + (c * d' + d * c') * (1 - m^2) / 2 + d * d' * (1 - m^3) / 3`, the integral
`∫_m^1 (c + d w) (c' + d' w) dw`, for all real arguments. -/
noncomputable def pairing (m c d c' d' : ℝ) : ℝ :=
  c * c' * (1 - m) + (c * d' + d * c') * (1 - m ^ 2) / 2 + d * d' * (1 - m ^ 3) / 3

/-- For every real `r` and every continuous `p`, `w ↦ 1_{w ≥ r} p w` is in `L²(μ)`. -/
theorem memLp_tail (r : ℝ) {p : ℝ → ℝ} (hp : Continuous p) : MemLp ((Ici r).indicator p) 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine MemLp.of_bound (hp.aestronglyMeasurable.indicator measurableSet_Ici) C ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun w hw => ?_
  by_cases h : w ∈ Ici r
  · simpa [h] using hC w hw
  · simpa [h] using (norm_nonneg _).trans (hC w hw)

private theorem continuous_affine (c d : ℝ) : Continuous fun w : ℝ => c + d * w := by fun_prop

/-- The class in `L²(μ)` of `w ↦ 1_{w ≥ r} (c + d w)` on `[-1, 1]`, for all real `r`, `c`, `d`; for
`r ≤ -1` the indicator is `1` on `[-1, 1]`, and for `r > 1` it is `0` there. -/
noncomputable def scalarTail (r c d : ℝ) : Lp ℝ 2 μ :=
  (memLp_tail r (continuous_affine c d)).toLp _

private theorem inner_indicator {r s : ℝ} {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : -1 ≤ r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) :
    ⟪(memLp_tail r hp).toLp _, (memLp_tail s hq).toLp _⟫_ℝ =
      ∫ w in (max r s)..1, p w * q w := by
  have key : (fun w => ⟪((memLp_tail r hp).toLp _ : ℝ → ℝ) w,
      ((memLp_tail s hq).toLp _ : ℝ → ℝ) w⟫_ℝ) =ᵐ[μ]
      (Ici (max r s)).indicator (fun w => p w * q w) := by
    filter_upwards [(memLp_tail r hp).coeFn_toLp, (memLp_tail s hq).coeFn_toLp] with w e1 e2
    rw [e1, e2, Real.inner_apply, ← inter_indicator_mul,
      show Ici r ∩ Ici s = Ici (max r s) by ext x; simp]
  rw [MeasureTheory.L2.inner_def, integral_congr_ae key, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, intervalIntegral.integral_of_le (max_le hr1 hs1),
    ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Ici, mem_Icc]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, (hr.trans (le_max_left r s)).trans h1, h3⟩

/-- For `r, s ∈ [-1, 1]`,
`⟪scalarTail r c d, scalarTail s c' d'⟫_ℝ = pairing (max r s) c d c' d'`. -/
theorem inner_scalarTail {r s : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (c d c' d' : ℝ) : ⟪scalarTail r c d, scalarTail s c' d'⟫_ℝ = pairing (max r s) c d c' d' := by
  rw [scalarTail, scalarTail,
    inner_indicator (continuous_affine c d) (continuous_affine c' d') hr.1 hr.2 hs.2]
  have e : ∀ w : ℝ, (c + d * w) * (c' + d' * w) =
      c * c' + (c * d' + d * c') * w + d * d' * w ^ 2 := fun w => by ring
  simp only [e]
  rw [integral_quadratic, pairing]

/-- Four copies of `L²` of Lebesgue measure on `[-1, 1]`, with `⟪x, y⟫_ℝ = ∑ k, ⟪x k, y k⟫_ℝ`. -/
abbrev Model : Type := PiLp 2 fun _ : Fin 4 => Lp ℝ 2 μ

/-- The element with component `k` equal to `scalarTail r (c k) (d k)`, for all real `r` and all
`c d : Fin 4 → ℝ`. -/
noncomputable def field (r : ℝ) (c d : Fin 4 → ℝ) : Model :=
  WithLp.toLp 2 fun k => scalarTail r (c k) (d k)

/-- For `r, s ∈ [-1, 1]`, `⟪field r c d, field s c' d'⟫_ℝ` is the sum over `k` of
`pairing (max r s) (c k) (d k) (c' k) (d' k)`. -/
theorem inner_field {r s : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (c d c' d' : Fin 4 → ℝ) :
    ⟪field r c d, field s c' d'⟫_ℝ = ∑ k, pairing (max r s) (c k) (d k) (c' k) (d' k) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => inner_scalarTail hr hs _ _ _ _

/-- The constant part of `factor`: `factor w = factorConst + w • factorSlope`. -/
noncomputable def factorConst : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, -1 / 3; 1 / 2, -1 / 2, -1 / 3; 0, 0, 1 / 6; 0, 0, 0]

/-- The slope of `factor`: `factor w = factorConst + w • factorSlope`. -/
noncomputable def factorSlope : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0, 0, 1 / 3; 0, 0, -1 / 3; 0, 0, 0; 0, 0, 1 / 6]

/-- `factor w = factorConst + w • factorSlope` for every real `w`. -/
theorem factor_eq (w : ℝ) : factor w = factorConst + w • factorSlope := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [factor, factorConst, factorSlope] <;> ring

/-- The class of `w ↦ 1_{w ≥ r} Λ(w) n` on `[-1, 1]`: component `k` is
`scalarTail r (factorConst *ᵥ n) k (factorSlope *ᵥ n) k`, for every real `r` and every `n`. -/
noncomputable def tail (r : ℝ) (n : Fin 3 → ℝ) : Model :=
  field r (factorConst *ᵥ n) (factorSlope *ᵥ n)

/-- For `r, s ∈ [-1, 1]`, `⟪tail r n, tail s n'⟫_ℝ = n ⬝ᵥ (moment (max r s) *ᵥ n')`. -/
theorem inner_tail {r s : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (n n' : Fin 3 → ℝ) : ⟪tail r n, tail s n'⟫_ℝ = n ⬝ᵥ (moment (max r s) *ᵥ n') := by
  rw [tail, tail, inner_field hr hs]
  simp only [pairing, Fin.sum_univ_four, mulVec, dotProduct, Fin.sum_univ_three, factorConst,
    factorSlope, moment]
  simp
  ring

/-- `(1/3, 1/3, -1/6, 0)`: `readProfile w = w • readSlope`. -/
noncomputable def readSlope : Fin 4 → ℝ := ![1 / 3, 1 / 3, -1 / 6, 0]

/-- The class of `w ↦ readProfile w = (w/3, w/3, -w/6, 0)` on `[-1, 1]`. -/
noncomputable def read : Model := field (-1) 0 readSlope

/-- `-1 ∈ [-1, 1]`. -/
theorem neg_one_mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩

/-- For `r ∈ [-1, 1]`, `⟪read, tail r n⟫_ℝ = readMoment r ⬝ᵥ n`. -/
theorem inner_read_tail {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (n : Fin 3 → ℝ) :
    ⟪read, tail r n⟫_ℝ = readMoment r ⬝ᵥ n := by
  rw [read, tail, inner_field neg_one_mem hr, max_eq_right hr.1]
  simp only [pairing, Fin.sum_univ_four, mulVec, dotProduct, Fin.sum_univ_three, factorConst,
    factorSlope, readSlope, readMoment]
  simp
  ring

/-- `‖read‖ ^ 2 = 1/6`. -/
theorem read_norm_sq : ‖read‖ ^ 2 = 1 / 6 := by
  have e0 : readSlope 0 = 1 / 3 := rfl
  have e1 : readSlope 1 = 1 / 3 := rfl
  have e2 : readSlope 2 = -1 / 6 := rfl
  have e3 : readSlope 3 = 0 := rfl
  rw [← real_inner_self_eq_norm_sq, read, inner_field neg_one_mem neg_one_mem, max_self]
  simp only [pairing, Fin.sum_univ_four, e0, e1, e2, e3, Pi.zero_apply]
  norm_num

end Tails

section Algebra

/-- Column `j` of `jump a`, for every real `a`. -/
noncomputable def jumpColumn (a : ℝ) (j : Fin 2) : Fin 3 → ℝ := fun k => jump a k j

/-- `moment (-1) *ᵥ (momentInverse *ᵥ v) = v` for every `v`. -/
theorem moment_neg_one_inverse (v : Fin 3 → ℝ) :
    moment (-1) *ᵥ (momentInverse *ᵥ v) = v := by
  rw [mulVec_mulVec, moment_mul_momentInverse, one_mulVec]

/-- `((jump s)ᵀ * X * jump t) i j = jumpColumn s i ⬝ᵥ (X *ᵥ jumpColumn t j)` for all real `s`, `t`
and every `X`. -/
theorem jump_entry (s t : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 2) :
    ((jump s)ᵀ * X * jump t) i j = jumpColumn s i ⬝ᵥ (X *ᵥ jumpColumn t j) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, jumpColumn, Fin.sum_univ_three]
  ring

/-- The four `moment` terms of the inner product of two fields minus their common parts combine to
`u ⬝ᵥ ((moment t - moment s * momentInverse * moment t) *ᵥ v)`, for all real `s`, `t` and all
`u`, `v`. -/
theorem moment_bridge (s t : ℝ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (moment t *ᵥ v) - u ⬝ᵥ (moment s *ᵥ (momentInverse *ᵥ (moment t *ᵥ v))) -
        ((momentInverse *ᵥ (moment s *ᵥ u)) ⬝ᵥ (moment t *ᵥ v) -
          (momentInverse *ᵥ (moment s *ᵥ u)) ⬝ᵥ
            (moment (-1) *ᵥ (momentInverse *ᵥ (moment t *ᵥ v)))) =
      u ⬝ᵥ ((moment t - moment s * momentInverse * moment t) *ᵥ v) := by
  rw [moment_neg_one_inverse]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, moment, momentInverse, Matrix.sub_apply,
    Matrix.mul_apply]
  simp
  ring

end Algebra

section Constant

/-- `(1 - a^2) (9 a^4 - 7 a^2 + 34) / (36 (a^6 + 4 a^4 + 3 a^2 + 8))`, for every real `a`; the
denominator is positive. -/
noncomputable def activeNormSq (a : ℝ) : ℝ :=
  (1 - a ^ 2) * (9 * a ^ 4 - 7 * a ^ 2 + 34) / (36 * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8))

/-- `activeNormSq 0 = 17/144`. -/
theorem activeNormSq_zero : activeNormSq 0 = 17 / 144 := by
  norm_num [activeNormSq]

/-- `activeNormSq a ≤ 17/144` for every real `a`. -/
theorem activeNormSq_le (a : ℝ) : activeNormSq a ≤ 17 / 144 := by
  have dpos : 0 < a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8 := loadScale_pos a
  rw [activeNormSq, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg (a ^ 2), mul_nonneg (sq_nonneg a)
    (by positivity : (0 : ℝ) ≤ 53 * a ^ 4 + 4 * a ^ 2 + 215)]

private theorem ratio_lt {u v : ℝ} (u0 : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (1 - v) * (9 * v ^ 2 - 7 * v + 34) / (36 * (v ^ 3 + 4 * v ^ 2 + 3 * v + 8)) <
      (1 - u) * (9 * u ^ 2 - 7 * u + 34) / (36 * (u ^ 3 + 4 * u ^ 2 + 3 * u + 8)) := by
  have v0 : 0 ≤ v := u0.trans huv.le
  have du : 0 < u ^ 3 + 4 * u ^ 2 + 3 * u + 8 := by positivity
  have dv : 0 < v ^ 3 + 4 * v ^ 2 + 3 * v + 8 := by positivity
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have u1 : u ≤ 1 := by linarith
  have h1 : u * v ≤ 1 := by nlinarith
  have h2 : u ^ 2 * v ≤ 1 := by nlinarith
  have h3 : u * v ^ 2 ≤ 1 := by nlinarith
  have q : 0 < 26 * u ^ 2 * v ^ 2 - 7 * u ^ 2 * v + 53 * u ^ 2 - 7 * u * v ^ 2 - 53 * u * v +
      4 * u + 53 * v ^ 2 + 4 * v + 215 := by
    nlinarith [sq_nonneg (u - v), mul_nonneg u0 v0,
      mul_nonneg (mul_nonneg u0 u0) (mul_nonneg v0 v0)]
  have key : (1 - u) * (9 * u ^ 2 - 7 * u + 34) * (36 * (v ^ 3 + 4 * v ^ 2 + 3 * v + 8)) -
      (1 - v) * (9 * v ^ 2 - 7 * v + 34) * (36 * (u ^ 3 + 4 * u ^ 2 + 3 * u + 8)) =
      72 * (v - u) * (26 * u ^ 2 * v ^ 2 - 7 * u ^ 2 * v + 53 * u ^ 2 - 7 * u * v ^ 2 -
        53 * u * v + 4 * u + 53 * v ^ 2 + 4 * v + 215) := by ring
  nlinarith [mul_pos (sub_pos.mpr huv) q]

/-- `activeNormSq b < activeNormSq a` whenever `|a| < |b| ≤ 1`. -/
theorem activeNormSq_lt {a b : ℝ} (hab : |a| < |b|) (hb : |b| ≤ 1) :
    activeNormSq b < activeNormSq a := by
  have e : ∀ x : ℝ, activeNormSq x = (1 - x ^ 2) * (9 * (x ^ 2) ^ 2 - 7 * x ^ 2 + 34) /
      (36 * ((x ^ 2) ^ 3 + 4 * (x ^ 2) ^ 2 + 3 * x ^ 2 + 8)) := fun x => by
    rw [activeNormSq]
    ring
  rw [e a, e b]
  exact ratio_lt (sq_nonneg a) (sq_lt_sq.mpr hab) (by nlinarith [abs_nonneg b, sq_abs b])

end Constant

end Max.DiamondStripModel

/-- info: 'Max.DiamondStripModel.inner_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.inner_tail

/-- info: 'Max.DiamondStripModel.moment_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.moment_eq_integral

/-- info: 'Max.DiamondStripModel.readMoment_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.readMoment_eq_integral

/-- info: 'Max.DiamondStripModel.factor_transpose_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.factor_transpose_mul

/-- info: 'Max.DiamondStripModel.factor_transpose_readProfile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.factor_transpose_readProfile

/-- info: 'Max.DiamondStripModel.inner_read_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.inner_read_tail

/-- info: 'Max.DiamondStripModel.read_norm_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.read_norm_sq

/-- info: 'Max.DiamondStripModel.moment_bridge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.moment_bridge

/-- info: 'Max.DiamondStripModel.activeNormSq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.activeNormSq_le

/-- info: 'Max.DiamondStripModel.activeNormSq_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.activeNormSq_lt
