import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-! # The algebraic core of the certificate for (GK) on one-sided configurations

Theorem A of `reports/Support.txt` (the master inequality for one source, `source_certificate`),
the polynomial identity behind it (`core_identity`, `master_identity`, `master`), Löwner's
positivity for the four kernels `(tᵏ⁺¹ - sᵏ⁺¹)/(t⁵ - s⁵)` from Mathlib's integral representation
of `x ^ p` (`gram_mul_sub`, `gram_self`, `gram_psd`, `loewnerPSD`), the pairing of `A¹`, `A²` with
a nonnegative graph form (`A1_pairing`, `A2_pairing`, section 3.4 of the report) and (GK) in
abstract form for finitely many sources (`gk_abstract`, Theorem 2 for atoms on the wall, given the
derivative formulas of section 3.2, which are `Wall.lean`). Claims TheoremA-source-certificate,
core-identity, loewner-psd, pairing and gk-abstract of `reports/SupportCheck.txt`, all valid.
Axioms of every theorem: `propext`, `Classical.choice`, `Quot.sound`.

Written by the prover of the fifteenth session, round two (`lean/Full.lean` of `max.XqJaaw2x`,
namespace `GKCore`), recompiled by its verifier (`max.JT447p3q`). Moved here with a namespace and
narrower imports (the source imported all of Mathlib), without the closing `#print axioms` lines;
statements and proofs unchanged, long lines wrapped. The partial copies `Core.lean`,
`LoewnerPart.lean`, `DefectPart.lean`, `SourcePart.lean`, `PairingPart.lean`, `CapPart.lean` of
the source are sections of this file and were not kept.

Atoms `i` with nodes `t i > 0` (`t i = 1 / ρ i`, `ρ i = E²ᵢ / E¹ᵢ`) and real weights `c i`
(`c i = λᵢ y¹ᵢ`), a number `τ` (`τ² = l₂ / l₁`).  With
`𝒜 = ∑ c i c j h3(tᵢ,tⱼ)/S5(tᵢ,tⱼ)` and `𝒢 = ∑ c i c j tᵢ⁴ tⱼ⁴ / S5(tᵢ,tⱼ)` the defect of one
source is `Ψ = (5/4) l₁^(-5/2) τ^(-5) (τ⁵ 𝒜 - τ⁴ l₁² + 𝒢)`, and the bracket is a sum of four
quadratic forms with the kernels `(tᵏ⁺¹ - sᵏ⁺¹)/(t⁵ - s⁵)`, `k = 0, 1, 2, 3`, the divided
differences of `x ↦ x^((k+1)/5)` at `t⁵, s⁵`. -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Core

/-- `t³ + t²s + ts² + s³ = (t⁴ - s⁴)/(t - s)` -/
def h3 (t s : ℝ) : ℝ := t ^ 3 + t ^ 2 * s + t * s ^ 2 + s ^ 3
/-- `t² + ts + s² = (t³ - s³)/(t - s)` -/
def h2 (t s : ℝ) : ℝ := t ^ 2 + t * s + s ^ 2
/-- `t⁴ + t³s + t²s² + ts³ + s⁴ = (t⁵ - s⁵)/(t - s)` -/
def S5 (t s : ℝ) : ℝ := t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4
/-- the numerator of the kernel of the defect -/
def S33 (t s u : ℝ) : ℝ :=
  t ^ 3 * s ^ 3 + u * (t ^ 2 * s ^ 2 * (t + s)) + u ^ 2 * (t * s * h2 t s) + u ^ 3 * h3 t s

theorem S5_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < S5 t s := by
  unfold S5; positivity

theorem S5_mul_sub (t s : ℝ) : S5 t s * (t - s) = t ^ 5 - s ^ 5 := by unfold S5; ring
theorem h3_mul_sub (t s : ℝ) : h3 t s * (t - s) = t ^ 4 - s ^ 4 := by unfold h3; ring
theorem h2_mul_sub (t s : ℝ) : h2 t s * (t - s) = t ^ 3 - s ^ 3 := by unfold h2; ring

/-- The identity behind the certificate: no relation between `t`, `s`, `u` is used. -/
theorem core_identity (t s u : ℝ) :
    u ^ 5 * h3 t s - u ^ 4 * S5 t s + t ^ 4 * s ^ 4 = (t - u) * (s - u) * S33 t s u := by
  simp only [S33, h3, S5, h2]; ring

/-- The two kernels of the certificate, as functions of the ratios `x = ρᵢ`, `y = ρⱼ`. -/
noncomputable def A1 (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * (x + y) * (2 * x ^ 2 + x * y + 2 * y ^ 2) / (2 * S5 x y)
noncomputable def A2 (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * (x ^ 2 + 3 * x * y + y ^ 2) / (2 * S5 x y)

theorem A1_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ A1 x y := by
  have := S5_pos hx hy
  unfold A1; positivity

theorem A2_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ A2 x y := by
  have := S5_pos hx hy
  unfold A2; positivity

/-- `A¹(x,y) = 𝒜(x,x) + 𝒜(y,y) - 2𝒜(x,y)` with `𝒜(x,y) = (5/4) xy (x⁴-y⁴)/(x⁵-y⁵)`, `𝒜(x,x) = x`. -/
theorem A1_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A1 x y = x + y - 2 * ((5 / 4) * (x * y * h3 x y) / S5 x y) := by
  have h := (S5_pos hx hy).ne'
  unfold A1
  field_simp
  unfold S5 h3
  ring

/-- `A²(x,y) = 𝒢(x,x) + 𝒢(y,y) - 2𝒢(x,y)` with `𝒢(x,y) = (5/4) x²y² (x-y)/(x⁵-y⁵)`,
`𝒢(x,x) = 1/4`. -/
theorem A2_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A2 x y = 1 / 4 + 1 / 4 - 2 * ((5 / 4) * (x ^ 2 * y ^ 2) / S5 x y) := by
  have h := (S5_pos hx hy).ne'
  unfold A2
  field_simp
  unfold S5
  ring

/-- In the nodes `t = 1/x`, `s = 1/y`: `xy (x⁴-y⁴)/(x⁵-y⁵) = (t⁴-s⁴)/(t⁵-s⁵)`. -/
theorem kernelA_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y * h3 x y / S5 x y = h3 x⁻¹ y⁻¹ / S5 x⁻¹ y⁻¹ := by
  have h := (S5_pos hx hy).ne'
  have h' := (S5_pos (inv_pos.mpr hx) (inv_pos.mpr hy)).ne'
  rw [div_eq_div_iff h h']
  unfold S5 h3
  field_simp
  ring

/-- In the nodes `t = 1/x`, `s = 1/y`: `x²y² (x-y)/(x⁵-y⁵) = t²s² (t-s)/(t⁵-s⁵)`. -/
theorem kernelG_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 * y ^ 2 / S5 x y = x⁻¹ ^ 2 * y⁻¹ ^ 2 / S5 x⁻¹ y⁻¹ := by
  have h := (S5_pos hx hy).ne'
  have h' := (S5_pos (inv_pos.mpr hx) (inv_pos.mpr hy)).ne'
  rw [div_eq_div_iff h h']
  unfold S5
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- The defect of one source, as a quadratic form in the vector `c i (t i - τ)`. -/
theorem master_identity (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) :
    τ ^ 5 * (∑ i, ∑ j, c i * c j * (h3 (t i) (t j) / S5 (t i) (t j))) - τ ^ 4 * (∑ i, c i) ^ 2
      + ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / S5 (t i) (t j))
    = ∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ)) * (S33 (t i) (t j) τ / S5 (t i) (t j)) := by
  have e1 : τ ^ 5 * (∑ i, ∑ j, c i * c j * (h3 (t i) (t j) / S5 (t i) (t j)))
      = ∑ i, ∑ j, τ ^ 5 * (c i * c j * (h3 (t i) (t j) / S5 (t i) (t j))) := by
    simp only [Finset.mul_sum]
  have e2 : τ ^ 4 * (∑ i, c i) ^ 2 = ∑ i, ∑ j, τ ^ 4 * (c i * c j) := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  rw [e1, e2]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hS : S5 (t i) (t j) ≠ 0 := (S5_pos (ht i) (ht j)).ne'
  have key := core_identity (t i) (t j) τ
  have e3 : (c i * (t i - τ)) * (c j * (t j - τ)) * (S33 (t i) (t j) τ / S5 (t i) (t j))
      = c i * c j * (((t i - τ) * (t j - τ) * S33 (t i) (t j) τ) / S5 (t i) (t j)) := by ring
  rw [e3, ← key]
  field_simp

/-- The four kernels are positive semidefinite on the nodes: this is Löwner's theorem for
`x ↦ x^(1/5), x^(2/5), x^(3/5), x^(4/5)` at the points `tᵢ⁵`. -/
structure LoewnerPSD (t : ι → ℝ) : Prop where
  k0 : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (1 / S5 (t i) (t j))
  k1 : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * ((t i + t j) / S5 (t i) (t j))
  k2 : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (h2 (t i) (t j) / S5 (t i) (t j))
  k3 : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (h3 (t i) (t j) / S5 (t i) (t j))

/-- The master inequality: the defect of one source is nonnegative, for real weights of any sign. -/
theorem master_nonneg (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) (hτ : 0 ≤ τ) (hL : LoewnerPSD t) :
    0 ≤ τ ^ 5 * (∑ i, ∑ j, c i * c j * (h3 (t i) (t j) / S5 (t i) (t j))) - τ ^ 4 * (∑ i, c i) ^ 2
      + ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / S5 (t i) (t j)) := by
  rw [master_identity t c τ ht]
  have split : ∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ))
      * (S33 (t i) (t j) τ / S5 (t i) (t j))
      = (∑ i, ∑ j, (c i * (t i - τ) * t i ^ 3) * (c j * (t j - τ) * t j ^ 3) * (1 / S5 (t i) (t j)))
        + τ * (∑ i, ∑ j, (c i * (t i - τ) * t i ^ 2) * (c j * (t j - τ) * t j ^ 2)
            * ((t i + t j) / S5 (t i) (t j)))
        + τ ^ 2 * (∑ i, ∑ j, (c i * (t i - τ) * t i) * (c j * (t j - τ) * t j)
            * (h2 (t i) (t j) / S5 (t i) (t j)))
        + τ ^ 3 * (∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ))
            * (h3 (t i) (t j) / S5 (t i) (t j))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hS : S5 (t i) (t j) ≠ 0 := (S5_pos (ht i) (ht j)).ne'
    unfold S33
    field_simp
  rw [split]
  have a0 := hL.k0 fun i => c i * (t i - τ) * t i ^ 3
  have a1 := hL.k1 fun i => c i * (t i - τ) * t i ^ 2
  have a2 := hL.k2 fun i => c i * (t i - τ) * t i
  have a3 := hL.k3 fun i => c i * (t i - τ)
  have b1 := mul_nonneg hτ a1
  have b2 := mul_nonneg (pow_nonneg hτ 2) a2
  have b3 := mul_nonneg (pow_nonneg hτ 3) a3
  linarith

/-- A Laplacian form on three vertices that is nonnegative pairs nonnegatively with squared
distances: `A = |φᵢ - φⱼ|²` for points `φ` of the plane. -/
theorem pairing_nonneg (wab wac wbc : ℝ)
    (hQ : ∀ da db dc : ℝ, 0 ≤ wab * (da - db) ^ 2 + wac * (da - dc) ^ 2 + wbc * (db - dc) ^ 2)
    (pa pb pc qa qb qc : ℝ) :
    0 ≤ wab * ((pa - pb) ^ 2 + (qa - qb) ^ 2) + wac * ((pa - pc) ^ 2 + (qa - qc) ^ 2)
      + wbc * ((pb - pc) ^ 2 + (qb - qc) ^ 2) := by
  have h1 := hQ pa pb pc
  have h2 := hQ qa qb qc
  linarith


/-! ## The four kernels are positive semidefinite (Löwner), from Mathlib's integral for `x ^ p` -/

open MeasureTheory Set Real Filter Topology

/-- the integrand whose integral is the divided difference of `x ↦ x ^ p` -/
noncomputable def gramIntegrand (p x y t : ℝ) : ℝ := t ^ p * ((t + x)⁻¹ * (t + y)⁻¹)

/-- the constant of Mathlib's integral representation of `x ^ p` -/
noncomputable def cst (p : ℝ) : ℝ := ∫ t in Ioi 0, rpowIntegrand₀₁ p t 1

/-- the divided difference of `x ↦ x ^ p`, as a Gram kernel -/
noncomputable def gram (p x y : ℝ) : ℝ := (cst p)⁻¹ * ∫ t in Ioi 0, gramIntegrand p x y t

variable {p : ℝ}

theorem cst_pos (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < cst p := integral_rpowIntegrand₀₁_one_pos hp

theorem gramIntegrand_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    0 ≤ gramIntegrand p x y t := by
  unfold gramIntegrand
  have h0 := Real.rpow_nonneg ht.le p
  have h1 : 0 ≤ (t + x)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : 0 ≤ (t + y)⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_nonneg h0 (mul_nonneg h1 h2)

theorem rpowIntegrand_sub {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y = (x - y) * gramIntegrand p x y t := by
  have h1 : t + x ≠ 0 := (by linarith : (0 : ℝ) < t + x).ne'
  have h2 : t + y ≠ 0 := (by linarith : (0 : ℝ) < t + y).ne'
  have h3 : t ≠ 0 := ht.ne'
  unfold rpowIntegrand₀₁ gramIntegrand
  have e : t⁻¹ - (t + x)⁻¹ - (t⁻¹ - (t + y)⁻¹) = (x - y) * ((t + x)⁻¹ * (t + y)⁻¹) := by
    field_simp
    ring
  linear_combination t ^ p * e

theorem integrableOn_gramIntegrand (hp : p ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    IntegrableOn (gramIntegrand p x y) (Ioi 0) := by
  have hdom : IntegrableOn (fun t => y⁻¹ * rpowIntegrand₀₁ p t y) (Ioi 0) :=
    (integrableOn_rpowIntegrand₀₁_Ioi hp hy.le).const_mul y⁻¹
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    unfold gramIntegrand
    refine ContinuousOn.mul (Real.continuous_rpow_const hp.1.le).continuousOn ?_
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.inv₀ (by fun_prop)
        fun t ht => (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < t + x).ne'
    · exact ContinuousOn.inv₀ (by fun_prop)
        fun t ht => (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < t + y).ne'
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    rw [Real.norm_of_nonneg (gramIntegrand_nonneg hx hy.le ht')]
    have h2 : t + y ≠ 0 := (by linarith : (0 : ℝ) < t + y).ne'
    have h3 : t ≠ 0 := ht'.ne'
    have h4 : y ≠ 0 := hy.ne'
    have e0 : y⁻¹ * (t⁻¹ - (t + y)⁻¹) = t⁻¹ * (t + y)⁻¹ := by
      field_simp
      ring
    have e : y⁻¹ * rpowIntegrand₀₁ p t y = t ^ p * (t⁻¹ * (t + y)⁻¹) := by
      unfold rpowIntegrand₀₁
      linear_combination t ^ p * e0
    rw [e]
    unfold gramIntegrand
    have hpow := Real.rpow_nonneg ht'.le p
    have h5 : (t + x)⁻¹ ≤ t⁻¹ := inv_anti₀ ht' (by linarith)
    have h6 : 0 ≤ (t + y)⁻¹ := inv_nonneg.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h6) hpow

/-- off the diagonal the Gram kernel is the divided difference of `x ↦ x ^ p` -/
theorem gram_mul_sub (hp : p ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gram p x y * (x - y) = x ^ p - y ^ p := by
  have ix := integrableOn_rpowIntegrand₀₁_Ioi hp hx.le
  have iy := integrableOn_rpowIntegrand₀₁_Ioi hp hy.le
  have hsub : (∫ t in Ioi 0, rpowIntegrand₀₁ p t x) - ∫ t in Ioi 0, rpowIntegrand₀₁ p t y
      = (x - y) * ∫ t in Ioi 0, gramIntegrand p x y t := by
    calc (∫ t in Ioi 0, rpowIntegrand₀₁ p t x) - ∫ t in Ioi 0, rpowIntegrand₀₁ p t y
        = ∫ t in Ioi 0, (rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y) := (integral_sub ix iy).symm
      _ = ∫ t in Ioi 0, (x - y) * gramIntegrand p x y t :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht => rpowIntegrand_sub hx.le hy.le ht
      _ = (x - y) * ∫ t in Ioi 0, gramIntegrand p x y t := integral_const_mul _ _
  have ex := rpow_eq_const_mul_integral hp hx.le
  have ey := rpow_eq_const_mul_integral hp hy.le
  rw [ex, ey, ← mul_sub, hsub]
  unfold gram cst
  ring

/-- the Gram kernel is positive semidefinite on any finite family of positive nodes -/
theorem gram_psd (hp : p ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] (x v : ι → ℝ)
    (hx : ∀ i, 0 < x i) : 0 ≤ ∑ i, ∑ j, v i * v j * gram p (x i) (x j) := by
  have hc := (cst_pos hp).le
  have hint : ∀ i j,
      IntegrableOn (fun t => v i * v j * gramIntegrand p (x i) (x j) t) (Ioi 0) :=
    fun i j => (integrableOn_gramIntegrand hp (hx i).le (hx j)).const_mul _
  have e : ∑ i, ∑ j, v i * v j * gram p (x i) (x j)
      = (cst p)⁻¹ * ∫ t in Ioi 0, ∑ i, ∑ j, v i * v j * gramIntegrand p (x i) (x j) t := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    unfold gram
    ring
  rw [e]
  refine mul_nonneg (inv_nonneg.mpr hc) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht' : 0 < t := ht
  have sq' : ∑ i, ∑ j, v i * v j * gramIntegrand p (x i) (x j) t
      = t ^ p * (∑ i, v i * (t + x i)⁻¹) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gramIntegrand
    ring
  rw [sq']
  exact mul_nonneg (Real.rpow_nonneg ht'.le p) (sq_nonneg _)

/-- the Gram kernel decreases in each variable -/
theorem gram_le_gram (hp : p ∈ Ioo (0 : ℝ) 1) {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (h1 : x' ≤ x) (h2 : y' ≤ y) : gram p x y ≤ gram p x' y' := by
  unfold gram
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (cst_pos hp).le)
  refine setIntegral_mono_on (integrableOn_gramIntegrand hp hx.le hy)
    (integrableOn_gramIntegrand hp hx'.le hy') measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  unfold gramIntegrand
  have hpow := Real.rpow_nonneg ht'.le p
  have a1 : (t + x)⁻¹ ≤ (t + x')⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have a2 : (t + y)⁻¹ ≤ (t + y')⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have b1 : 0 ≤ (t + y)⁻¹ := inv_nonneg.mpr (by linarith)
  have b2 : 0 ≤ (t + x')⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 b1 b2) hpow

/-- on the diagonal the Gram kernel is the derivative of `x ↦ x ^ p` -/
theorem gram_self (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    gram p x x = p * x ^ (p - 1) := by
  have hd : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (neg_lt_zero.mpr hx)) fun h hh => ?_
    show gram p x x ≤ h⁻¹ • ((x + h) ^ p - x ^ p)
    have h1 : 0 < x + h := by linarith [hh.1]
    have h2 : h ≠ 0 := hh.2.ne
    have key := gram_mul_sub hp h1 hx
    have e : x + h - x = h := by ring
    rw [e] at key
    have hle : gram p x x ≤ gram p (x + h) x :=
      gram_le_gram hp hx hx h1 hx (by linarith [hh.2]) le_rfl
    rw [smul_eq_mul, ← key, mul_comm _ h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    exact hle
  · refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => ?_
    show h⁻¹ • ((x + h) ^ p - x ^ p) ≤ gram p x x
    have hpos : 0 < h := hh
    have h1 : 0 < x + h := by linarith
    have h2 : h ≠ 0 := hpos.ne'
    have key := gram_mul_sub hp hx h1
    have key' : gram p x (x + h) * h = (x + h) ^ p - x ^ p := by linear_combination -key
    have hle : gram p x (x + h) ≤ gram p x x :=
      gram_le_gram hp hx h1 hx hx le_rfl (by linarith)
    rw [smul_eq_mul, ← key', mul_comm _ h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    exact hle

theorem rpow_fifth {t : ℝ} (ht : 0 < t) (m : ℕ) : (t ^ 5) ^ ((m : ℝ) / 5) = t ^ m := by
  have e : ((5 : ℕ) : ℝ) * ((m : ℝ) / 5) = (m : ℝ) := by push_cast; ring
  rw [← Real.rpow_natCast t 5, ← Real.rpow_mul ht.le, e, Real.rpow_natCast]

theorem rpow_fifth_sub_one {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (t ^ 5) ^ ((m : ℝ) / 5 - 1) = t ^ m / t ^ 5 := by
  rw [Real.rpow_sub_one (by positivity), rpow_fifth ht]

/-- the Gram kernel at fifth powers is a ratio of polynomials -/
theorem gram_eq_div (hp : p ∈ Ioo (0 : ℝ) 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (N : ℝ)
    (hN : N * (t - s) = (t ^ 5) ^ p - (s ^ 5) ^ p)
    (hdiag : t = s → N = p * (t ^ 5) ^ (p - 1) * S5 t t) :
    gram p (t ^ 5) (s ^ 5) = N / S5 t s := by
  have hS := (S5_pos ht hs).ne'
  rw [eq_div_iff hS]
  by_cases hts : t = s
  · have hd := hdiag hts
    subst hts
    rw [gram_self hp (by positivity), hd]
  · have key := gram_mul_sub hp (x := t ^ 5) (y := s ^ 5) (by positivity) (by positivity)
    have h1 : t - s ≠ 0 := sub_ne_zero.mpr hts
    rw [← hN, ← S5_mul_sub, ← mul_assoc] at key
    exact mul_right_cancel₀ h1 key

/-- Löwner: the four kernels of the certificate are positive semidefinite on positive nodes. -/
theorem loewnerPSD {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i) : LoewnerPSD t where
  k0 := fun v => by
    have hp : ((1 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := gram_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, gram (((1 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5) = 1 / S5 (t i) (t j) :=
      fun i j => gram_eq_div hp (ht i) (ht j) 1
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [rpow_fifth_sub_one (ht i)]; unfold S5; push_cast; field_simp; ring)
    simpa only [e] using hpsd
  k1 := fun v => by
    have hp : ((2 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := gram_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, gram (((2 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5)
        = (t i + t j) / S5 (t i) (t j) :=
      fun i j => gram_eq_div hp (ht i) (ht j) (t i + t j)
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [← h, rpow_fifth_sub_one (ht i)]; unfold S5; push_cast; field_simp; ring)
    simpa only [e] using hpsd
  k2 := fun v => by
    have hp : ((3 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := gram_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, gram (((3 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5)
        = h2 (t i) (t j) / S5 (t i) (t j) :=
      fun i j => gram_eq_div hp (ht i) (ht j) (h2 (t i) (t j))
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; unfold h2; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [← h, rpow_fifth_sub_one (ht i)]; unfold S5 h2; push_cast; field_simp; ring)
    simpa only [e] using hpsd
  k3 := fun v => by
    have hp : ((4 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := gram_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, gram (((4 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5)
        = h3 (t i) (t j) / S5 (t i) (t j) :=
      fun i j => gram_eq_div hp (ht i) (ht j) (h3 (t i) (t j))
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; unfold h3; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [← h, rpow_fifth_sub_one (ht i)]; unfold S5 h3; push_cast; field_simp; ring)
    simpa only [e] using hpsd

/-- **The master inequality**, with no hypothesis left: for positive nodes `t i`, real weights
`c i` of any sign and `τ ≥ 0`. -/
theorem master {ι : Type*} [Fintype ι] (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) (hτ : 0 ≤ τ) :
    0 ≤ τ ^ 5 * (∑ i, ∑ j, c i * c j * (h3 (t i) (t j) / S5 (t i) (t j))) - τ ^ 4 * (∑ i, c i) ^ 2
      + ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / S5 (t i) (t j)) :=
  master_nonneg t c τ ht hτ (loewnerPSD t ht)


/-- **The defect of one source in the ratios `ρ`**, cleared of the positive factor `l₁^(5/2) τ⁵`:
with `l₁ = ∑ c i`, `l₂ = ∑ c i / ρ i ²  = τ² l₁`,
`l₁^(5/2) τ⁵ Ψ = τ⁵ (l₁ ∑ c ρ - ∑_{i<j} c c A¹) - τ⁴ l₁² - ∑_{i<j} c c ρ⁻² ρ⁻² A²`,
the sums over `i < j` written as half the sums over all pairs
(`A¹`, `A²` vanish on the diagonal). -/
theorem defect_nonneg {ι : Type*} [Fintype ι] (ρ c : ι → ℝ) (τ : ℝ) (hρ : ∀ i, 0 < ρ i)
    (hτ : 0 ≤ τ) (hτ2 : τ ^ 2 * ∑ i, c i = ∑ i, c i * (ρ i)⁻¹ ^ 2) :
    0 ≤ τ ^ 5 * ((∑ i, c i) * (∑ i, c i * ρ i)
          - (1 / 2) * ∑ i, ∑ j, c i * c j * A1 (ρ i) (ρ j))
      - τ ^ 4 * (∑ i, c i) ^ 2
      - (1 / 2) * ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * A2 (ρ i) (ρ j)) := by
  have ht : ∀ i, 0 < (ρ i)⁻¹ := fun i => inv_pos.mpr (hρ i)
  have m := master (fun i => (ρ i)⁻¹) c τ ht hτ
  beta_reduce at m
  have s1 : ∑ i, ∑ j, c i * c j * ρ j = (∑ i, c i) * (∑ i, c i * ρ i) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have s2 : ∑ i, ∑ j, c i * c j * ρ i = (∑ i, c i) * (∑ i, c i * ρ i) := by
    rw [mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e1 : ∑ i, ∑ j, c i * c j * A1 (ρ i) (ρ j)
      = ∑ i, ∑ j, c i * c j * ρ i + ∑ i, ∑ j, c i * c j * ρ j
        - (5 / 2) * ∑ i, ∑ j, c i * c j * (h3 (ρ i)⁻¹ (ρ j)⁻¹ / S5 (ρ i)⁻¹ (ρ j)⁻¹) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [A1_eq (hρ i) (hρ j), ← kernelA_inv (hρ i) (hρ j)]
    ring
  have e2 : ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * A2 (ρ i) (ρ j))
      = (1 / 2) * (∑ i, c i * (ρ i)⁻¹ ^ 2) ^ 2
        - (5 / 2) * ∑ i, ∑ j, c i * c j
            * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 / S5 (ρ i)⁻¹ (ρ j)⁻¹)) := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [A2_eq (hρ i) (hρ j), ← kernelG_inv (hρ i) (hρ j)]
    ring
  have e3 : ∑ i, ∑ j, c i * c j
        * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 / S5 (ρ i)⁻¹ (ρ j)⁻¹))
      = ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 4 * (ρ j)⁻¹ ^ 4 / S5 (ρ i)⁻¹ (ρ j)⁻¹) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, s1, s2, e2, e3, ← hτ2]
  linarith [m]


private theorem clear_powers (l1 M SA1 SA2 s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hl1 : l1 = s ^ 2)
    (d : 0 ≤ (r / s) ^ 5 * (l1 * M - (1 / 2) * SA1) - (r / s) ^ 4 * l1 ^ 2 - (1 / 2) * SA2) :
    (1 / 2) * SA1 / s ^ 5 + (1 / 2) * SA2 / r ^ 5 ≤ M / s ^ 3 - 1 / r := by
  subst hl1
  have hs' := hs.ne'
  have hr' := hr.ne'
  rw [← sub_nonneg]
  have key : M / s ^ 3 - 1 / r - ((1 / 2) * SA1 / s ^ 5 + (1 / 2) * SA2 / r ^ 5)
      = ((r / s) ^ 5 * (s ^ 2 * M - (1 / 2) * SA1) - (r / s) ^ 4 * (s ^ 2) ^ 2 - (1 / 2) * SA2)
          / r ^ 5 := by
    field_simp
    ring
  rw [key]
  exact div_nonneg d (pow_pos hr 5).le

/-- **Theorem A for one source, as in the report.**  Atoms `i` with ratios `ρ i > 0` and real
weights `c i` (`c i = λᵢ yᵢ(x₁)`), `l₁ = ∑ c i > 0`, `l₂ = ∑ c i / ρ i ² > 0`.  The defect of the
source, `l₁^(-3/2) ∑ c ρ - l₂^(-1/2)`, is at least the pairing of `A¹` with the weights
`l₁^(-5/2) cᵢ cⱼ` plus the pairing of `A²` with the weights `l₂^(-5/2) cᵢ cⱼ ρᵢ⁻² ρⱼ⁻²`
(sums over `i < j`, written as half the sums over all pairs). -/
theorem source_certificate {ι : Type*} [Fintype ι] (ρ c : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (h1 : 0 < ∑ i, c i) (h2 : 0 < ∑ i, c i * (ρ i)⁻¹ ^ 2) :
    (1 / 2) * (∑ i, ∑ j, c i * c j * A1 (ρ i) (ρ j)) / Real.sqrt (∑ i, c i) ^ 5
      + (1 / 2) * (∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * A2 (ρ i) (ρ j)))
          / Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) ^ 5
    ≤ (∑ i, c i * ρ i) / Real.sqrt (∑ i, c i) ^ 3
      - 1 / Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) := by
  have hs : 0 < Real.sqrt (∑ i, c i) := Real.sqrt_pos.mpr h1
  have hr : 0 < Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) := Real.sqrt_pos.mpr h2
  have hτ2 : (Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) / Real.sqrt (∑ i, c i)) ^ 2 * ∑ i, c i
      = ∑ i, c i * (ρ i)⁻¹ ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    exact div_mul_cancel₀ _ h1.ne'
  have d := defect_nonneg ρ c _ hρ (div_pos hr hs).le hτ2
  exact clear_powers _ _ _ _ _ _ hs hr (Real.sq_sqrt h1.le).symm d


/-! ## The kernels `A¹`, `A²` pair nonnegatively with every nonnegative graph form -/

/-- A Gram kernel with multipliers pairs nonnegatively with every nonnegative graph form:
`m_i² g_ii + m_j² g_jj - 2 m_i m_j g_ij` is the integral of a square of a difference. -/
theorem gram_pairing (hp : p ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] (x m : ι → ℝ)
    (hx : ∀ i, 0 < x i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, (W i j * m i ^ 2 * gram p (x i) (x i) + W i j * m j ^ 2 * gram p (x j) (x j)
        + -2 * W i j * m i * m j * gram p (x i) (x j)) := by
  have hc := (cst_pos hp).le
  have hI : ∀ i j, Integrable (gramIntegrand p (x i) (x j)) (volume.restrict (Ioi 0)) :=
    fun i j => integrableOn_gramIntegrand hp (hx i).le (hx j)
  have h1 : ∀ i j, Integrable (fun t => W i j * m i ^ 2 * gramIntegrand p (x i) (x i) t)
      (volume.restrict (Ioi 0)) := fun i j => (hI i i).const_mul _
  have h2 : ∀ i j, Integrable (fun t => W i j * m j ^ 2 * gramIntegrand p (x j) (x j) t)
      (volume.restrict (Ioi 0)) := fun i j => (hI j j).const_mul _
  have h3 : ∀ i j, Integrable (fun t => -2 * W i j * m i * m j * gramIntegrand p (x i) (x j) t)
      (volume.restrict (Ioi 0)) := fun i j => (hI i j).const_mul _
  have h12 : ∀ i j, Integrable (fun t => W i j * m i ^ 2 * gramIntegrand p (x i) (x i) t
      + W i j * m j ^ 2 * gramIntegrand p (x j) (x j) t) (volume.restrict (Ioi 0)) :=
    fun i j => (h1 i j).add (h2 i j)
  have h123 : ∀ i j, Integrable (fun t => W i j * m i ^ 2 * gramIntegrand p (x i) (x i) t
      + W i j * m j ^ 2 * gramIntegrand p (x j) (x j) t
      + -2 * W i j * m i * m j * gramIntegrand p (x i) (x j) t) (volume.restrict (Ioi 0)) :=
    fun i j => (h12 i j).add (h3 i j)
  have e : ∑ i, ∑ j, (W i j * m i ^ 2 * gram p (x i) (x i)
        + W i j * m j ^ 2 * gram p (x j) (x j) + -2 * W i j * m i * m j * gram p (x i) (x j))
      = (cst p)⁻¹ * ∫ t in Ioi 0, ∑ i, ∑ j, (W i j * m i ^ 2 * gramIntegrand p (x i) (x i) t
          + W i j * m j ^ 2 * gramIntegrand p (x j) (x j) t
          + -2 * W i j * m i * m j * gramIntegrand p (x i) (x j) t) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h123 i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h123 i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (h12 i j) (h3 i j), integral_add (h1 i j) (h2 i j),
      integral_const_mul, integral_const_mul, integral_const_mul]
    unfold gram
    ring
  rw [e]
  refine mul_nonneg (inv_nonneg.mpr hc) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht' : 0 < t := ht
  have sq' : ∑ i, ∑ j, (W i j * m i ^ 2 * gramIntegrand p (x i) (x i) t
        + W i j * m j ^ 2 * gramIntegrand p (x j) (x j) t
        + -2 * W i j * m i * m j * gramIntegrand p (x i) (x j) t)
      = t ^ p * ∑ i, ∑ j, W i j * (m i * (t + x i)⁻¹ - m j * (t + x j)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gramIntegrand
    ring
  rw [sq']
  exact mul_nonneg (Real.rpow_nonneg ht'.le p) (hQ fun i => m i * (t + x i)⁻¹)

theorem gram_k3 {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    gram (((4 : ℕ) : ℝ) / 5) (t ^ 5) (s ^ 5) = h3 t s / S5 t s :=
  gram_eq_div (by constructor <;> norm_num) ht hs (h3 t s)
    (by rw [rpow_fifth ht, rpow_fifth hs]; unfold h3; ring)
    (fun h => by
      have hi := ht.ne'
      rw [← h, rpow_fifth_sub_one ht]; unfold S5 h3; push_cast; field_simp; ring)

theorem gram_k0 {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    gram (((1 : ℕ) : ℝ) / 5) (t ^ 5) (s ^ 5) = 1 / S5 t s :=
  gram_eq_div (by constructor <;> norm_num) ht hs 1
    (by rw [rpow_fifth ht, rpow_fifth hs]; ring)
    (fun h => by
      have hi := ht.ne'
      rw [rpow_fifth_sub_one ht]; unfold S5; push_cast; field_simp; ring)

/-- `A¹` at the ratios pairs nonnegatively with every nonnegative graph form (so, on a triangle,
with `-Hess_u P / 3` where the Hessian is negative semidefinite). -/
theorem A1_pairing {ι : Type*} [Fintype ι] (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, W i j * A1 (ρ i) (ρ j) := by
  have hp : ((4 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have g := gram_pairing hp (fun i => (ρ i)⁻¹ ^ 5) (fun _ => 1)
    (fun i => pow_pos (inv_pos.mpr (hρ i)) 5) W hQ
  beta_reduce at g
  have e : ∑ i, ∑ j, W i j * A1 (ρ i) (ρ j)
      = (5 / 4) * ∑ i, ∑ j,
          (W i j * (1 : ℝ) ^ 2 * gram (((4 : ℕ) : ℝ) / 5) ((ρ i)⁻¹ ^ 5) ((ρ i)⁻¹ ^ 5)
          + W i j * (1 : ℝ) ^ 2 * gram (((4 : ℕ) : ℝ) / 5) ((ρ j)⁻¹ ^ 5) ((ρ j)⁻¹ ^ 5)
          + -2 * W i j * 1 * 1 * gram (((4 : ℕ) : ℝ) / 5) ((ρ i)⁻¹ ^ 5) ((ρ j)⁻¹ ^ 5)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := inv_pos.mpr (hρ i)
    have hj := inv_pos.mpr (hρ j)
    have ei : ρ i * (ρ i)⁻¹ = 1 := mul_inv_cancel₀ (hρ i).ne'
    have ej : ρ j * (ρ j)⁻¹ = 1 := mul_inv_cancel₀ (hρ j).ne'
    have di : h3 (ρ i)⁻¹ (ρ i)⁻¹ / S5 (ρ i)⁻¹ (ρ i)⁻¹ = 4 / 5 * ρ i := by
      rw [div_eq_iff (S5_pos hi hi).ne']
      unfold h3 S5
      linear_combination (-4 * (ρ i)⁻¹ ^ 3) * ei
    have dj : h3 (ρ j)⁻¹ (ρ j)⁻¹ / S5 (ρ j)⁻¹ (ρ j)⁻¹ = 4 / 5 * ρ j := by
      rw [div_eq_iff (S5_pos hj hj).ne']
      unfold h3 S5
      linear_combination (-4 * (ρ j)⁻¹ ^ 3) * ej
    rw [gram_k3 hi hi, gram_k3 hj hj, gram_k3 hi hj, ← kernelA_inv (hρ i) (hρ j),
      A1_eq (hρ i) (hρ j)]
    linear_combination (-(5 / 4) * W i j) * di + (-(5 / 4) * W i j) * dj
  rw [e]
  exact mul_nonneg (by norm_num) g

/-- `A²` at the ratios pairs nonnegatively with every nonnegative graph form. -/
theorem A2_pairing {ι : Type*} [Fintype ι] (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, W i j * A2 (ρ i) (ρ j) := by
  have hp : ((1 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have g := gram_pairing hp (fun i => ρ i ^ 5) (fun i => ρ i ^ 2)
    (fun i => pow_pos (hρ i) 5) W hQ
  beta_reduce at g
  have e : ∑ i, ∑ j, W i j * A2 (ρ i) (ρ j)
      = (5 / 4) * ∑ i, ∑ j,
          (W i j * (ρ i ^ 2) ^ 2 * gram (((1 : ℕ) : ℝ) / 5) (ρ i ^ 5) (ρ i ^ 5)
          + W i j * (ρ j ^ 2) ^ 2 * gram (((1 : ℕ) : ℝ) / 5) (ρ j ^ 5) (ρ j ^ 5)
          + -2 * W i j * ρ i ^ 2 * ρ j ^ 2 * gram (((1 : ℕ) : ℝ) / 5) (ρ i ^ 5) (ρ j ^ 5)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have di : (ρ i ^ 2) ^ 2 * (1 / S5 (ρ i) (ρ i)) = 1 / 5 := by
      rw [mul_one_div, div_eq_iff (S5_pos (hρ i) (hρ i)).ne']
      unfold S5
      ring
    have dj : (ρ j ^ 2) ^ 2 * (1 / S5 (ρ j) (ρ j)) = 1 / 5 := by
      rw [mul_one_div, div_eq_iff (S5_pos (hρ j) (hρ j)).ne']
      unfold S5
      ring
    rw [gram_k0 (hρ i) (hρ i), gram_k0 (hρ j) (hρ j), gram_k0 (hρ i) (hρ j),
      A2_eq (hρ i) (hρ j)]
    linear_combination (-(5 / 4) * W i j) * di + (-(5 / 4) * W i j) * dj
  rw [e]
  exact mul_nonneg (by norm_num) g


private theorem swap3 {ι κ : Type*} [Fintype ι] [Fintype κ] (q : κ → ℝ) (w : κ → ι → ι → ℝ)
    (A : ι → ι → ℝ) :
    ∑ k, q k * ((1 / 2) * ∑ i, ∑ j, w k i j * A i j)
      = (1 / 2) * ∑ i, ∑ j, (∑ k, q k * w k i j) * A i j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **(GK) in abstract form, for finitely many sources.**  Sources `k` with masses `q k ≥ 0`;
`c k i = λᵏᵢ yᵢ(x₁)` (any sign), `ρ i = Eᵢ(x₂)/Eᵢ(x₁)`; `l₁ᵏ = ∑ᵢ c k i > 0` and
`l₂ᵏ = ∑ᵢ c k i ρᵢ⁻² > 0` are the squared distances of the source to `x₁`, `x₂`.  The weights
`∑ₖ qₖ cᵏᵢ cᵏⱼ l₁ᵏ^(-5/2)` and `∑ₖ qₖ cᵏᵢ cᵏⱼ ρᵢ⁻² ρⱼ⁻² l₂ᵏ^(-5/2)` are the edge weights of
`-Hess_u P / 3` at `x₁` and at `x₂`.  If both forms are nonnegative, then
`D(x₁ → x₂) = ∑ₖ qₖ (l₁ᵏ^(-3/2) ∑ᵢ cᵏᵢ ρᵢ - l₂ᵏ^(-1/2)) ≥ 0`. -/
theorem gk_abstract {ι κ : Type*} [Fintype ι] [Fintype κ] (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k) (c : κ → ι → ℝ)
    (h1 : ∀ k, 0 < ∑ i, c k i) (h2 : ∀ k, 0 < ∑ i, c k i * (ρ i)⁻¹ ^ 2)
    (hQ1 : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j,
      (∑ k, q k * (c k i * c k j / Real.sqrt (∑ i, c k i) ^ 5)) * (d i - d j) ^ 2)
    (hQ2 : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j,
      (∑ k, q k * (c k i * c k j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2)
        / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2) ^ 5)) * (d i - d j) ^ 2) :
    0 ≤ ∑ k, q k * ((∑ i, c k i * ρ i) / Real.sqrt (∑ i, c k i) ^ 3
        - 1 / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2)) := by
  have p1 := A1_pairing ρ hρ _ hQ1
  have p2 := A2_pairing ρ hρ _ hQ2
  beta_reduce at p1 p2
  have src := fun k => source_certificate ρ (c k) hρ (h1 k) (h2 k)
  have t1 : ∀ k, (1 / 2) * (∑ i, ∑ j, c k i * c k j * A1 (ρ i) (ρ j))
        / Real.sqrt (∑ i, c k i) ^ 5
      = (1 / 2) * ∑ i, ∑ j, (c k i * c k j / Real.sqrt (∑ i, c k i) ^ 5) * A1 (ρ i) (ρ j) := by
    intro k
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have t2 : ∀ k, (1 / 2)
        * (∑ i, ∑ j, c k i * c k j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * A2 (ρ i) (ρ j)))
        / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2) ^ 5
      = (1 / 2) * ∑ i, ∑ j, (c k i * c k j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2)
          / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2) ^ 5) * A2 (ρ i) (ρ j) := by
    intro k
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have s1 := swap3 q (fun k i j => c k i * c k j / Real.sqrt (∑ i, c k i) ^ 5)
    (fun i j => A1 (ρ i) (ρ j))
  have s2 := swap3 q (fun k i j => c k i * c k j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2)
      / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2) ^ 5) (fun i j => A2 (ρ i) (ρ j))
  beta_reduce at s1 s2
  have step : ∑ k, q k * ((1 / 2) * ∑ i, ∑ j,
          (c k i * c k j / Real.sqrt (∑ i, c k i) ^ 5) * A1 (ρ i) (ρ j))
      + ∑ k, q k * ((1 / 2) * ∑ i, ∑ j, (c k i * c k j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2)
          / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2) ^ 5) * A2 (ρ i) (ρ j))
      ≤ ∑ k, q k * ((∑ i, c k i * ρ i) / Real.sqrt (∑ i, c k i) ^ 3
        - 1 / Real.sqrt (∑ i, c k i * (ρ i)⁻¹ ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_add, ← t1 k, ← t2 k]
    exact mul_le_mul_of_nonneg_left (src k) (hq k)
  rw [s1, s2] at step
  linarith [p1, p2]

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Core
