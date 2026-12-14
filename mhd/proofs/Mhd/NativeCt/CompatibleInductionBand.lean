import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-field Cartesian CT modal accuracy

The physical-location stencil symbols on a uniform orthogonal Cartesian grid give
a pressure-projected transverse Fourier block. The reduced damping divides squared
signed exchange by the magnetic stiffness of that block. `NativeCtModal` connects
these symbols to the native staggered stencil.
-/

namespace Mhd.CompatibleInductionBand

noncomputable section

/-- Squared exchange divided by magnetic stiffness, in either consistent physical
units or normalized units. -/
def reducedDamping (exchange stiffness : ℝ) : ℝ := exchange ^ 2 / stiffness

/-- Half-trace discriminant of the transverse two-by-two block. -/
def discriminant (halfDiffusionDifference exchange : ℝ) : ℝ :=
  halfDiffusionDifference ^ 2 - exchange ^ 2

theorem sign_preserved {g e eps : ℝ} (he : |e| ≤ eps) (margin : eps < |g|) :
    (0 < g + e ↔ 0 < g) ∧ (g + e < 0 ↔ g < 0) := by
  obtain ⟨heLower, heUpper⟩ := abs_le.mp he
  rcases le_total g 0 with hg | hg
  · rw [abs_of_nonpos hg] at margin
    have hg' : g < 0 := by linarith [abs_nonneg e]
    have hge : g + e < 0 := by linarith
    exact ⟨iff_of_false (not_lt.mpr hge.le) (not_lt.mpr hg'.le), iff_of_true hge hg'⟩
  · rw [abs_of_nonneg hg] at margin
    have hg' : 0 < g := by linarith [abs_nonneg e]
    have hge : 0 < g + e := by linarith
    exact ⟨iff_of_true hge hg', iff_of_false (not_lt.mpr hge.le) (not_lt.mpr hg'.le)⟩

private theorem abs_square_change {g e eps : ℝ} (he : |e| ≤ eps) :
    |(g + e) ^ 2 - g ^ 2| ≤ 2 * |g| * eps + eps ^ 2 := by
  calc
    |(g + e) ^ 2 - g ^ 2| = |2 * g * e + e ^ 2| := by congr 1; ring
    _ ≤ |2 * g * e| + |e ^ 2| := abs_add_le _ _
    _ = 2 * |g| * |e| + |e| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]; norm_num
    _ ≤ 2 * |g| * eps + eps ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (pow_le_pow_left₀ (abs_nonneg e) he 2)

theorem reduced_error {g e eps r r0 : ℝ} (he : |e| ≤ eps)
    (hr0 : 0 < r0) (hr : r0 ≤ r) (hrOne : r ≤ 1) :
    |reducedDamping (g + e) r - g ^ 2| ≤
      (2 * |g| * eps + eps ^ 2 + g ^ 2 * (1 - r0)) / r0 := by
  have hrPos : 0 < r := hr0.trans_le hr
  have hnum : 0 ≤ 2 * |g| * eps + eps ^ 2 + g ^ 2 * (1 - r0) := by
    have := (abs_nonneg e).trans he
    have := sub_nonneg.mpr (hr.trans hrOne)
    positivity
  unfold reducedDamping
  calc
    |(g + e) ^ 2 / r - g ^ 2| = |((g + e) ^ 2 - g ^ 2 + g ^ 2 * (1 - r)) / r| := by
      congr 1
      field_simp [hrPos.ne']
      ring
    _ = |(g + e) ^ 2 - g ^ 2 + g ^ 2 * (1 - r)| / r := by
      rw [abs_div, abs_of_pos hrPos]
    _ ≤ (2 * |g| * eps + eps ^ 2 + g ^ 2 * (1 - r0)) / r := by
      apply div_le_div_of_nonneg_right _ hrPos.le
      refine (abs_add_le _ _).trans (add_le_add (abs_square_change he) ?_)
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hrOne))]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hr 1) (sq_nonneg g)
    _ ≤ (2 * |g| * eps + eps ^ 2 + g ^ 2 * (1 - r0)) / r0 :=
      div_le_div_of_nonneg_left hnum hr0 hr

theorem null_leakage {e eps r r0 : ℝ} (he : |e| ≤ eps)
    (hr0 : 0 < r0) (hr : r0 ≤ r) :
    reducedDamping e r ≤ eps ^ 2 / r0 := by
  unfold reducedDamping
  have heSq := pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [sq_abs] at heSq
  exact (div_le_div_of_nonneg_right heSq (hr0.le.trans hr)).trans
    (div_le_div_of_nonneg_left (sq_nonneg eps) hr0 hr)

theorem discriminant_error {x w err delta r r0 : ℝ} (he : |err| ≤ delta)
    (hr0 : 0 ≤ r0) (hr : r0 ≤ r) (hrOne : r ≤ 1) :
    |discriminant (r * x) (w + err) - discriminant x w| ≤
      (1 - r0 ^ 2) * x ^ 2 + (2 * |w| * delta + delta ^ 2) := by
  have hrSqOne : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (hr0.trans hr) hrOne 2
  have hrSq : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr0 hr 2
  unfold discriminant
  calc
    |(r * x) ^ 2 - (w + err) ^ 2 - (x ^ 2 - w ^ 2)| =
        |(r ^ 2 - 1) * x ^ 2 - ((w + err) ^ 2 - w ^ 2)| := by congr 1; ring
    _ ≤ |(r ^ 2 - 1) * x ^ 2| + |(w + err) ^ 2 - w ^ 2| := abs_sub _ _
    _ ≤ (1 - r0 ^ 2) * x ^ 2 + (2 * |w| * delta + delta ^ 2) := by
      refine add_le_add ?_ (abs_square_change he)
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hrSqOne), abs_of_nonneg (sq_nonneg x)]
      rw [neg_sub]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hrSq 1) (sq_nonneg x)

theorem discriminant_sign {x w err delta r r0 : ℝ} (he : |err| ≤ delta)
    (hr0 : 0 ≤ r0) (hr : r0 ≤ r) (hrOne : r ≤ 1)
    (margin : (1 - r0 ^ 2) * x ^ 2 + (2 * |w| * delta + delta ^ 2) <
      |discriminant x w|) :
    (0 < discriminant (r * x) (w + err) ↔ 0 < discriminant x w) ∧
      (discriminant (r * x) (w + err) < 0 ↔ discriminant x w < 0) := by
  simpa using sign_preserved (discriminant_error he hr0 hr hrOne) margin

open scoped BigOperators Matrix

/-- Real coefficients on a matched pair of transverse Fourier frames. -/
def exchangeWork (ω : ℝ) (u b : ℂ) : ℝ :=
  (star u * (Complex.I * (ω : ℂ) * b)).re +
    (star b * (Complex.I * (ω : ℂ) * u)).re

theorem exchange_work_zero (ω : ℝ) (u b : ℂ) : exchangeWork ω u b = 0 := by
  simp [exchangeWork, Complex.mul_re, Complex.mul_im]
  ring

def dot (v w : Fin 3 → ℝ) : ℝ := ∑ i, v i * w i

/-- The phase of the Fourier coefficient is taken at its own native location. -/
def exchangeSymbol (k spacing : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.sin (k i * spacing i) / spacing i

def differenceSymbol (k spacing : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  2 * Real.sin (k i * spacing i / 2) / spacing i

/-- Effective coupling in the edge cross product. Averaging the Fourier velocity
perturbation to the edge contributes the cosine multiplying the guide coefficient. -/
def edgeCouplingSymbol (k spacing v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  v i * Real.cos (k i * spacing i / 2)

/-- The axial centered second-difference Fourier multiplier. -/
def centeredDifferenceSymbol (k spacing : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (2 * Real.cos (k i * spacing i) - 2) / (spacing i) ^ 2

theorem edge_exchange_symbol (k spacing v : Fin 3 → ℝ) :
    dot (differenceSymbol k spacing) (edgeCouplingSymbol k spacing v) =
      dot (exchangeSymbol k spacing) v := by
  apply Finset.sum_congr rfl
  intro i _
  unfold differenceSymbol edgeCouplingSymbol exchangeSymbol
  calc
    _ = (2 * Real.sin (k i * spacing i / 2) * Real.cos (k i * spacing i / 2)) /
        spacing i * v i := by ring
    _ = _ := by rw [← Real.sin_two_mul, show 2 * (k i * spacing i / 2) = k i * spacing i by ring]

theorem centered_difference_eq_neg_sq (k spacing : Fin 3 → ℝ) (i : Fin 3)
    (hi : spacing i ≠ 0) :
    centeredDifferenceSymbol k spacing i = -(differenceSymbol k spacing i) ^ 2 := by
  have hCos : Real.cos (k i * spacing i) = 1 - 2 * Real.sin (k i * spacing i / 2) ^ 2 := by
    calc
      Real.cos (k i * spacing i) = Real.cos (2 * (k i * spacing i / 2)) := by congr 1; ring
      _ = _ := by
        rw [Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq (k i * spacing i / 2)]
  rw [centeredDifferenceSymbol, differenceSymbol, hCos]
  field_simp [hi]
  ring

theorem centered_laplacian_symbol (k spacing : Fin 3 → ℝ) (hSpacing : ∀ i, spacing i ≠ 0) :
    (∑ i, centeredDifferenceSymbol k spacing i) =
      -dot (differenceSymbol k spacing) (differenceSymbol k spacing) := by
  rw [dot, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [pow_two] using centered_difference_eq_neg_sq k spacing i (hSpacing i)

/-- Project along `d` onto the kernel of its bilinear dot product.
The Fourier block uses a real normal embedded in the complex amplitudes. -/
def pressureProject {K : Type*} [Field K] (d : Fin 3 → K)
    (_nondegenerate : dotProduct d d ≠ 0) (y : Fin 3 → K) : Fin 3 → K :=
  y - (dotProduct d y / dotProduct d d) • d

theorem pressureProject_transverse {K : Type*} [Field K] (d y : Fin 3 → K)
    (hD : dotProduct d d ≠ 0) :
    dotProduct d (pressureProject d hD y) = 0 := by
  rw [pressureProject, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hD, sub_self]

private theorem pressureProject_smul {K : Type*} [Field K] (d y : Fin 3 → K)
    (hD : dotProduct d d ≠ 0) (a : K) :
    pressureProject d hD (a • y) = a • pressureProject d hD y := by
  ext i
  simp only [pressureProject, dotProduct_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mul_div_assoc, mul_sub, mul_assoc]

private theorem pressure_project_lorentz {K : Type*} [Field K] {d q b : Fin 3 → K}
    (hD : dotProduct d d ≠ 0) (hb : dotProduct d b = 0) :
    pressureProject d hD ((d ⨯₃ b) ⨯₃ q) = dotProduct d q • b := by
  rw [cross_cross_eq_smul_sub_smul, pressureProject, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hb, smul_zero, zero_sub, smul_eq_mul, ← neg_mul,
    mul_div_cancel_right₀ _ hD, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem complex_dot (v w : Fin 3 → ℝ) :
    dotProduct (fun i => (v i : ℂ)) (fun i => (w i : ℂ)) = (dot v w : ℂ) := by
  simp only [dotProduct, dot, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem complex_normal_nondegenerate (d : Fin 3 → ℝ) (hD : dot d d ≠ 0) :
    dotProduct (fun i => (d i : ℂ)) (fun i => (d i : ℂ)) ≠ 0 := by
  rw [complex_dot]
  exact fun h => hD (Complex.ofReal_eq_zero.mp h)

/-- The uniform Cartesian CT Fourier block in energy-normalized coordinates.
The Lorentz force is pressure-projected, and both exchanges have the same signed
imaginary coefficient. The two diffusions use the same squared discrete wavenumber. -/
theorem uniform_ct_projected_block (k spacing v : Fin 3 → ℝ) (ν η : ℝ)
    (u b : Fin 3 → ℂ) (hSpacing : ∀ i, spacing i ≠ 0)
    (hD : dot (differenceSymbol k spacing) (differenceSymbol k spacing) ≠ 0)
    (hu : dotProduct (fun i => (differenceSymbol k spacing i : ℂ)) u = 0)
    (hb : dotProduct (fun i => (differenceSymbol k spacing i : ℂ)) b = 0) :
    let d : Fin 3 → ℂ := fun i => differenceSymbol k spacing i
    let q : Fin 3 → ℂ := fun i => edgeCouplingSymbol k spacing v i
    let ω : ℂ := dot (exchangeSymbol k spacing) v
    let dSq : ℂ := dot (differenceSymbol k spacing) (differenceSymbol k spacing)
    let nondegenerate : dotProduct d d ≠ 0 :=
      complex_normal_nondegenerate (differenceSymbol k spacing) hD
    (((ν : ℂ) * (↑(∑ i, centeredDifferenceSymbol k spacing i) : ℂ)) • u +
        pressureProject d nondegenerate (Complex.I • ((d ⨯₃ b) ⨯₃ q)),
      Complex.I • (d ⨯₃ (u ⨯₃ q)) + (η : ℂ) • (d ⨯₃ (d ⨯₃ b))) =
      ((-(ν : ℂ) * dSq) • u + (Complex.I * ω) • b,
        (Complex.I * ω) • u + (-(η : ℂ) * dSq) • b) := by
  intro d q ω dSq nondegenerate
  have hdd : dotProduct d d = dSq := complex_dot _ _
  have hDq : dotProduct d q = ω := by
    change dotProduct d q = (dot (exchangeSymbol k spacing) v : ℂ)
    rw [complex_dot (differenceSymbol k spacing) (edgeCouplingSymbol k spacing v),
      edge_exchange_symbol]
  have hSource : d ⨯₃ (u ⨯₃ q) = ω • u := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm u d, hu, zero_smul, sub_zero, hDq]
  have hForce : pressureProject d nondegenerate ((d ⨯₃ b) ⨯₃ q) = ω • b := by
    rw [pressure_project_lorentz nondegenerate hb, hDq]
  have hResistive : d ⨯₃ (d ⨯₃ b) = -dSq • b := by
    rw [cross_cross_eq_smul_sub_smul', hb, zero_smul, zero_sub, hdd, neg_smul]
  simp only [centered_laplacian_symbol k spacing hSpacing, Complex.ofReal_neg,
    pressureProject_smul, hSource, hForce, hResistive, smul_smul, mul_neg, neg_mul, dSq]

/-- The two-amplitude generator given by the pressure-projected block
in each transverse polarization. -/
def transverseGenerator (ν η stiffness exchange : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(ν : ℂ) * stiffness, Complex.I * exchange;
     Complex.I * exchange, -(η : ℂ) * stiffness]

theorem transverseGenerator_mulVec (ν η stiffness exchange : ℝ) (u b : ℂ) :
    transverseGenerator ν η stiffness exchange *ᵥ ![u, b] =
      ![-(ν : ℂ) * stiffness * u + Complex.I * exchange * b,
        Complex.I * exchange * u + -(η : ℂ) * stiffness * b] := by
  ext i
  fin_cases i <;> simp [transverseGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- One quarter of the characteristic polynomial discriminant. -/
def matrixDiscriminant (generator : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (generator.trace / 2) ^ 2 - generator.det

theorem transverseGenerator_discriminant (ν η stiffness exchange : ℝ) :
    matrixDiscriminant (transverseGenerator ν η stiffness exchange) =
      (discriminant ((ν - η) * stiffness / 2) exchange : ℂ) := by
  rw [matrixDiscriminant, transverseGenerator, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  have hSq : (Complex.I * (exchange : ℂ)) * (Complex.I * (exchange : ℂ)) =
      -((exchange : ℂ) * (exchange : ℂ)) := by
    calc
      _ = (Complex.I * Complex.I) * ((exchange : ℂ) * (exchange : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
  rw [hSq]
  unfold discriminant
  push_cast
  ring

def obliqueWave : Fin 3 → ℝ := ![2 * Real.pi / 3, Real.pi / 3, 0]

theorem oblique_exchange_symbol : exchangeSymbol obliqueWave (fun _ => 1) =
    ![Real.sqrt 3 / 2, Real.sqrt 3 / 2, 0] := by
  have h : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  funext i
  fin_cases i <;> simp [exchangeSymbol, obliqueWave, h, Real.sin_pi_div_three]

theorem oblique_false_null :
    dot obliqueWave ![1, -1, 0] = Real.pi / 3 ∧
    dot (exchangeSymbol obliqueWave (fun _ => 1)) ![1, -1, 0] = 0 ∧
    ∀ u b : ℂ, exchangeWork (dot obliqueWave ![1, -1, 0]) u b =
      exchangeWork (dot (exchangeSymbol obliqueWave (fun _ => 1)) ![1, -1, 0]) u b := by
  refine ⟨?_, ?_, fun u b => by rw [exchange_work_zero, exchange_work_zero]⟩
  · simp [dot, Fin.sum_univ_three, obliqueWave]
    ring
  · rw [oblique_exchange_symbol]
    simp [dot, Fin.sum_univ_three]

theorem oblique_false_excitation :
    dot obliqueWave ![1, -2, 0] = 0 ∧
    dot (exchangeSymbol obliqueWave (fun _ => 1)) ![1, -2, 0] = -Real.sqrt 3 / 2 ∧
    ∀ u b : ℂ, exchangeWork (dot obliqueWave ![1, -2, 0]) u b =
      exchangeWork (dot (exchangeSymbol obliqueWave (fun _ => 1)) ![1, -2, 0]) u b := by
  refine ⟨?_, ?_, fun u b => by rw [exchange_work_zero, exchange_work_zero]⟩
  · simp [dot, Fin.sum_univ_three, obliqueWave]
    ring
  · rw [oblique_exchange_symbol]
    simp [dot, Fin.sum_univ_three]
    ring

private theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hDeriv (y : ℝ) :
      HasDerivAt (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6))
        (Real.cos y - (1 - y ^ 2 / 2)) y := by
    have h := (Real.hasDerivAt_sin y).sub
      ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6))
    apply h.congr_deriv
    simp only [id, Nat.reduceSub, Nat.cast_ofNat, mul_one]
    ring
  have hMono : Monotone (fun y : ℝ => Real.sin y - (y - y ^ 3 / 6)) :=
    monotone_of_hasDerivAt_nonneg hDeriv fun _ =>
      sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  have hy := hMono hx
  simp at hy
  linarith

theorem sinc_cubic_lower (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  have hNonnegative (y : ℝ) (hy : 0 ≤ y) :
      1 - y ^ 2 / 6 ≤ Real.sinc y := by
    rcases eq_or_lt_of_le hy with h | h
    · subst y
      simp
    · rw [Real.sinc_of_ne_zero h.ne', le_div_iff₀ h]
      linear_combination sin_cubic_lower hy
  by_cases hx : 0 ≤ x
  · exact hNonnegative x hx
  · simpa [Real.sinc_neg] using hNonnegative (-x) (by linarith)

theorem exchange_symbol_sinc (k spacing : Fin 3 → ℝ) (i : Fin 3)
    (hi : spacing i ≠ 0) :
    exchangeSymbol k spacing i = k i * Real.sinc (k i * spacing i) := by
  by_cases hk : k i = 0
  · simp [exchangeSymbol, hk]
  · rw [exchangeSymbol, Real.sinc_of_ne_zero (mul_ne_zero hk hi)]
    field_simp

theorem difference_symbol_sinc (k spacing : Fin 3 → ℝ) (i : Fin 3)
    (hi : spacing i ≠ 0) :
    differenceSymbol k spacing i = k i * Real.sinc (k i * spacing i / 2) := by
  by_cases hk : k i = 0
  · simp [differenceSymbol, hk]
  · rw [differenceSymbol, Real.sinc_of_ne_zero
      (div_ne_zero (mul_ne_zero hk hi) (by norm_num))]
    field_simp

/-- Rational upper bound for the signed exchange error on the scale
`‖k‖ ‖v_A‖` at the release angle `π/12`. -/
def releaseExchangeBound : ℝ := 1143 / 100000

/-- Lower bound for the stiffness ratio `|d|² / |k|²` at the release angle. -/
def releaseStiffnessLower : ℝ := 99428 / 100000

theorem exchange_sinc_band {θ : ℝ} (hθ : |θ| ≤ Real.pi / 12) :
    |Real.sinc θ - 1| ≤ releaseExchangeBound := by
  have hθ' : |θ| ≤ 3.1416 / 12 := hθ.trans (by linarith [Real.pi_lt_d4])
  have hSq := pow_le_pow_left₀ (abs_nonneg θ) hθ' 2
  rw [sq_abs] at hSq
  norm_num at hSq
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one θ))]
  unfold releaseExchangeBound
  linarith [sinc_cubic_lower θ]

theorem stiffness_sinc_band {θ : ℝ} (hθ : |θ| ≤ Real.pi / 12) :
    releaseStiffnessLower ≤ Real.sinc (θ / 2) ^ 2 ∧ Real.sinc (θ / 2) ^ 2 ≤ 1 := by
  have hθ' : |θ / 2| ≤ 3.1416 / 24 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [Real.pi_lt_d4]
  have hSq := pow_le_pow_left₀ (abs_nonneg (θ / 2)) hθ' 2
  rw [sq_abs] at hSq
  norm_num at hSq
  have hSinc := sinc_cubic_lower (θ / 2)
  have hSincLower : (99714 : ℝ) / 100000 ≤ Real.sinc (θ / 2) := by linarith
  have hSincPos : 0 ≤ Real.sinc (θ / 2) := by linarith
  constructor
  · have hSincSq := pow_le_pow_left₀ (by norm_num) hSincLower 2
    norm_num at hSincSq
    unfold releaseStiffnessLower
    linarith
  · simpa using pow_le_pow_left₀ hSincPos (Real.sinc_le_one (θ / 2)) 2

def waveNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (dot v v)

theorem symbol_exchange_error (k spacing v : Fin 3 → ℝ)
    (hSpacing : ∀ i, spacing i ≠ 0) (hBand : ∀ i, |k i * spacing i| ≤ Real.pi / 12) :
    |dot (exchangeSymbol k spacing) v - dot k v| ≤
      releaseExchangeBound * (waveNorm k * waveNorm v) := by
  have hCoord (i : Fin 3) :
      |(exchangeSymbol k spacing i - k i) * v i| ≤ releaseExchangeBound * (|k i| * |v i|) := by
    rw [exchange_symbol_sinc k spacing i (hSpacing i),
      show k i * Real.sinc (k i * spacing i) - k i =
        k i * (Real.sinc (k i * spacing i) - 1) by ring,
      abs_mul, abs_mul]
    calc
      |k i| * |Real.sinc (k i * spacing i) - 1| * |v i| ≤
          |k i| * releaseExchangeBound * |v i| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exchange_sinc_band (hBand i)) (abs_nonneg _))
          (abs_nonneg _)
      _ = releaseExchangeBound * (|k i| * |v i|) := by ring
  rw [dot, dot, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    |∑ i, (exchangeSymbol k spacing i - k i) * v i| ≤
        ∑ i, |(exchangeSymbol k spacing i - k i) * v i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, releaseExchangeBound * (|k i| * |v i|) :=
      Finset.sum_le_sum fun i _ => hCoord i
    _ ≤ releaseExchangeBound * (waveNorm k * waveNorm v) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num [releaseExchangeBound])
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |k i|) (fun i => |v i|)
      simp only [sq_abs] at h
      simpa only [waveNorm, dot, pow_two] using h

def stiffnessRatio (k spacing : Fin 3 → ℝ) : ℝ :=
  dot (differenceSymbol k spacing) (differenceSymbol k spacing) / dot k k

/-- Multiplying either continuum diffusion rate by this one ratio gives the
corresponding rate in the projected CT block. -/
theorem diffusion_rate_scaling (k spacing : Fin 3 → ℝ) (diffusivity : ℝ)
    (hK : dot k k ≠ 0) :
    diffusivity * dot (differenceSymbol k spacing) (differenceSymbol k spacing) =
      stiffnessRatio k spacing * (diffusivity * dot k k) := by
  unfold stiffnessRatio
  field_simp [hK]

theorem symbol_stiffness_bounds (k spacing : Fin 3 → ℝ)
    (hSpacing : ∀ i, spacing i ≠ 0) (hBand : ∀ i, |k i * spacing i| ≤ Real.pi / 12)
    (hK : 0 < dot k k) : releaseStiffnessLower ≤ stiffnessRatio k spacing ∧
      stiffnessRatio k spacing ≤ 1 := by
  unfold stiffnessRatio
  rw [le_div_iff₀ hK, div_le_iff₀ hK, one_mul]
  simp only [dot]
  rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (stiffness_sinc_band (hBand i)).1 (sq_nonneg (k i))
    rw [difference_symbol_sinc k spacing i (hSpacing i)]
    simpa only [pow_two, mul_mul_mul_comm, mul_comm releaseStiffnessLower] using h
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (stiffness_sinc_band (hBand i)).2 (sq_nonneg (k i))
    rw [difference_symbol_sinc k spacing i (hSpacing i)]
    simpa only [mul_one, pow_two, mul_mul_mul_comm] using h

/-- The trace-and-determinant discriminants of the continuum and CT
transverse generators satisfy the resolved-band perturbation bound. -/
theorem cartesian_discriminant_error (k spacing v : Fin 3 → ℝ) (ν η : ℝ)
    (hSpacing : ∀ i, spacing i ≠ 0) (hBand : ∀ i, |k i * spacing i| ≤ Real.pi / 12)
    (hK : 0 < dot k k) :
    let q := dot k k
    let qh := dot (differenceSymbol k spacing) (differenceSymbol k spacing)
    let w := dot k v
    let wh := dot (exchangeSymbol k spacing) v
    let x := (ν - η) * q / 2
    let δ := releaseExchangeBound * (waveNorm k * waveNorm v)
    |(matrixDiscriminant (transverseGenerator ν η qh wh)).re -
        (matrixDiscriminant (transverseGenerator ν η q w)).re| ≤
      (1 - releaseStiffnessLower ^ 2) * x ^ 2 + (2 * |w| * δ + δ ^ 2) := by
  dsimp only
  rw [transverseGenerator_discriminant, transverseGenerator_discriminant,
    Complex.ofReal_re, Complex.ofReal_re, diffusion_rate_scaling k spacing (ν - η) hK.ne']
  obtain ⟨lower, upper⟩ := symbol_stiffness_bounds k spacing hSpacing hBand hK
  have bound := discriminant_error
    (x := (ν - η) * dot k k / 2) (w := dot k v)
    (symbol_exchange_error k spacing v hSpacing hBand) (by norm_num [releaseStiffnessLower])
    lower upper
  rw [show dot k v + (dot (exchangeSymbol k spacing) v - dot k v) =
    dot (exchangeSymbol k spacing) v by ring] at bound
  simpa only [mul_div_assoc, mul_assoc] using bound

/-- Padded release thresholds for the normalized block at field-angle cosine
at least one half. All three inequalities are strict. -/
theorem release_certificate {g e r : ℝ} (he : |e| ≤ releaseExchangeBound)
    (hγ : 1 / 2 ≤ |g|) (hr : releaseStiffnessLower ≤ r) (hrOne : r ≤ 1) :
    ((0 < g + e ↔ 0 < g) ∧ (g + e < 0 ↔ g < 0)) ∧
      |e| / |g| < 23 / 1000 ∧ |r - 1| < 58 / 10000 ∧
      |reducedDamping (g + e) r / g ^ 2 - 1| < 53 / 1000 := by
  have hMargin : releaseExchangeBound < |g| := by
    exact (show releaseExchangeBound < 1 / 2 by norm_num [releaseExchangeBound]).trans_le hγ
  have hgPos : 0 < |g| := by linarith
  have hgNe : g ≠ 0 := abs_pos.mp hgPos
  have hr0Pos : 0 < releaseStiffnessLower := by norm_num [releaseStiffnessLower]
  have hrPos : 0 < r := hr0Pos.trans_le hr
  have hRel : |e| / |g| ≤ 2 * releaseExchangeBound := by
    apply (div_le_iff₀ hgPos).2
    have h := mul_le_mul_of_nonneg_left hγ (show 0 ≤ 2 * releaseExchangeBound by
      norm_num [releaseExchangeBound])
    linarith
  refine ⟨sign_preserved he hMargin, ?_, ?_, ?_⟩
  · exact hRel.trans_lt (by norm_num [releaseExchangeBound])
  · rw [abs_of_nonpos (sub_nonpos.mpr hrOne)]
    unfold releaseStiffnessLower at hr
    linarith
  · have hRel' : |e / g| ≤ 2 * releaseExchangeBound := by simpa [abs_div] using hRel
    have h := reduced_error (g := 1) hRel' hr0Pos hr hrOne
    have hEq : reducedDamping (g + e) r / g ^ 2 - 1 =
        reducedDamping (1 + e / g) r - 1 ^ 2 := by
      unfold reducedDamping
      field_simp [hgNe, hrPos.ne']
    rw [hEq]
    exact h.trans_lt (by norm_num [releaseExchangeBound, releaseStiffnessLower])


/-- Signed continuum exchange divided by the nonzero modal scale. -/
def normalizedExchange (k v : Fin 3 → ℝ) : ℝ := dot k v / (waveNorm k * waveNorm v)

/-- Signed spatial symbol error divided by the nonzero modal scale. -/
def normalizedExchangeError (k spacing v : Fin 3 → ℝ) : ℝ :=
  (dot (exchangeSymbol k spacing) v - dot k v) / (waveNorm k * waveNorm v)

/-- The release certificate instantiated with the Cartesian symbols.
The two positive squared norms exclude zero reference scales. -/
theorem cartesian_release_certificate (k spacing v : Fin 3 → ℝ)
    (hSpacing : ∀ i, spacing i ≠ 0) (hBand : ∀ i, |k i * spacing i| ≤ Real.pi / 12)
    (hK : 0 < dot k k) (hV : 0 < dot v v)
    (hγ : 1 / 2 ≤ |normalizedExchange k v|) :
    let g := normalizedExchange k v
    let e := normalizedExchangeError k spacing v
    let r := stiffnessRatio k spacing
    ((0 < g + e ↔ 0 < g) ∧ (g + e < 0 ↔ g < 0)) ∧
      |e| / |g| < 23 / 1000 ∧ |r - 1| < 58 / 10000 ∧
      |reducedDamping (g + e) r / g ^ 2 - 1| < 53 / 1000 := by
  have hW : 0 < waveNorm k * waveNorm v := by unfold waveNorm; positivity
  have he : |normalizedExchangeError k spacing v| ≤ releaseExchangeBound := by
    rw [normalizedExchangeError, abs_div, abs_of_pos hW, div_le_iff₀ hW]
    exact symbol_exchange_error k spacing v hSpacing hBand
  obtain ⟨hr, hrOne⟩ := symbol_stiffness_bounds k spacing hSpacing hBand hK
  exact release_certificate he hγ hr hrOne

def nearNullWave : Fin 3 → ℝ := ![2, 1, 0]

def nearNullField (t : ℝ) : Fin 3 → ℝ :=
  ![(1 + 2 * t) / Real.sqrt 5, (-2 + t) / Real.sqrt 5, 0]

def nearNullParameter (h : ℝ) : ℝ := 2 * (1 - Real.cos h) / (4 * Real.cos h + 1)

theorem near_null_physical (t : ℝ) : dot nearNullWave (nearNullField t) = 5 * t / Real.sqrt 5 := by
  simp [dot, Fin.sum_univ_three, nearNullWave, nearNullField]
  ring

theorem near_null_symbol {h t : ℝ} (hh : h ≠ 0) :
    dot (exchangeSymbol nearNullWave (fun _ => h)) (nearNullField t) =
      Real.sin h / (h * Real.sqrt 5) *
        (-(2 * (1 - Real.cos h)) + t * (4 * Real.cos h + 1)) := by
  simp [dot, Fin.sum_univ_three, exchangeSymbol, nearNullWave, nearNullField, Real.sin_two_mul]
  field_simp [hh, show Real.sqrt 5 ≠ 0 by positivity]
  ring

/-- Both null failures occur at arbitrarily small positive spacings in the release
band when the field angle is allowed to approach a physical null. -/
theorem in_band_null_failures {h : ℝ} (hPos : 0 < h) (hBand : h ≤ Real.pi / 24) :
    (∀ i, |nearNullWave i * h| ≤ Real.pi / 12) ∧
    0 < dot nearNullWave (nearNullField (nearNullParameter h)) ∧
    dot (exchangeSymbol nearNullWave (fun _ => h)) (nearNullField (nearNullParameter h)) = 0 ∧
    dot nearNullWave (nearNullField 0) = 0 ∧
    dot (exchangeSymbol nearNullWave (fun _ => h)) (nearNullField 0) < 0 := by
  have hCosPos : 0 < Real.cos h :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hCosLt : Real.cos h < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl
      (by linarith [Real.pi_pos]) hPos
  have hSinPos : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi hPos (by linarith [Real.pi_pos])
  have hDenPos : 0 < 4 * Real.cos h + 1 := by positivity
  have hNumPos : 0 < 2 * (1 - Real.cos h) := by linarith
  have hParamPos : 0 < nearNullParameter h := div_pos hNumPos hDenPos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [nearNullWave, abs_mul, abs_of_pos hPos] <;>
      linarith [Real.pi_pos]
  · rw [near_null_physical]
    positivity
  · rw [near_null_symbol hPos.ne', nearNullParameter, div_mul_cancel₀ _ hDenPos.ne',
      neg_add_cancel, mul_zero]
  · simp [near_null_physical]
  · rw [near_null_symbol hPos.ne', zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hNumPos)


/-- info: 'Mhd.CompatibleInductionBand.uniform_ct_projected_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_ct_projected_block

/-- info: 'Mhd.CompatibleInductionBand.diffusion_rate_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffusion_rate_scaling

/-- info: 'Mhd.CompatibleInductionBand.cartesian_release_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cartesian_release_certificate

/-- info: 'Mhd.CompatibleInductionBand.cartesian_discriminant_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cartesian_discriminant_error

end

end Mhd.CompatibleInductionBand
