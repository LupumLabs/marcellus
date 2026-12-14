import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The two strict sign criteria for the real slow matrix, with eigenvalues taken over ℂ. -/

namespace Navier.Stokes3Analytic.LongWaveSign

/-- An eigenvalue of the complexification of the real two-dimensional matrix. -/
def IsEigenvalue (J : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : Prop :=
  z ∈ spectrum ℂ (J.map Complex.ofRealHom)

theorem isEigenvalue_iff_product {J : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ} :
    IsEigenvalue J z ↔ z * ((J.trace : ℂ) - z) = (J.det : ℂ) := by
  rw [IsEigenvalue, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two,
    Polynomial.IsRoot.def]
  have hdet : (J.map Complex.ofRealHom).det = (J.det : ℂ) :=
    (Complex.ofRealHom.map_det J).symm
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hdet,
    ← AddMonoidHom.map_trace Complex.ofRealHom J, Complex.ofRealHom_eq_coe]
  constructor <;> intro h <;> linear_combination -h

theorem exists_eigenvalue (J : Matrix (Fin 2) (Fin 2) ℝ) : ∃ z, IsEigenvalue J z := by
  have hdegree : (J.map Complex.ofRealHom).charpoly.degree ≠ 0 := by
    simp [Matrix.charpoly_degree_eq_dim]
  simpa only [IsEigenvalue, Matrix.mem_spectrum_iff_isRoot_charpoly] using
    IsAlgClosed.exists_root (J.map Complex.ofRealHom).charpoly hdegree

theorem isEigenvalue_trace_sub {J : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ}
    (hz : IsEigenvalue J z) : IsEigenvalue J ((J.trace : ℂ) - z) := by
  rw [isEigenvalue_iff_product] at hz ⊢
  linear_combination hz

private theorem eigenvalue_real_identity {J : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ}
    (hz : IsEigenvalue J z) : z.re * (J.trace - z.re) + z.im ^ 2 = J.det := by
  simpa [Complex.mul_re, Complex.sub_re, Complex.sub_im, pow_two] using
    congrArg Complex.re (isEigenvalue_iff_product.mp hz)

private theorem eigenvalue_imag_identity {J : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ}
    (hz : IsEigenvalue J z) : z.im * (J.trace - 2 * z.re) = 0 := by
  have h := congrArg Complex.im (isEigenvalue_iff_product.mp hz)
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    at h
  linear_combination h

theorem trace_pos_det_pos_iff (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 < J.trace ∧ 0 < J.det) ↔ ∀ z, IsEigenvalue J z → 0 < z.re := by
  constructor
  · rintro ⟨ht, hd⟩ z hz
    have hr := eigenvalue_real_identity hz
    by_cases him : z.im = 0
    · rw [him, zero_pow two_ne_zero, add_zero] at hr
      rcases mul_pos_iff.mp (hr ▸ hd : 0 < z.re * (J.trace - z.re)) with h | h
      · exact h.1
      · linarith [h.1, h.2]
    · have he := (mul_eq_zero.mp (eigenvalue_imag_identity hz)).resolve_left him
      linarith
  · intro h
    obtain ⟨z, hz⟩ := exists_eigenvalue J
    have hr := h z hz
    have hs : 0 < J.trace - z.re := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        h _ (isEigenvalue_trace_sub hz)
    have hp := mul_pos hr hs
    refine ⟨by linarith, ?_⟩
    linarith [eigenvalue_real_identity hz, sq_nonneg z.im]

theorem det_neg_iff_oppositeSigns (J : Matrix (Fin 2) (Fin 2) ℝ) :
    J.det < 0 ↔
      ∃ r s : ℝ, r < 0 ∧ 0 < s ∧ IsEigenvalue J (r : ℂ) ∧ IsEigenvalue J (s : ℂ) := by
  constructor
  · intro hd
    obtain ⟨z, hz⟩ := exists_eigenvalue J
    have hr := eigenvalue_real_identity hz
    have him : z.im = 0 := by
      by_contra hn
      have he := (mul_eq_zero.mp (eigenvalue_imag_identity hz)).resolve_left hn
      have ht : J.trace = 2 * z.re := by linarith
      rw [ht] at hr
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hre : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    have hz₁ : IsEigenvalue J (z.re : ℂ) := hre ▸ hz
    have hz₂ : IsEigenvalue J ((J.trace - z.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, hre]
      exact isEigenvalue_trace_sub hz
    rw [him, zero_pow two_ne_zero, add_zero] at hr
    rcases mul_neg_iff.mp (hr ▸ hd : z.re * (J.trace - z.re) < 0) with h | h
    · exact ⟨J.trace - z.re, z.re, h.2, h.1, hz₂, hz₁⟩
    · exact ⟨z.re, J.trace - z.re, h.1, h.2, hz₁, hz₂⟩
  · rintro ⟨r, s, hr, hs, h₁, h₂⟩
    have h₁' : r * (J.trace - r) = J.det := by
      simpa using eigenvalue_real_identity h₁
    have h₂' : s * (J.trace - s) = J.det := by
      simpa using eigenvalue_real_identity h₂
    have hprod : (r - s) * (J.trace - r - s) = 0 := by
      linear_combination h₁' - h₂'
    have ht := (mul_eq_zero.mp hprod).resolve_left (ne_of_lt (sub_neg.mpr (hr.trans hs)))
    have hd : J.det = r * s := by rw [← h₁', sub_eq_zero.mp ht]
    rw [hd]
    exact mul_neg_of_neg_of_pos hr hs

theorem isEigenvalue_add_scalar_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) (z : ℂ) :
    IsEigenvalue (J + k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (z + (k : ℂ)) ↔ IsEigenvalue J z := by
  have hmap : (J + k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom =
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (k : ℂ) + J.map Complex.ofRealHom := by
    ext i j
    by_cases hij : i = j <;>
      simp [Algebra.algebraMap_eq_smul_one, hij, add_comm]
  simp only [IsEigenvalue, hmap, spectrum.add_mem_add_iff]

theorem isEigenvalue_smul_iff (J : Matrix (Fin 2) (Fin 2) ℝ) {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    IsEigenvalue (k • J) ((k : ℂ) * z) ↔ IsEigenvalue J z := by
  let u := Units.mk0 (k : ℂ) (Complex.ofReal_ne_zero.mpr hk)
  unfold IsEigenvalue
  rw [Matrix.map_smul' _ _ _ (map_mul Complex.ofRealHom)]
  exact spectrum.smul_mem_smul_iff (r := u)
