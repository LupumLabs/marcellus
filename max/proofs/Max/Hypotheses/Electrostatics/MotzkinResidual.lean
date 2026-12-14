import Max.Hypotheses.Electrostatics.MotzkinCapture
import Max.Hypotheses.Electrostatics.MotzkinGramPolynomial

/-! # A square-positive sphere table without a positive representing measure -/

namespace Max.Hypotheses.Electrostatics.Motzkin

open TwoShell MeasureTheory Aeneas Aeneas.Std Result MaxMotzkinSource.motzkin

set_option autoImplicit false

/-- in units of 1/1017. -/
def residual : MotzkinMoments := ⟨2#u32, 2#u32, 1#u32, 2#u32⟩

theorem residual_excluded : residual.test = ok .Excluded := by
  rw [exact_verdict, if_pos]
  decide

theorem motzkin_value :
    moment (4,2,0) + moment (2,4,0) + moment (0,0,6) - 3 * moment (2,2,2) = -1/1017 := by
  norm_num

/-- Even the four entries used by the extracted test are incompatible. -/
theorem no_measure (μ : Measure Point) :
    ¬ Represents μ (moment (4,2,0)) (moment (2,4,0)) (moment (0,0,6)) (moment (2,2,2)) := by
  have h := excludes residual residual_excluded (u := 1/1017) (by norm_num) μ
  norm_num [residual, show (2#u32).val = 2 from rfl, show (1#u32).val = 1 from rfl] at h ⊢
  exact h

theorem square_positive_without_measure :
    (∀ f : Poly, DegreeLE f 3 →
      0 ≤ ∑ e ∈ f.support, ∑ d ∈ f.support, f e * (moment (e + d) * f d)) ∧
    ¬ ∃ μ : Measure Point, ∀ e : Exponent, e.1 + e.2.1 + e.2.2 ≤ 6 →
      Integrable (fun p => monomial p e) μ ∧ (∫ p, monomial p e ∂μ) = moment e := by
  refine ⟨polynomial_square_nonneg, ?_⟩
  rintro ⟨μ, h⟩
  exact no_measure μ ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide)⟩

end Max.Hypotheses.Electrostatics.Motzkin
