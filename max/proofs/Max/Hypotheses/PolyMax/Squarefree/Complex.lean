import Max.Hypotheses.PolyMax.Squarefree.Real
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Complex.Basic

/-! # Complex squarefreeness by splitting the quotient into real and imaginary parts

If a real polynomial divides the square of `a + i b`, it divides both
`a² - b²` and `a b`, hence `a⁴`. For a squarefree divisor this suffices.
-/

namespace Max.Hypotheses.PolyMax.HarmonicForm

open MvPolynomial

set_option autoImplicit false
noncomputable section

variable {σ : Type*}

/-- Extension of the coefficient field from the reals to the complex numbers. -/
abbrev lift : MvPolynomial σ ℝ →+* MvPolynomial σ ℂ := MvPolynomial.map Complex.ofRealHom

private theorem parts (f : MvPolynomial σ ℂ) :
    ∃ a b : MvPolynomial σ ℝ, f = lift a + C Complex.I * lift b := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    refine ⟨C z.re, C z.im, ?_⟩
    rw [lift, map_C, map_C, ← map_mul, ← map_add, mul_comm Complex.I]
    exact congrArg C (Complex.re_add_im z).symm
  | add f g hf hg =>
    obtain ⟨a, b, rfl⟩ := hf
    obtain ⟨c, d, rfl⟩ := hg
    exact ⟨a + c, b + d, by rw [map_add, map_add, mul_add]; ring⟩
  | mul_X f i hf =>
    obtain ⟨a, b, rfl⟩ := hf
    exact ⟨a * X i, b * X i, by simp [lift, add_mul, mul_assoc]⟩

private theorem parts_unique {a b c d : MvPolynomial σ ℝ}
    (eq : lift a + C Complex.I * lift b = lift c + C Complex.I * lift d) :
    a = c ∧ b = d := by
  have h (m : σ →₀ ℕ) := congrArg (coeff m) eq
  simp only [coeff_add, coeff_C_mul, lift, coeff_map, Complex.ofRealHom_eq_coe] at h
  exact ⟨MvPolynomial.ext _ _ fun m => by simpa using congrArg Complex.re (h m),
    MvPolynomial.ext _ _ fun m => by simpa using congrArg Complex.im (h m)⟩

/-- A squarefree real polynomial stays squarefree over the complex numbers. -/
theorem squarefree_lift {h : MvPolynomial σ ℝ} (sq : Squarefree h) :
    Squarefree (lift h) := by
  have nz : lift h ≠ 0 := by
    rw [lift, Ne, map_eq_zero_iff _ (MvPolynomial.map_injective _ Complex.ofReal_injective)]
    exact sq.ne_zero
  apply (isRadical_iff_squarefree_of_ne_zero nz).mp
  apply (isRadical_iff_pow_one_lt 2 (by decide)).mpr
  rintro f ⟨g, eq⟩
  obtain ⟨a, b, rfl⟩ := parts f
  obtain ⟨c, d, rfl⟩ := parts g
  have hi : (C Complex.I : MvPolynomial σ ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have split : lift (a ^ 2 - b ^ 2) + C Complex.I * lift (2 * (a * b)) =
      lift (h * c) + C Complex.I * lift (h * d) := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    calc
      _ = (lift a + C Complex.I * lift b) ^ 2 := by
        rw [add_sq, mul_pow (C Complex.I), hi]
        ring
      _ = _ := by rw [eq]; ring
  obtain ⟨hre, him⟩ := parts_unique split
  have diff : h ∣ a ^ 2 - b ^ 2 := ⟨c, hre⟩
  have two : IsUnit (2 : MvPolynomial σ ℝ) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).map (C (σ := σ))
  have prod : h ∣ a * b := two.dvd_mul_left.mp ⟨d, him⟩
  have ha : h ∣ a := sq.isRadical 4 a (by
    rw [show a ^ 4 = (a ^ 2 - b ^ 2) * a ^ 2 + (a * b) ^ 2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left diff _) (dvd_pow prod (by decide)))
  have hb : h ∣ b := sq.isRadical 2 b (by
    simpa using dvd_sub (dvd_pow ha (by decide : 2 ≠ 0)) diff)
  exact dvd_add (map_dvd lift ha) (dvd_mul_of_dvd_right (map_dvd lift hb) _)

/-- The complexification of a nonzero real harmonic polynomial is squarefree. -/
theorem squarefree_complex [Fintype σ] {h : MvPolynomial σ ℝ} (nz : h ≠ 0)
    (harm : lap h = 0) : Squarefree (lift h) :=
  squarefree_lift (squarefree nz harm)

end
end Max.Hypotheses.PolyMax.HarmonicForm
