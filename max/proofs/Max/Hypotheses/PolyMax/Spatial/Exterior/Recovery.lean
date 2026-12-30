import Max.Hypotheses.PolyMax.Spatial.Exterior.Mode
import Max.Hypotheses.PolyMax.Spatial.Exterior.Positivity

/-! # Recovering the latitude coefficients of one mode

A nonzero mode gives a negative quadratic form after multiplication
by its correction and by the total mass. Apply the real square test
to the real and imaginary coefficient rows separately.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ}
  {d b k : ℕ} {r : ℝ}

def series (c : Fin b → ℂ) (t : ℝ) : ℂ := ∑ i, c i * (t : ℂ) ^ i.val

private def row (c : Fin b → ℂ) (L : ℂ →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ i, C (L (c i)) * X ^ i.val

private theorem row_eval (c : Fin b → ℂ) (L : ℂ →ₗ[ℝ] ℝ) (t : ℝ) :
    (row c L).eval t = L (series c t) := by
  simp only [row, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, series, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (c i), ← Complex.ofReal_pow, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private theorem row_degree (c : Fin b → ℂ) (L : ℂ →ₗ[ℝ] ℝ) (hb : 0 < b) :
    (row c L).natDegree < b := by
  have h : (row c L).natDegree ≤ b-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  omega

private theorem row_zero (c : Fin b → ℂ) (L : ℂ →ₗ[ℝ] ℝ) (zero : row c L = 0)
    (i : Fin b) : L (c i) = 0 := by
  have h := congrArg (fun P : ℝ[X] => P.coeff i.val) zero
  simpa [row, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff] using h

def component (z : Space → ℂ) (c : Fin b → ℂ) (x : Space) : ℂ :=
  z x * series c (latitude x)

theorem component_mode {z : Space → ℂ} {m : ℝ} (hz : Mode k m z)
    (c : Fin b → ℂ) (hb : 0 < b) :
    Mode (k+(b-1)) m (component z c) := by
  have t : Mode (b-1) 0 (fun x => series c (latitude x)) :=
    Mode.sum fun i _ => (latitude_power i.val _).mono (by omega)
  simpa only [add_zero] using! hz.mul t

theorem component_negative (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (hr : 1 < r) (mass : ∑ i, w i ≠ 0) {z : Space → ℂ}
    (hz : ∀ x, ‖x‖ = 1 → z x * conj (z x) = (((1-latitude x^2)^k : ℝ) : ℂ))
    (c : Fin b → ℂ) (ne : c ≠ 0) (deg : k%2 + k*2 + 2*(b-1) < d) :
    (∑ i, w i) * (∑ i, w i * ((correction r k).eval (latitude (p i)) *
      Complex.normSq (component z c (p i)))) < 0 := by
  have hb : 0 < b := by
    by_contra x
    exact ne (funext fun i => False.elim (x (Nat.zero_lt_of_lt i.isLt)))
  let A (P : ℝ[X]) := (∑ i, w i) * (∑ i, w i * ((correction r k).eval (latitude (p i)) *
    (1-latitude (p i)^2)^k * (P.eval (latitude (p i)))^2))
  have negative (L : ℂ →ₗ[ℝ] ℝ) (nz : row c L ≠ 0) : A (row c L) < 0 :=
    square_negative unit unit_pole h hr mass (k := k) (by
      have := row_degree c L hb
      omega) nz
  have nonpos (L : ℂ →ₗ[ℝ] ℝ) : A (row c L) ≤ 0 := by
    by_cases eq : row c L = 0
    · simp [eq, A]
    exact (negative L eq).le
  let R := Complex.reCLM.toLinearMap
  let I := Complex.imCLM.toLinearMap
  have neg : A (row c R) + A (row c I) < 0 := by
    by_cases re : row c R = 0
    · have im : row c I ≠ 0 := fun im => ne (funext fun i =>
        Complex.ext (row_zero c R re i) (row_zero c I im i))
      exact add_neg_of_nonpos_of_neg (nonpos _) (negative _ im)
    exact add_neg_of_neg_of_nonpos (negative _ re) (nonpos _)
  refine lt_of_eq_of_lt ?_ neg
  unfold A
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg ((∑ i, w i) * ·) (sum_congr rfl fun i _ => ?_)
  have norm : Complex.normSq (z (p i)) = (1-latitude (p i)^2)^k := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, hz _ (unit i)]
  rw [component, Complex.normSq_mul, norm, Complex.normSq_apply, row_eval, row_eval]
  change _ = _ * (_ * (series c (latitude (p i))).re^2) +
    _ * (_ * (series c (latitude (p i))).im^2)
  ring

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
