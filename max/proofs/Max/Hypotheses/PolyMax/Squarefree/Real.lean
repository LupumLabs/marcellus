import Max.Hypotheses.PolyMax.Squarefree.Laplacian
import Mathlib.Algebra.Squarefree.Basic

/-! # A nonzero real harmonic polynomial is squarefree

At the top degree the functional evaluating an iterated Laplacian at zero
is strictly positive on squares. The Leibniz rule also makes this functional
annihilate the product of a harmonic polynomial with any polynomial of
sufficiently low degree. This proves squarefreeness without a measure or a
homogeneity assumption.
-/

namespace Max.Hypotheses.PolyMax.HarmonicForm

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ : Type*} [Fintype σ]

/-- The product pairing given by an iterated Laplacian evaluated at the origin. -/
def moment (n : ℕ) (f g : MvPolynomial σ ℝ) : ℝ :=
  eval (fun _ => 0) ((lap ^ n) (f * g))

private theorem moment_succ (n : ℕ) (f g : MvPolynomial σ ℝ) :
    moment (n + 1) f g = moment n (lap f) g + moment n f (lap g) +
      ∑ i, (moment n (pderiv i f) (pderiv i g) + moment n (pderiv i f) (pderiv i g)) := by
  simp only [moment, pow_succ, Module.End.mul_apply, lap_mul, map_add, map_sum]

/-- During the Leibniz expansion, the two factors can carry different numbers
of Laplacians. At a leaf of the expansion only equal numbers can survive. -/
theorem moment_nonneg (n a b : ℕ) (f : MvPolynomial σ ℝ) (bd : f.totalDegree ≤ n + a + b) :
    0 ≤ moment n ((lap ^ a) f) ((lap ^ b) f) := by
  induction n generalizing f a b with
  | zero =>
    by_cases ha : (lap ^ a) f = 0
    · simp [ha, moment]
    by_cases hb : (lap ^ b) f = 0
    · simp [hb, moment]
    have := lap_pow_degree ha
    have := lap_pow_degree hb
    have eq : a = b := by omega
    simp only [eq, moment, pow_zero, Module.End.one_apply, map_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    rw [moment_succ]
    refine add_nonneg (add_nonneg ?_ ?_) (sum_nonneg fun i _ => ?_)
    · simpa only [pow_succ', Module.End.mul_apply] using ih (a + 1) b f (by omega)
    · simpa only [pow_succ', Module.End.mul_apply] using ih a (b + 1) f (by omega)
    · have hi := ih a b (pderiv i f) (by
        by_cases h : pderiv i f = 0
        · simp [h]
        have := partial_degree h
        omega)
      rw [partial_lap_pow, partial_lap_pow]
      exact add_nonneg hi hi

/-- A top mixed derivative is nonzero, giving a strictly positive contribution. -/
theorem moment_pos {n : ℕ} {f : MvPolynomial σ ℝ} (hf : f ≠ 0) (deg : f.totalDegree = n) :
    0 < moment n f f := by
  induction n generalizing f with
  | zero =>
    have c := totalDegree_eq_zero_iff_eq_C.mp deg
    rw [c, C_ne_zero] at hf
    rw [c]
    simp only [moment, pow_zero, Module.End.one_apply, map_mul, eval_C]
    exact mul_self_pos.mpr hf
  | succ n ih =>
    rw [moment_succ]
    refine add_pos_of_nonneg_of_pos (add_nonneg ?_ ?_) (sum_pos' ?_ ?_)
    · simpa using moment_nonneg n 1 0 f (by omega)
    · simpa using moment_nonneg n 0 1 f (by omega)
    · intro i _
      have hi := moment_nonneg n 0 0 (pderiv i f) (by
        by_cases h : pderiv i f = 0
        · simp [h]
        have := partial_degree h
        omega)
      simpa using add_nonneg hi hi
    · obtain ⟨i, nz, eq⟩ := exists_partial (f := f) (by omega)
      have hi := ih nz (by omega)
      exact ⟨i, mem_univ _, add_pos hi hi⟩

theorem moment_zero {n : ℕ} {h r : MvPolynomial σ ℝ} (harm : lap h = 0)
    (deg : r.totalDegree < n) : moment n h r = 0 := by
  induction n generalizing h r with
  | zero => omega
  | succ n ih =>
    have drop : moment n h (lap r) = 0 := by
      by_cases hr : lap r = 0
      · simp [hr, moment]
      have := lap_degree hr
      exact ih harm (by omega)
    rw [moment_succ, harm, drop, sum_eq_zero]
    · simp [moment]
    intro i _
    by_cases hi : pderiv i r = 0
    · simp [hi, moment]
    have := partial_degree hi
    have hz := ih (h := pderiv i h) (r := pderiv i r)
      (by rw [← partial_lap, harm, map_zero]) (by omega)
    rw [hz, zero_add]

/-- No repeated nonconstant real factor can occur in a nonzero harmonic
polynomial. If `h = q² r` then `h r = (q r)²` contradicts the two moment laws. -/
theorem squarefree {h : MvPolynomial σ ℝ} (nz : h ≠ 0) (harm : lap h = 0) :
    Squarefree h := by
  rintro q ⟨r, rfl⟩
  have hq := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have hr := right_ne_zero_of_mul nz
  by_cases deg : q.totalDegree = 0
  · have c := totalDegree_eq_zero_iff_eq_C.mp deg
    rw [c, C_ne_zero] at hq
    rw [c]
    exact (isUnit_iff_ne_zero.mpr hq).map C
  have pos := moment_pos (mul_ne_zero hq hr) rfl
  have zero := moment_zero (n := (q * r).totalDegree) (r := r) harm
    (by rw [totalDegree_mul_of_isDomain hq hr]; omega)
  rw [moment, show q * q * r * r = q * r * (q * r) by ring] at zero
  exact (pos.ne' zero).elim

end
end Max.Hypotheses.PolyMax.HarmonicForm
