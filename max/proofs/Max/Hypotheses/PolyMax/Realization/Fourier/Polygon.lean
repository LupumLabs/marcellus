import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Orthogonality on an alternating regular polygon -/

namespace Max.Hypotheses.PolyMax.Realization.Fourier

open Complex Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {L : ℕ} {u : ℂ}

/-- The strength at vertex `j`. -/
def sign (j : Fin (2*L)) : ℝ := (-1)^j.val

/-- The common rotation is specified by the first vertex. -/
def vertex (u : ℂ) (j : Fin (2*L)) : ℂ :=
  u * exp (2 * Real.pi * I / (↑(2*L) : ℂ)) ^ j.val

theorem sign_sq (j : Fin (2*L)) : sign j ^ 2 = 1 := by
  rw [sign, ← pow_mul, mul_comm, pow_mul]
  simp

theorem sign_sum (L : ℕ) : ∑ j : Fin (2*L), sign j = 0 := by
  unfold sign
  rw [Fin.sum_univ_eq_sum_range (fun j => (-1:ℝ)^j)]
  apply mul_left_cancel₀ (show (-1:ℝ)-1 ≠ 0 by norm_num)
  rw [mul_geom_sum, pow_mul]
  simp

private def root (L : ℕ) := exp (2 * Real.pi * I / (↑(2*L) : ℂ))

private theorem primitive (hL : 0 < L) : IsPrimitiveRoot (root L) (2*L) :=
  isPrimitiveRoot_exp _ (by omega)

theorem vertex_norm (hu : ‖u‖ = 1) (j : Fin (2*L)) : ‖vertex u j‖ = 1 := by
  have := j.isLt
  change ‖u * root L ^ j.val‖ = 1
  rw [norm_mul, hu, norm_pow, (primitive (L := L) (by omega)).norm'_eq_one (by omega)]
  simp

theorem vertex_injective (hu : ‖u‖ = 1) :
    Function.Injective (vertex (L := L) u) := by
  intro i j e
  have := i.isLt
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  exact Fin.ext ((primitive (L := L) (by omega)).pow_inj i.isLt j.isLt
    (mul_left_cancel₀ hn e))

/-- Rotate by one quarter of a step, avoiding both coordinate axes. -/
theorem exists_rotation (L : ℕ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j : Fin (2*L), (vertex u j).re ≠ 0 ∧ (vertex u j).im ≠ 0 := by
  by_cases hz : L = 0
  · exact ⟨1, norm_one, fun j => by have := j.isLt; omega⟩
  let u := exp (Real.pi / 2 * I / (↑(2*L) : ℂ))
  have pow : u ^ (2*L) = I := by
    rw [← exp_pi_div_two_mul_I]
    unfold u
    rw [← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast (show 2*L ≠ 0 by omega))]
  refine ⟨u, ?_, fun j => ?_⟩
  · simp [u, norm_exp, div_re]
  have eq : vertex u j ^ (2*L) = I := by
    change (u * root L ^ j.val) ^ (2*L) = I
    rw [mul_pow, ← pow_mul, mul_comm j.val, pow, pow_mul, (primitive (by omega)).pow_eq_one,
      one_pow, mul_one]
  have nz : ((vertex u j)^2).im ≠ 0 := by
    intro h
    have hc := congrArg (fun z : ℂ => z^L) (conj_eq_iff_im.mpr h)
    change (conj (vertex u j ^ 2)) ^ L = (vertex u j ^ 2) ^ L at hc
    rw [← map_pow, ← pow_mul, eq, conj_I] at hc
    have := congrArg Complex.im hc
    norm_num at this
  constructor <;> intro h <;> exact nz (by simp [sq, mul_im, h])

private theorem geometric {z : ℂ} (hz : z ≠ 1) (hp : z^(2*L) = 1) :
    ∑ j : Fin (2*L), z^j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => z^j)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  rw [mul_geom_sum, hp, sub_self, mul_zero]

theorem power_sum {m : ℕ} (u : ℂ) (hm : 0 < m) (lt : m < 2*L) :
    ∑ j : Fin (2*L), vertex u j ^ m = 0 := by
  have prim := primitive (L := L) (by omega)
  have ne : root L ^ m ≠ 1 := by
    intro eq
    exact hm.ne' (prim.pow_inj lt (by omega : 0 < 2*L) (by rwa [pow_zero]))
  have eq : ∀ j : Fin (2*L), vertex u j ^ m = u^m * (root L ^ m)^j.val := by
    intro j
    change (u * root L ^ j.val)^m = _
    rw [mul_pow, ← pow_mul, mul_comm j.val, pow_mul]
  simp only [eq, ← mul_sum]
  rw [geometric ne (by rw [← pow_mul, mul_comm m, pow_mul, prim.pow_eq_one, one_pow]), mul_zero]

theorem signed_sum {m : ℕ} (u : ℂ) (hm : 0 < m) (lt : m < L) :
    ∑ j : Fin (2*L), (sign j : ℂ) * vertex u j ^ m = 0 := by
  have prim := primitive (L := L) (by omega)
  have ne : -(root L ^ m) ≠ 1 := by
    intro eq
    have sq : root L ^ (m*2) = 1 := by
      rw [pow_mul, ← neg_sq, eq, one_pow]
    have := prim.pow_inj (by omega : m*2 < 2*L) (by omega : 0 < 2*L) (by rwa [pow_zero])
    omega
  have eq : ∀ j : Fin (2*L), (sign j : ℂ) * vertex u j ^ m = u^m * (-(root L ^ m))^j.val := by
    intro j
    change (↑((-1:ℝ)^j.val) : ℂ) * (u * root L ^ j.val)^m = _
    rw [ofReal_pow, ofReal_neg, ofReal_one, neg_eq_neg_one_mul (root L ^ m), mul_pow, mul_pow,
      ← pow_mul, mul_comm j.val, pow_mul]
    ring
  simp only [eq, ← mul_sum]
  rw [geometric ne (by rw [Even.neg_pow (even_two_mul L), ← pow_mul, mul_comm m, pow_mul,
    prim.pow_eq_one, one_pow]), mul_zero]

end
end Max.Hypotheses.PolyMax.Realization.Fourier
