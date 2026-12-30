import Max.Hypotheses.PolyMax.Realization.Fourier.Polygon

/-! # An odd regular polygon with the vertex 1 omitted

At the limiting pole the weight is the chord to 1. With alternating
signs this chord is a difference of two integer Fourier modes.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted.Pole

open Complex Topology Filter Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {L : ℕ}

private def root (L : ℕ) := exp (2 * Real.pi * I / (↑(2*L+1) : ℂ))

private theorem primitive (L : ℕ) : IsPrimitiveRoot (root L) (2*L+1) :=
  isPrimitiveRoot_exp _ (by omega)

def node (j : Fin (2*L)) : ℂ := root L ^ (j.val+1)

theorem unit (j : Fin (2*L)) : ‖node j‖ = 1 := by
  rw [node, norm_pow, (primitive L).norm'_eq_one (by omega), one_pow]

theorem order (j : Fin (2*L)) : node j ^ (2*L+1) = 1 := by
  rw [node, ← pow_mul, mul_comm, pow_mul, (primitive L).pow_eq_one, one_pow]

theorem injective (L : ℕ) : Function.Injective (node (L := L)) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj ((primitive L).pow_inj (by omega : i.val+1 < 2*L+1)
    (by omega : j.val+1 < 2*L+1) h))

theorem imag (j : Fin (2*L)) : (node j).im ≠ 0 := by
  intro h
  have hc : node j * conj (node j) = 1 := by rw [mul_conj, normSq_eq_norm_sq, unit]; simp
  rw [conj_eq_iff_im.mpr h, ← sq] at hc
  have ho := order j
  rw [pow_succ, pow_mul, hc, one_pow, one_mul] at ho
  exact (primitive L).pow_ne_one_of_pos_of_lt (by omega : j.val+1 ≠ 0) (by omega) ho

theorem sum_eq {m : ℕ} (hm : 0 < m) (lt : m < 2*L+1) :
    ∑ j : Fin (2*L), node j ^ m = -1 := by
  have zero : ∑ j : Fin (2*L+1), (root L ^ m)^j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (root L^m)^k)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr
      ((primitive L).pow_ne_one_of_pos_of_lt hm.ne' lt))
    rw [mul_geom_sum, ← pow_mul, mul_comm m, pow_mul, (primitive L).pow_eq_one, one_pow,
      sub_self, mul_zero]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero] at zero
  refine Eq.trans (b := ∑ j : Fin (2*L), (root L ^ m)^j.succ.val) ?_
    (eq_neg_of_add_eq_zero_right zero)
  exact sum_congr rfl fun j _ => by rw [node, Fin.val_succ, ← pow_mul, mul_comm, pow_mul]

private def angle (j : Fin (2*L)) : ℝ := (↑(j.val+1) : ℝ) * Real.pi / (2*L+1)

private theorem angle_pos (j : Fin (2*L)) : 0 < angle j := by unfold angle; positivity

private theorem angle_lt (j : Fin (2*L)) : angle j < Real.pi := by
  have lt : (↑(j.val+1) : ℝ) < 2*L+1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  rw [angle, div_lt_iff₀ (by positivity), mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right lt Real.pi_pos

private theorem node_exp (j : Fin (2*L)) :
    node j = exp (2 * (angle j : ℂ) * I) := by
  rw [node, root, ← exp_nat_mul]
  congr 1
  unfold angle
  push_cast
  ring

private theorem powers (j : Fin (2*L)) :
    node j ^ (L+1) = -(Fourier.sign j : ℂ) * exp (angle j * I) ∧
    node j ^ L = -(Fourier.sign j : ℂ) * exp (-(angle j : ℂ) * I) := by
  have base : exp ((2*L+1 : ℂ) * (angle j : ℂ) * I) = -(Fourier.sign j : ℂ) := by
    have ne : (2*L+1 : ℂ) ≠ 0 := by exact_mod_cast (show (2*L+1 : ℕ) ≠ 0 by omega)
    rw [show (2*L+1 : ℂ) * (angle j : ℂ) * I = (↑(j.val+1) : ℂ) * (Real.pi * I) by
      unfold angle; push_cast; field_simp]
    rw [exp_nat_mul, exp_pi_mul_I, Fourier.sign, ofReal_pow, ofReal_neg, ofReal_one, pow_succ]
    ring
  rw [← base, node_exp, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  constructor <;> congr 1 <;> push_cast <;> ring

def point (j : Fin (2*L)) (s : ℝ) := node j * exp (2 * (s:ℂ) * I)

theorem point_zero (j : Fin (2*L)) : point j 0 = node j := by simp [point]

theorem point_norm (j : Fin (2*L)) (s : ℝ) : ‖point j s‖ = 1 := by
  simp [point, unit, norm_exp]

def gain (a : ℝ) (z : ℂ) := Real.sqrt (1 - 2*a*z.re + a^2)

private theorem chord (j : Fin (2*L)) :
    ∀ᶠ s in 𝓝 (0:ℝ), gain 1 (point j s) = 2 * Real.sin (angle j + s) := by
  have near : Tendsto (fun s : ℝ => angle j + s) (𝓝 0) (𝓝 (angle j)) := by
    simpa using (show Continuous (fun s : ℝ => angle j + s) by fun_prop).tendsto (0:ℝ)
  filter_upwards [near.eventually (lt_mem_nhds (angle_pos j)),
    near.eventually (gt_mem_nhds (angle_lt j))] with s hs ht
  have pos := Real.sin_pos_of_pos_of_lt_pi hs ht
  have re : (point j s).re = Real.cos (2*(angle j+s)) := by
    rw [point, node_exp, ← exp_add, ← exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [gain, re, Real.cos_two_mul, show 1 - 2*1*(2*Real.cos (angle j+s)^2-1) + (1:ℝ)^2 =
    (2*Real.sin (angle j+s))^2 by nlinarith [Real.sin_sq_add_cos_sq (angle j+s)],
    Real.sqrt_sq (by positivity)]

/-- With the alternating sign, the limiting chord is exactly a pair of
half-angle exponentials. The expression is valid locally at every node. -/
theorem signed_chord (j : Fin (2*L)) :
    ∀ᶠ s in 𝓝 (0:ℝ), ((Fourier.sign j * gain 1 (point j s) : ℝ) : ℂ) =
      I * (node j ^ (L+1) * exp (s * I) - node j ^ L * exp (-(s:ℂ) * I)) := by
  filter_upwards [chord j] with s eq
  rw [eq, ofReal_mul, ofReal_mul, ofReal_sin, ofReal_add, ofReal_ofNat, Complex.sin,
    (powers j).1, (powers j).2, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  simp only [add_mul, neg_add, neg_mul]
  ring

end
end Max.Hypotheses.PolyMax.Realization.Weighted.Pole
