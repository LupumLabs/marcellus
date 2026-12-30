import Max.Hypotheses.PolyMax.Realization.Fourier.Polygon
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A real right inverse of the differential of the moment map

The real part of one Fourier mode contributes two frequencies. Products
with the conjugate frequency leave only the diagonal. The other product
has strictly positive frequency below the polygon size.
-/

namespace Max.Hypotheses.PolyMax.Realization.Fourier

open Complex Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {D L : ℕ} {u : ℂ}

private theorem unit_mul (hu : ‖u‖ = 1) (j : Fin (2*L)) (n : ℕ) :
    vertex u j ^ n * conj (vertex u j ^ n) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_pow, vertex_norm hu]
  simp

private theorem mixed_sum (hu : ‖u‖ = 1) {m n : ℕ} (hm : m < 2*L) (hn : n < 2*L) :
    ∑ j : Fin (2*L), vertex u j ^ m * conj (vertex u j ^ n) =
      if m = n then ↑(2*L) else (0:ℂ) := by
  split
  · subst n
    simp only [unit_mul hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rename_i ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · have eq (j : Fin (2*L)) :
          vertex u j ^ m * conj (vertex u j ^ n) = conj (vertex u j ^ (n-m)) := by
        conv_lhs => rhs; rw [← Nat.add_sub_of_le lt.le, pow_add]
        rw [map_mul, ← mul_assoc, unit_mul hu, one_mul]
      simp only [eq, ← map_sum, power_sum u (by omega : 0 < n-m) (by omega : n-m < 2*L), map_zero]
    · have eq (j : Fin (2*L)) :
          vertex u j ^ m * conj (vertex u j ^ n) = vertex u j ^ (m-n) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel lt.le, pow_add]
        rw [mul_assoc, unit_mul hu, mul_one]
      simp only [eq, power_sum u (by omega : 0 < m-n) (by omega : m-n < 2*L)]

private theorem real_sum (h : D < L) (hu : ‖u‖ = 1) (m n : Fin D) (c : ℂ) :
    ∑ j : Fin (2*L), vertex u j ^ (m.val+1) *
      ((c * conj (vertex u j ^ (n.val+1))).re : ℂ) =
      if m = n then L*c else (0:ℂ) := by
  have eq (j : Fin (2*L)) :
      2 * (vertex u j ^ (m.val+1) * ((c * conj (vertex u j ^ (n.val+1))).re : ℂ)) =
      c * (vertex u j ^ (m.val+1) * conj (vertex u j ^ (n.val+1))) +
        conj c * vertex u j ^ (m.val+1 + (n.val+1)) := by
    have hr := add_conj (c * conj (vertex u j ^ (n.val+1)))
    rw [ofReal_mul, ofReal_ofNat] at hr
    rw [mul_left_comm, ← hr, map_mul, starRingEnd_self_apply, pow_add]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mul_sum]
  simp only [eq, sum_add_distrib, ← mul_sum, mixed_sum hu (by omega : m.val+1 < 2*L)
    (by omega : n.val+1 < 2*L), power_sum u (by omega : 0 < m.val+1 + (n.val+1))
    (by omega : m.val+1 + (n.val+1) < 2*L)]
  split <;> rename_i e
  · rw [if_pos (Fin.ext (by omega) : m = n)]
    push_cast
    ring
  · rw [if_neg (by intro he; subst n; simp at e : m ≠ n)]
    ring

/-- The angle variation used to prescribe the positive modes. -/
def shift (u : ℂ) (j : Fin (2*L)) : (Fin D → ℂ) →L[ℝ] ℝ :=
  (sign j / (L : ℝ)) • ∑ n : Fin D, reCLM.comp
    ((conj (vertex u j ^ (n.val+1)) / ((n.val+1 : ℕ) * I)) •
      (ContinuousLinearMap.proj n : (Fin D → ℂ) →L[ℝ] ℂ))

theorem shift_apply (u : ℂ) (j : Fin (2*L)) (z : Fin D → ℂ) :
    shift u j z = sign j / (L : ℝ) * ∑ n : Fin D,
      (z n / ((n.val+1 : ℕ) * I) * conj (vertex u j ^ (n.val+1))).re := by
  simp only [shift, smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, reCLM_apply]
  congr 1
  refine sum_congr rfl fun n _ => congrArg Complex.re ?_
  ring

/-- The infinitesimal changes of the complex moments equal the input. -/
theorem response (h : D < L) (hu : ‖u‖ = 1) (m : Fin D) (z : Fin D → ℂ) :
    ∑ j : Fin (2*L), (sign j : ℂ) * vertex u j ^ (m.val+1) *
      ((m.val+1 : ℕ) * I) * (shift u j z : ℂ) = z m := by
  have step (j : Fin (2*L)) :
      (sign j : ℂ) * vertex u j ^ (m.val+1) * ((m.val+1 : ℕ) * I) * (shift u j z : ℂ) =
      ((m.val+1 : ℕ) * I) / L * ∑ n : Fin D, vertex u j ^ (m.val+1) *
        ((z n / ((n.val+1 : ℕ) * I) * conj (vertex u j ^ (n.val+1))).re : ℂ) := by
    have sq : (sign j : ℂ)^2 = 1 := by exact_mod_cast sign_sq j
    rw [shift_apply, ofReal_mul, ofReal_div, ofReal_natCast, ofReal_sum, ← mul_sum]
    generalize (∑ n : Fin D, ((z n / ((n.val+1 : ℕ) * I) *
      conj (vertex u j ^ (n.val+1))).re : ℂ)) = a
    calc
      _ = (sign j : ℂ)^2 * (((m.val+1 : ℕ) * I) / L * (vertex u j ^ (m.val+1) * a)) := by ring
      _ = _ := by rw [sq, one_mul]
  simp only [step]
  rw [← mul_sum, sum_comm]
  simp only [real_sum h hu m, sum_ite_eq, mem_univ, if_true]
  have nz : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have nm : (↑(m.val+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m.val
  field_simp

end
end Max.Hypotheses.PolyMax.Realization.Fourier
