import Max.Hypotheses.PolyMax.Realization.Weighted.Pole.Polygon
import Max.Hypotheses.PolyMax.Realization.Weighted.Read

/-! # Fourier synthesis at the pole

A constant offset in each mode makes the omitted vertex stationary.
Adjacent coefficients of the signed chord give a triangular system for
the required angle velocities.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted.Pole

open Complex Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

private theorem mixed {n k : ℕ} (hn : 0 < n) (hn' : n ≤ L) (hk : 0 < k) (hk' : k ≤ L) :
    ∑ j : Fin (2*L), conj (node j ^ k) * node j ^ n =
      if n = k then ↑(2*L) else (-1:ℂ) := by
  have cancel (j : Fin (2*L)) (m : ℕ) : conj (node j ^ m) * node j ^ m = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_pow, unit]
    simp
  split
  · subst n
    simp only [cancel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rename_i ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · have eq (j : Fin (2*L)) : conj (node j ^ k) * node j ^ n = conj (node j ^ (k-n)) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel lt.le, pow_add]
        rw [map_mul, mul_assoc, cancel, mul_one]
      simp only [eq, ← map_sum, sum_eq (by omega : 0 < k-n) (by omega : k-n < 2*L+1),
        map_neg, map_one]
    · have eq (j : Fin (2*L)) : conj (node j ^ k) * node j ^ n = node j ^ (n-k) := by
        conv_lhs => rhs; rw [← Nat.add_sub_of_le lt.le, pow_add]
        rw [← mul_assoc, cancel, one_mul]
      simp only [eq, sum_eq (by omega : 0 < n-k) (by omega : n-k < 2*L+1)]

theorem reflect (j : Fin (2*L)) (m : ℕ) (hm : m ≤ L) :
    node j ^ (L+1+m) = conj (node j ^ (L-m)) := by
  have eq : node j ^ (L-m) * conj (node j ^ (L-m)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_pow, unit]
    simp
  calc
    _ = node j ^ (L+1+m) * (node j ^ (L-m) * conj (node j ^ (L-m))) := by rw [eq, mul_one]
    _ = _ := by rw [← mul_assoc, ← pow_add, show L+1+m+(L-m)=2*L+1 by omega, order, one_mul]

private theorem orthogonal (h : D < L) (k n : Fin (D+1)) (c : ℂ) :
    ∑ j : Fin (2*L), node j ^ (L+1+k.val) *
      (↑(2 * (c * (node j ^ (L-n.val) - 1)).re : ℝ) : ℂ) =
      if n = k then (↑(2*L+1) : ℂ)*c else 0 := by
  have term (j : Fin (2*L)) :
      node j ^ (L+1+k.val) * (↑(2 * (c * (node j ^ (L-n.val) - 1)).re : ℝ) : ℂ) =
        c * (conj (node j ^ (L-k.val)) * node j ^ (L-n.val)) +
        conj c * conj (node j ^ ((L-k.val)+(L-n.val))) -
        (c + conj c) * conj (node j ^ (L-k.val)) := by
    rw [reflect j _ (by omega), ← add_conj, map_mul, map_sub, map_one, pow_add, map_mul]
    ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← map_sum,
    mixed (by omega : 0 < L-n.val) (by omega : L-n.val ≤ L) (by omega : 0 < L-k.val)
      (by omega : L-k.val ≤ L),
    sum_eq (by omega : 0 < L-k.val+(L-n.val)) (by omega : L-k.val+(L-n.val) < 2*L+1),
    sum_eq (by omega : 0 < L-k.val) (by omega : L-k.val < 2*L+1), map_neg, map_one]
  by_cases e : n = k
  · subst n
    simp
    ring
  · rw [if_neg (by intro eq; exact e (Fin.ext (by omega)) : L-n.val ≠ L-k.val), if_neg e]
    ring

/-- Solve the adjacent-mode recurrence, starting with the real mass. -/
def velocity (D : ℕ) : ℕ → Data D →L[ℝ] ℂ
  | 0 => (-(2:ℂ)⁻¹) • ofRealCLM.comp (ContinuousLinearMap.fst ℝ _ _)
  | n+1 => if h : n < D then
      (2 * (↑(n+1 : ℕ) : ℂ) + 1)⁻¹ •
        ((2 * (↑(n+1 : ℕ) : ℂ) - 1) • velocity D n -
          (ContinuousLinearMap.proj (⟨n,h⟩ : Fin D)).comp (ContinuousLinearMap.snd ℝ _ _))
    else 0

theorem velocity_zero (x : Data D) : velocity D 0 x = -(x.1 : ℂ) / 2 := by
  rw [velocity, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  change -((2:ℂ)⁻¹) * (x.1 : ℂ) = _
  ring

theorem velocity_step (m : Fin D) (x : Data D) :
    (2 * (↑(m.val+1 : ℕ) : ℂ) - 1) * velocity D m.val x -
      (2 * (↑(m.val+1 : ℕ) : ℂ) + 1) * velocity D (m.val+1) x = x.2 m := by
  have ne : (2 * (↑(m.val+1 : ℕ) : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by omega : 2*(m.val+1)+1 ≠ 0)
  rw [velocity, dif_pos m.isLt, smul_apply, sub_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, mul_inv_cancel_left₀ ne, sub_sub_cancel]
  rfl

def shift (j : Fin (2*L)) : Data D →L[ℝ] ℝ :=
  (↑(2*L+1) : ℝ)⁻¹ • ∑ n : Fin (D+1), (2:ℝ) • reCLM.comp
    ((node j ^ (L-n.val) - 1) • velocity D n.val)

theorem synthesis (h : D < L) (k : ℕ) (hk : k ≤ D) (x : Data D) :
    ∑ j : Fin (2*L), node j ^ (L+1+k) * (shift j x : ℂ) = velocity D k x := by
  have eq (j : Fin (2*L)) :
      node j ^ (L+1+k) * (shift j x : ℂ) =
        (↑(2*L+1) : ℂ)⁻¹ * ∑ n : Fin (D+1), node j ^ (L+1+k) *
          (↑(2 * (velocity D n.val x * (node j ^ (L-n.val) - 1)).re : ℝ) : ℂ) := by
    simp only [shift, smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      reCLM_apply, ofReal_mul, ofReal_inv, ofReal_natCast, ofReal_sum]
    rw [mul_left_comm, Finset.mul_sum _ _ (node j ^ (L+1+k))]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [mul_comm _ (velocity D n.val x)]
  simp only [eq]
  rw [← Finset.mul_sum, sum_comm]
  let k' : Fin (D+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have ne : (↑(2*L+1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2*L+1 ≠ 0)
  have col (n : Fin (D+1)) :
      (∑ j : Fin (2*L), node j ^ (L+1+k) *
        (↑(2 * (velocity D n.val x * (node j ^ (L-n.val) - 1)).re : ℝ) : ℂ)) =
        if n = k' then (↑(2*L+1) : ℂ)*velocity D n.val x else 0 :=
    orthogonal h k' n (velocity D n.val x)
  simp only [col, sum_ite_eq', mem_univ, if_true, inv_mul_cancel_left₀ ne]
  rfl

end
end Max.Hypotheses.PolyMax.Realization.Weighted.Pole
