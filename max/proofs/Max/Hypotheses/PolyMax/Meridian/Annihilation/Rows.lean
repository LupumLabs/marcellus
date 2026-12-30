import Max.Hypotheses.PolyMax.Meridian.Basic

/-! # Vanishing rows for a meridional profile

Raising the denominator by two powers multiplies the numerator by a
quadratic polynomial in the site coordinate. Thus the top block of
rows contains every lower block.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Annihilation

open Finset

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a q : Fin m → ℝ} {u b : ℝ} {K : ℕ}

def Rows (a q : Fin m → ℝ) (u b : ℝ) (K : ℕ) : Prop :=
  ∀ l ≤ 2*K+1, ∑ i, q i * (a i)^l / dist (plane (u,b)) (axis (a i))^(2*K+3) = 0

def row (a q : Fin m → ℝ) (p l : ℕ) (y : Space) : ℝ :=
  ∑ i, q i * (a i)^l / dist y (axis (a i))^(2*p+3)

theorem dist_sq (u b t : ℝ) :
    dist (plane (u,b)) (axis t)^2 = (u-t)^2 + b^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp [plane, axis, Fin.sum_univ_three]

theorem Rows.reflect (h : Rows a q u b K) : Rows a q u (-b) K := by
  have e (t : ℝ) : dist (plane (u,-b)) (axis t) = dist (plane (u,b)) (axis t) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [dist_sq, dist_sq, neg_sq])
  intro l hl
  simp_rw [e]
  exact h l hl

theorem Rows.pred (h : Rows a q u b (K+1)) : Rows a q u b K := by
  intro l hl
  have e : row a q K l (plane (u,b)) =
      (u^2+b^2) * row a q (K+1) l (plane (u,b)) -
      2*u * row a q (K+1) (l+1) (plane (u,b)) + row a q (K+1) (l+2) (plane (u,b)) := by
    unfold row
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    let d := dist (plane (u,b)) (axis (a i))
    by_cases hd : d = 0
    · unfold d at hd
      simp [hd]
    have cross : (u - a i)^2 + b^2 = d^2 := (dist_sq u b (a i)).symm
    change q i * a i ^ l / d ^ (2*K+3) = (u^2+b^2) * (q i * a i ^ l / d ^ (2*(K+1)+3)) -
      2*u * (q i * a i ^ (l+1) / d ^ (2*(K+1)+3)) + q i * a i ^ (l+2) / d ^ (2*(K+1)+3)
    rw [show 2*(K+1)+3 = 2*K+3+2 by omega, pow_add d]
    field_simp
    rw [pow_add d (2*K+3) 2, ← cross]
    ring
  change row a q K l (plane (u,b)) = 0
  rw [e]
  unfold row
  rw [h l (by omega), h (l+1) (by omega), h (l+2) (by omega)]
  ring

theorem Rows.lower (h : Rows a q u b K) {p : ℕ} (hp : p ≤ K) : Rows a q u b p := by
  induction K, hp using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih h.pred

end
end Max.Hypotheses.PolyMax.Meridian.Annihilation
