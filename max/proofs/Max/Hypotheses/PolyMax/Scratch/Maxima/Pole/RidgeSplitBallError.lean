import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBall
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallScalar

/-! # Per-site estimates on a disk

Approximate every distance from the centre X independently, with absolute
error at most t. The lower bound d − (t + r) controls both the field error
at X and the directional Hessian error on the whole disk of radius r.
There are no cancellations in the error estimates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallError

open Electrostatics Challenge Offplane Split Finset Metric RidgeSplitBall
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q d t : Fin n → ℝ} {v X Z : Space}
  {r b m : ℝ}

/-- Approximate centre distances and a positive margin to all sites. -/
structure Fit (p : Fin n → Space) (X : Space) (d t : Fin n → ℝ) (r : ℝ) : Prop where
  radius : 0 < r
  gap : ∀ i, t i + r < d i
  close : ∀ i, |dist X (p i) - d i| ≤ t i

/-- Approximate field at the centre using supplied distances. -/
def force (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) (d : Fin n → ℝ) :=
  ∑ i, (q i / d i ^ 3) • (X - p i)

/-- Approximate directional Hessian at the centre using supplied distances. -/
def form (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) (d : Fin n → ℝ) (u : Space) :=
  ∑ i, q i * (3 * ⟪X - p i,u⟫ ^ 2 / d i ^ 5 - ‖u‖ ^ 2 / d i ^ 3)

/-- Absolute error for the field, including both components. -/
def forceError (q d t : Fin n → ℝ) (r : ℝ) :=
  ∑ i, |q i| * (3 * t i / (d i - (t i + r)) ^ 3)

/-- Uniform directional Hessian error on the disk for unit directions. -/
def formError (q d t : Fin n → ℝ) (r : ℝ) :=
  ∑ i, |q i| * (30 * (t i + r) / (d i - (t i + r)) ^ 4)

theorem Fit.nonneg (h : Fit p X d t r) (i : Fin n) : 0 ≤ t i :=
  (abs_nonneg _).trans (h.close i)

theorem Fit.positive (h : Fit p X d t r) (i : Fin n) : 0 < d i :=
  (add_pos_of_nonneg_of_pos (h.nonneg i) h.radius).trans (h.gap i)

theorem Fit.distance (h : Fit p X d t r) (hz : dist Z X ≤ r) (i : Fin n) :
    |dist Z (p i) - d i| ≤ t i + r := by
  rw [show dist Z (p i) - d i = dist X (p i) - d i +
    (dist Z (p i) - dist X (p i)) by ring]
  exact (abs_add_le _ _).trans
    (add_le_add (h.close i) ((abs_dist_sub_le _ _ _).trans hz))

theorem Fit.away (h : Fit p X d t r) (hz : dist Z X ≤ r) (i : Fin n) : Z ≠ p i := by
  have lo := (abs_le.mp (h.distance hz i)).1
  exact dist_pos.mp (by linarith only [lo,h.gap i])

/-- The field approximation error is measured at the centre only. -/
theorem force_bound (q : Fin n → ℝ) (h : Fit p X d t r) :
    ‖field p q X - force p q X d‖ ≤ forceError q d t r := by
  unfold field force forceError
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have lo := (abs_le.mp (h.close i)).1
  have r0 := h.radius
  have hi := RidgeSplitBallScalar.weighted (sub_pos.mpr (h.gap i))
    (by linarith only [lo,r0] : d i - (t i + r) ≤ dist X (p i))
    (sub_le_self _ (add_nonneg (h.nonneg i) r0.le)) (h.close i)
  rw [weight,← sub_smul,norm_smul,Real.norm_eq_abs,← dist_eq_norm,
    show q i / dist X (p i) ^ 3 - q i / d i ^ 3 =
      q i * (1 / dist X (p i) ^ 3 - 1 / d i ^ 3) by ring,
    abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

/-- The same centre approximation works for the Hessian at any point of
the ball. The direction need not be tangent, or even nonzero. -/
theorem form_bound (q : Fin n → ℝ) (h : Fit p X d t r) (hz : dist Z X ≤ r) (u : Space) :
    |iteratedFDeriv ℝ 2 (potential q p) Z ![u,u] - form p q X d u| ≤
      formError q d t r * ‖u‖ ^ 2 := by
  rw [hessian_self (h.away hz)]
  simp only [form,formError,mul_sum,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have close := h.distance hz i
  have common := add_nonneg (h.nonneg i) h.radius.le
  have width : |⟪Z - p i,u⟫ - ⟪X - p i,u⟫| ≤ (t i + r) * ‖u‖ := by
    rw [← inner_sub_left,sub_sub_sub_cancel_right]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact hz.trans (le_add_of_nonneg_left (h.nonneg i))
  have len : |⟪Z - p i,u⟫| ≤ dist Z (p i) * ‖u‖ := by
    rw [dist_eq_norm]
    exact abs_real_inner_le_norm _ _
  have le := RidgeSplitBallScalar.curvature (sub_pos.mpr (h.gap i))
    (by linarith only [(abs_le.mp close).1] : d i - (t i + r) ≤ dist Z (p i))
    (sub_le_self _ common) (h.gap i).le close len width
  apply le_trans _ (show |q i| * _ ≤ _ from
    (mul_le_mul_of_nonneg_left le (abs_nonneg (q i))).trans_eq (mul_assoc _ _ _).symm)
  rw [← abs_mul]
  exact le_of_eq (congrArg abs (by unfold weight; ring))

/-- The rational validator only needs to supply bounds on the two approximations. -/
theorem certify (unit : ‖v‖ = 1) (level : ∀ i, ⟪v,p i⟫ = b) (plane : ⟪v,X⟫ = b)
    (h : Fit p X d t r) (hm : 0 < m)
    (small : ‖force p q X d‖ + forceError q d t r < m * r)
    (margin : ∀ u : Space, ⟪v,u⟫ = 0 → form p q X d u ≤ -(m + formError q d t r) * ‖u‖ ^ 2) :
    (∃ Y, dist Y X < r ∧ Peak.Maximum p q v b Y) ∧
      (disk v b X r ∩ equilibria q p).Subsingleton := by
  have off : ∀ Z ∈ disk v b X r, ∀ i, Z ≠ p i :=
    fun _ hz => h.away (mem_closedBall.mp hz.1)
  have neg : ∀ Z ∈ disk v b X r, ∀ u : Space, ⟪v,u⟫ = 0 →
      iteratedFDeriv ℝ 2 (potential q p) Z ![u,u] ≤ -m * ‖u‖ ^ 2 := by
    intro Z hz u hu
    have le := (abs_le.mp (form_bound q h (mem_closedBall.mp hz.1) u)).2
    linarith only [le,margin u hu]
  refine ⟨exists_maximum unit level plane h.radius hm off neg ?_,unique hm off neg⟩
  have le := norm_sub_norm_le (field p q X) (force p q X d)
  linarith only [le,force_bound q h,small]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallError
