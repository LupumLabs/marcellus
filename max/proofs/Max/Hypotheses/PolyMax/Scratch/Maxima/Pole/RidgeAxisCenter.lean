import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisFrame
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisBalance

/-! # Every maximum is on the bisector

Assume the two marks have equal nonpositive strengths, and all other sites
have nonnegative strengths and lie on their perpendicular bisector. At a
maximum in the open side the horizontal field equation and tilted Hessian
inequalities force the horizontal offset to vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisCenter

open Challenge Electrostatics Finset Ridge RidgeFar RidgeAxisFrame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e X : Space} {b : ℝ} (A : Axes p i l v e b)

/-- Horizontal equilibrium when every unmarked site is on the bisector. -/
theorem balance (same : q l = q i) (sites : ∀ j ∈ rest i l, dist (p j) (p i) = dist (p j) (p l))
    (he : X ∈ equilibria q p) :
    A.offset X * (∑ j, weight p q X j) =
      q i * A.L * (1 / dist X (p i) ^ 3 - 1 / dist X (p l) ^ 3) := by
  have proj := congrArg (fun Y => ⟪Y, A.w⟫) (mem_iff.mp he).2
  simp only [field, sum_inner, real_inner_smul_left, inner_zero_left] at proj
  have eq : (∑ j, weight p q X j) * A.offset X =
      ∑ j, weight p q X j * A.offset (p j) := by
    rw [← sub_eq_zero, sum_mul, ← sum_sub_distrib, ← proj]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub, Axes.offset, Axes.offset, ← inner_sub_left, sub_sub_sub_cancel_right]
  have vanish : ∑ j ∈ rest i l, weight p q X j * A.offset (p j) = 0 :=
    sum_eq_zero fun j hj => by rw [A.offset_zero (sites j hj), mul_zero]
  rw [mul_comm, eq, RidgeAxisFrame.split A.f, vanish, A.offset_left, A.offset_right, weight,
    weight, same]
  ring

include A in
private theorem floor (h : Maximum p q v b X) (u : Space) (tangent : ⟪v, u⟫ = 0)
    (large : 1 ≤ ‖u‖ ^ 2) :
    3 * (∑ j, q j / dist X (p j) ^ 5 * ⟪X - p j, u⟫ ^ 2) < ∑ j, weight p q X j := by
  have away := (mem_iff.mp h.1).1
  have mass := ((Offplane.crest_iff A.f.unit A.f.level h.2.1 away).mp h.2.2).1
  have down := h.2.2 u tangent (fun he => by norm_num [he] at large)
  rw [Offplane.hessian_self away] at down
  have lo := mul_le_mul_of_nonpos_left large mass.le
  rw [mul_one] at lo
  exact (sub_neg.mp down).trans_le lo

/-- A tangent vector with unit horizontal component and arbitrary projection
on the displacement from the midpoint. This uses the strict side hypothesis. -/
theorem direction (up : X ∈ side p i e) (t : ℝ) :
    ∃ u : Space, ⟪v, u⟫ = 0 ∧ 1 ≤ ‖u‖ ^ 2 ∧
      ⟪X - p i, u⟫ = t - A.L ∧ ⟪X - p l, u⟫ = t + A.L := by
  let d := (t - A.offset X) / A.height X
  let u := A.w + d • A.u
  have ort : ⟪A.w, A.u⟫ = 0 := (real_inner_comm _ _).trans A.orth
  have hw : ⟪A.w, u⟫ = 1 := by
    simp [u, inner_add_right, real_inner_smul_right, A.unit, ort]
  have hx : ⟪X - A.o, u⟫ = t := by
    rw [show u = _ from rfl, inner_add_right, real_inner_smul_right]
    change A.offset X + d * A.height X = t
    rw [show d = _ from rfl, div_mul_cancel₀ _ ((A.mem_side X).mp up).ne']
    ring
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simp only [u, inner_add_right, A.tangent, real_inner_smul_right, A.vertical, mul_zero,
      zero_add]
  · rw [show u = _ from rfl, norm_add_sq_real, A.unit, real_inner_smul_right, ort]
    nlinarith [sq_nonneg ‖d • A.u‖]
  · rw [A.left, ← sub_sub, inner_sub_left, hx, real_inner_smul_left, hw, mul_one]
  rw [A.right, sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left, hx, real_inner_smul_left,
    hw, mul_one]

/-- Discarding nonnegative contributions leaves the required inequality
for every projection on the marked displacements. -/
theorem tilted (same : q l = q i) (pos : ∀ j ∈ rest i l, 0 ≤ q j)
    (up : X ∈ side p i e) (h : Maximum p q v b X) (t : ℝ) :
    3 * (q i / dist X (p i) ^ 5 * (t - A.L) ^ 2 +
      q i / dist X (p l) ^ 5 * (t + A.L) ^ 2) < ∑ j, weight p q X j := by
  obtain ⟨u, tangent, large, left, right⟩ := direction A up t
  have low := floor A h u tangent large
  rw [RidgeAxisFrame.split A.f, left, right, same] at low
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by norm_num)) low
  exact sum_nonneg fun j hj => mul_nonneg
    (div_nonneg (pos j hj) (pow_nonneg dist_nonneg _)) (sq_nonneg _)

/-- The actual nondegenerate maximum lies on the perpendicular bisector. -/
theorem center (same : q l = q i) (neg : q i ≤ 0) (pos : ∀ j ∈ rest i l, 0 ≤ q j)
    (sites : ∀ j ∈ rest i l, dist (p j) (p i) = dist (p j) (p l))
    (up : X ∈ side p i e) (h : Maximum p q v b X) : A.axis (A.height X) = X := by
  have away := (mem_iff.mp h.1).1
  exact A.on_axis h.2.1 (RidgeAxisBalance.centered (dist_pos.mpr (away i))
    (dist_pos.mpr (away l)) neg (A.dist_diff X) (balance A same sites h.1)
    (tilted A same pos up h))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisCenter
