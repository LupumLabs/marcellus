import Max.Hypotheses.PolyMax.Annulus.Duo.Contract
import Max.Hypotheses.PolyMax.Annulus.Duo.Outer

/-! # The equilibrium near the selected zero up to equal strengths

Recover the displacement from the weaker strong site. Outside the weak
balls its derivative is close to a multiple of the identity. The multiple
is minus the ratio of the cubic weights. For two like charges alone its
size is the square root of the ratio of the weaker strength to the
stronger. That stays below one until the strengths are equal and tends to
one there, so with the weak sources present the recovery need not contract
near equal strengths. Its average with the identity does, at a rate set by
the margin.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Electrostatics Finset Metric Conditioned.WeakSite Sheet Filter Topology
open Dominant (step)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ} {x : Space}

private theorem rest (j : Fin n) (hj : j ∈ (univ.erase b).erase a) : j ≠ a ∧ j ≠ b :=
  ⟨(mem_erase.mp hj).1, (mem_erase.mp (mem_erase.mp hj).2).1⟩

namespace Wide

variable (h : Wide p q a b M)

include h

/-- The recovered displacement and the stronger source nearly cancel. -/
theorem poised_step (out : Outer p a b M x) (xa : x ≠ p a) :
    target p q b x ≠ 0 ∧ Poised (q a) (q b) (x - p a) (step p q b x) (1/M^41) := by
  have hm := h.pos
  have ma : a ∈ univ.erase b := mem_erase.mpr ⟨h.distinct, mem_univ a⟩
  have eq : target p q b x = -(source (q a) (x - p a) +
      ∑ j ∈ (univ.erase b).erase a, source (q j) (x - p j)) := by
    rw [target, ← add_sum_erase _ _ ma]
  have w := h.outer_field rest out xa
  have ua := sub_ne_zero.mpr xa
  have pos : 0 < |q a| / ‖x - p a‖^2 :=
    div_pos (abs_pos.mpr h.leading) (pow_pos (norm_pos_iff.mpr ua) 2)
  have small : 1/M^41 ≤ (1/256 : ℝ) := h.inv_pow_le (by norm_num) (by norm_num)
  have ne : target p q b x ≠ 0 := by
    rw [eq, neg_ne_zero]
    intro z
    have n := congrArg norm (eq_neg_of_add_eq_zero_left z)
    rw [norm_neg, norm_source _ ua] at n
    linarith only [n, w, mul_le_mul_of_nonneg_right small pos.le, pos]
  refine ⟨ne, h.leading, h.active, ua, step_ne h.active ne, by positivity,
    small.trans (by norm_num), ?_⟩
  rw [step, source_inverse h.active ne, eq, ← sub_eq_add_neg, sub_add_cancel_left, norm_neg]
  exact w

/-- The derivative of the recovered displacement is close to minus the ratio
of the cubic weights times the identity. The error is measured by the cubic
weight of the weaker strong source. -/
theorem step_twist (out : Outer p a b M x) (xa : x ≠ p a) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q b) D x ∧ ∀ w,
      |q b| / ‖step p q b x‖^3 *
        ‖D w + (q a * ‖step p q b x‖^3 / (q b * ‖x - p a‖^3)) • w‖ ≤
          (12/M^41 + 4/M^38) * (|q a| / ‖x - p a‖^3) * ‖w‖ := by
  have hm := h.pos
  obtain ⟨ne, bal⟩ := h.poised_step out xa
  have ma : a ∈ univ.erase b := mem_erase.mpr ⟨h.distinct, mem_univ a⟩
  have off (j) (hj : j ∈ univ.erase b) : x - p j ≠ 0 := by
    by_cases ja : j = a
    · exact ja ▸ sub_ne_zero.mpr xa
    exact sub_ne_zero.mpr (dist_pos.mp
      (lt_of_lt_of_le (by positivity) (out j ja (mem_erase.mp hj).1)))
  let L := fun j => derivative (q j) (x - p j)
  have d (j) (hj : j ∈ univ.erase b) :
      HasFDerivAt (fun z => source (q j) (z - p j)) (L j) x := by
    exact (hasFDerivAt_source (q j) (off j hj)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p j))
  have dt : HasFDerivAt (target p q b) (-∑ j ∈ univ.erase b, L j) x :=
    (HasFDerivAt.fun_sum d).neg
  obtain ⟨diff, id⟩ := step_identity h.active ne dt
  refine ⟨_, diff.hasFDerivAt, fun w => ?_⟩
  let D := fderiv ℝ (step p q b) x
  let s := step p q b x
  let κ := q a * ‖s‖^3 / (q b * ‖x - p a‖^3)
  have e : derivative (q b) s (D w) = -(derivative (q a) (x - p a) w +
      ∑ j ∈ (univ.erase b).erase a, derivative (q j) (x - p j) w) := by
    have e := id w
    rw [neg_apply, _root_.sum_apply, ← add_sum_erase _ _ ma] at e
    exact e
  have key : derivative (q b) s (D w + κ • w) =
      -(derivative (q a) (x - p a) w - derivative (q b) s (κ • w)) -
        ∑ j ∈ (univ.erase b).erase a, derivative (q j) (x - p j) w := by
    rw [map_add, e]
    abel
  have t : ‖derivative (q a) (x - p a) w - derivative (q b) s (κ • w)‖ ≤
      12 * (1/M^41) * (|q a| / ‖x - p a‖^3) * ‖w‖ := bal.transfer w
  have sl := h.outer_slope rest out xa w
  have low : |q b| / ‖s‖^3 * ‖D w + κ • w‖ ≤ ‖derivative (q b) s (D w + κ • w)‖ :=
    derivative_lower (q b) bal.right (D w + κ • w)
  change |q b| / ‖s‖^3 * ‖D w + κ • w‖ ≤ _
  apply low.trans
  rw [key]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact (add_le_add t sl).trans_eq (by ring)

end Wide

namespace Peer

variable (h : Peer p q a b M (like (q a) (q b)))

include h

/-- The recovered displacement averaged with the identity has a rate below
one by a fixed fraction of the margin. -/
theorem step_deriv (out : Outer p a b M x) (xa : x ≠ p a) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q b) D x ∧
      ∀ w, ‖w + D w‖ ≤ 2 * (1 - 1/(24*M)) * ‖w‖ := by
  have hm := h.pos
  obtain ⟨-, bal⟩ := h.poised_step out xa
  obtain ⟨D, d, twist⟩ := h.step_twist out xa
  refine ⟨D, d, fun w => ?_⟩
  let s := step p q b x
  let κ := q a * ‖s‖^3 / (q b * ‖x - p a‖^3)
  have ps : 0 < ‖s‖ := norm_pos_iff.mpr bal.right
  have qb := abs_pos.mpr h.active
  have pB : 0 < |q b| / ‖s‖^3 := by positivity
  have nw := norm_nonneg w
  have e41 : 1/M^41 ≤ 1/1024 * (1/M) := by
    have g := h.pow_gain (j := 1) (k := 40) (m := 41) rfl (c := 1024) (by norm_num)
    rw [pow_one, show (1024:ℝ) / M^41 = 1024 * (1/M^41) by ring] at g
    linarith only [g]
  have e38 : 1/M^38 ≤ 1/1024 * (1/M) := by
    have g := h.pow_gain (j := 1) (k := 37) (m := 38) rfl (c := 1024) (by norm_num)
    rw [pow_one, show (1024:ℝ) / M^38 = 1024 * (1/M^38) by ring] at g
    linarith only [g]
  have one : 1/M ≤ 1/4 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    linarith only [h.large]
  have err : 12/M^41 + 4/M^38 ≤ 1/64 * (1/M) := by
    rw [show 12/M^41 = 12 * (1/M^41) by ring, show 4/M^38 = 4 * (1/M^38) by ring]
    linarith only [e41, e38]
  have slopes : |q a| / ‖x - p a‖^3 ≤ 2 * (|q b| / ‖s‖^3) := by
    have sl : |q a| / ‖x - p a‖^3 ≤ (1 + 2 * (1/M^41)) * (|q b| / ‖s‖^3) :=
      bal.slopes h.upper
    have grow := mul_le_mul_of_nonneg_right
      (by linarith only [e41, one] : 1 + 2 * (1/M^41) ≤ 2) pB.le
    exact sl.trans grow
  have b₁ : |q b| / ‖s‖^3 * ‖D w + κ • w‖ ≤ |q b| / ‖s‖^3 * (1/32 * (1/M) * ‖w‖) := by
    apply (twist w).trans
    calc
      _ ≤ 1/64 * (1/M) * (2 * (|q b| / ‖s‖^3)) * ‖w‖ := by gcongr
      _ = _ := by ring
  have b₂ : ‖D w + κ • w‖ ≤ 1/32 * (1/M) * ‖w‖ := le_of_mul_le_mul_left b₁ pB
  have unit : 1/(3*M) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.large]
  have r : |1 - κ| ≤ 2 - 1/(3*M)/2 + 2 * (1/M^41) :=
    bal.rate h.upper (by positivity) unit h.margin
  rw [show 1/(3*M)/2 = 1/6 * (1/M) by field_simp; ring] at r
  have r' := mul_le_mul_of_nonneg_right r nw
  have e41w := mul_le_mul_of_nonneg_right e41 nw
  have pmw : 0 ≤ 1/M * ‖w‖ := by positivity
  rw [show w + D w = (1 - κ) • w + (D w + κ • w) by module,
    show 2 * (1 - 1/(24*M)) = 2 - 1/12 * (1/M) by field_simp; ring]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  linarith only [r', b₂, e41w, pmw]

/-- Every point of the ball of half the separation scale around the selected
zero is at least that far from each weak site. -/
theorem ball_outer (hx : x ∈ closedBall (saddle p q a b) (1/(2*M))) : Outer p a b M x := by
  intro j ja jb
  have hm := h.pos
  have c : 1/M ≤ dist (p j) (saddle p q a b) := h.clear j ja jb
  have t := dist_triangle (p j) x (saddle p q a b)
  rw [dist_comm (p j) x] at t
  have e : 1/M = 1/(2*M) + 1/(2*M) := by
    field_simp
    ring
  linarith only [c, t, mem_closedBall.mp hx, e]

theorem ball_left (hx : x ∈ closedBall (saddle p q a b) (1/(2*M))) : x ≠ p a := by
  have hm := h.pos
  have z : 2/M ≤ dist (saddle p q a b) (p a) := h.zero_left
  have t := dist_triangle (saddle p q a b) x (p a)
  have r := mem_closedBall.mp hx
  rw [dist_comm] at r
  have e : 2/M = 1/(2*M) + 3/(2*M) := by
    field_simp
    ring
  have far : 3/(2*M) ≤ dist x (p a) := by linarith only [z, t, r, e]
  exact dist_pos.mp (lt_of_lt_of_le (by positivity) far)

/-- Recovery from the weaker strong site, averaged with the identity,
contracts on the whole ball. -/
theorem damped :
    Damped p q b (closedBall (saddle p q a b) (1/(2*M))) (1 - 1/(24*M)) where
  active := h.active
  nonneg := by
    have hm := h.pos
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [h.large]
  rate := by
    have hm := h.pos
    have : 0 < 1/(24*M) := by positivity
    linarith only [this]
  convex := convex_closedBall _ _
  closed := isClosed_closedBall
  off := fun x hx j jb => by
    have hm := h.pos
    by_cases ja : j = a
    · exact ja ▸ h.ball_left hx
    exact dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_outer hx j ja jb))
  target_ne := fun x hx => (h.poised_step (h.ball_outer hx) (h.ball_left hx)).1
  deriv := fun x hx => h.step_deriv (h.ball_outer hx) (h.ball_left hx)

/-- At the selected zero the recovered displacement is almost the true one. -/
theorem center_step :
    ‖step p q b (saddle p q a b) - (saddle p q a b - p b)‖ ≤ 1/M^37 := by
  have hm := h.pos
  let c := saddle p q a b
  have mem : c ∈ closedBall c (1/(2*M)) := mem_closedBall_self (by positivity)
  obtain ⟨-, bal⟩ := h.poised_step (h.ball_outer mem) (h.ball_left mem)
  let s := step p q b c
  let τ := ratio (q a) (q b) / (ratio (q a) (q b) + polarity (like (q a) (q b)))
  have pτ : 0 < τ := by linarith only [h.fraction]
  have ua : c - p a = τ • (p b - p a) := zero_sub_left _
  have e₁ : (c - p a) - τ • ((c - p a) - s) = τ • (s - (c - p b)) := by
    calc
      _ = τ • (s - (c - p b)) + ((c - p a) - τ • (p b - p a)) := by module
      _ = _ := by rw [sub_eq_zero.mpr ua, add_zero]
  have near : ‖(c - p a) - τ • ((c - p a) - s)‖ ≤
      7/2 * (1/M^41 / (1/(3*M))) * ‖c - p a‖ :=
    bal.near h.upper (by positivity) h.fine h.margin
  rw [e₁, ua, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos pτ] at near
  have d : ‖p b - p a‖ ≤ M := by
    rw [← dist_eq_norm]
    exact h.diam b a
  have cancel : ‖s - (c - p b)‖ ≤ 7/2 * (1/M^41 / (1/(3*M))) * ‖p b - p a‖ :=
    le_of_mul_le_mul_left (near.trans_eq (by ring)) pτ
  apply cancel.trans
  calc
    _ ≤ 7/2 * (1/M^41 / (1/(3*M))) * M := by gcongr
    _ = 21/2 / M^39 := by field_simp; ring
    _ ≤ _ := h.pow_gain (k := 2) rfl (by norm_num)

theorem inside : Set.MapsTo (damp p q b)
    (closedBall (saddle p q a b) (1/(2*M))) (closedBall (saddle p q a b) (1/(2*M))) := by
  intro x hx
  have hm := h.pos
  have mem : saddle p q a b ∈ closedBall (saddle p q a b) (1/(2*M)) :=
    mem_closedBall_self (by positivity)
  have l := h.damped.lipschitz hx mem
  have t := dist_triangle (damp p q b x) (damp p q b (saddle p q a b)) (saddle p q a b)
  have c : dist (damp p q b (saddle p q a b)) (saddle p q a b) ≤ 1/2 * (1/M^37) := by
    rw [dist_eq_norm, show damp p q b (saddle p q a b) - saddle p q a b =
      (1/2 : ℝ) • (step p q b (saddle p q a b) - (saddle p q a b - p b)) by rw [damp]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left h.center_step (by norm_num)
  have g : 1/2 * (1/M^37) ≤ 1/(24*M) * (1/(2*M)) := by
    have := h.pow_gain (j := 2) (k := 35) (m := 37) rfl (c := 24) (by norm_num)
    rw [show (24:ℝ) / M^37 = 24 * (1/M^37) by ring] at this
    rw [show 1/(24*M) * (1/(2*M)) = 1/48 * (1/M^2) by field_simp; ring]
    linarith only [this]
  have r := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) h.damped.nonneg
  refine mem_closedBall.mpr ?_
  linarith only [l, r, t, c, g]

/-- Exactly one equilibrium in the ball around the selected zero. It is regular
and far closer to the zero than the radius of the ball. -/
theorem saddle_unique : ∃ z, dist z (saddle p q a b) ≤ 1/M^35 ∧ Nondegenerate p q z ∧
    ∀ y ∈ closedBall (saddle p q a b) (1/(2*M)), Equilibrium p q y → y = z := by
  have hm := h.pos
  obtain ⟨z, hz, root, only⟩ := h.damped.unique h.inside
    ⟨saddle p q a b, mem_closedBall_self (by positivity)⟩
  exact ⟨z, h.outer_near root (h.ball_outer hz), h.damped.regular hz root, only⟩

end Peer

end
end Max.Hypotheses.PolyMax.Annulus.Duo
