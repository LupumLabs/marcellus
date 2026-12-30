import Max.Hypotheses.PolyMax.Annulus.Duo.Core

/-! # The equilibrium near the zero of the two strong sources

Recover the displacement from the weaker strong site. At every point
outside the weak balls the recovered displacement nearly balances the
stronger source, so its derivative is close to a multiple of the identity.
The multiple has the size of the ratio of the cubic weights, which stays
below one when the second charge is at most half the first. The recovery
itself then contracts.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Electrostatics Finset Metric Conditioned.WeakSite Sheet Filter Topology
open Dominant (step)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ} {x : Space}

variable (h : Duo p q a b M)

include h

/-- The recovered displacement and the stronger source nearly cancel. -/
theorem balanced_step (out : Outer p a b M x) (xa : x ≠ p a) :
    target p q b x ≠ 0 ∧ Balanced (q a) (q b) (x - p a) (step p q b x) (1/M^41) := by
  obtain ⟨ne, bal⟩ := h.wide.poised_step out xa
  exact ⟨ne, h.upper, bal.active, bal.left, bal.right, bal.nonneg, bal.small, bal.cancel⟩

/-- The derivative of the recovered displacement, with a rate below one. -/
theorem step_deriv (out : Outer p a b M x) (xa : x ≠ p a) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q b) D x ∧ ∀ w, ‖D w‖ ≤ 7/8 * ‖w‖ := by
  obtain ⟨-, bal⟩ := h.balanced_step out xa
  obtain ⟨D, d, twist⟩ := h.wide.step_twist out xa
  refine ⟨D, d, fun w => ?_⟩
  let s := step p q b x
  let κ := q a * ‖s‖^3 / (q b * ‖x - p a‖^3)
  have ps : 0 < ‖s‖ := norm_pos_iff.mpr bal.right
  have pu : 0 < ‖x - p a‖ := norm_pos_iff.mpr bal.left
  have qb := abs_pos.mpr h.active
  have pB : 0 < |q b| / ‖s‖^3 := by positivity
  have slopes : |q a| / ‖x - p a‖^3 ≤ 3/4 * (|q b| / ‖s‖^3) := bal.slopes
  have e41 : 1/M^41 ≤ (1/256 : ℝ) := h.inv_pow_le (by norm_num) (by norm_num)
  have e38 : 1/M^38 ≤ (1/256 : ℝ) := h.inv_pow_le (by norm_num) (by norm_num)
  have err : 12/M^41 + 4/M^38 ≤ 1/16 := by
    rw [show 12/M^41 = 12 * (1/M^41) by ring, show 4/M^38 = 4 * (1/M^38) by ring]
    linarith only [e41, e38]
  have nw := norm_nonneg w
  have b₁ : |q b| / ‖s‖^3 * ‖D w + κ • w‖ ≤ |q b| / ‖s‖^3 * (3/64 * ‖w‖) := by
    apply (twist w).trans
    calc
      _ ≤ 1/16 * (3/4 * (|q b| / ‖s‖^3)) * ‖w‖ := by gcongr
      _ = _ := by ring
  have b₂ : ‖D w + κ • w‖ ≤ 3/64 * ‖w‖ := le_of_mul_le_mul_left b₁ pB
  have b₃ : ‖κ • w‖ ≤ 3/4 * ‖w‖ := by
    have size : |κ| = |q a| / ‖x - p a‖^3 / (|q b| / ‖s‖^3) := by
      simp only [κ]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos ps 3), abs_of_pos (pow_pos pu 3)]
      field_simp
    rw [norm_smul, Real.norm_eq_abs, size]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pB).mpr slopes) nw
  calc
    ‖D w‖ = ‖(D w + κ • w) - κ • w‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖D w + κ • w‖ + ‖κ • w‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [b₂, b₃, nw]

/-- Every point of the ball of half the separation scale around the selected
zero is at least that far from each weak site. -/
theorem ball_outer (hx : x ∈ closedBall (saddle p q a b) (1/(2*M))) : Outer p a b M x :=
  (h.peer _).ball_outer hx

theorem ball_left (hx : x ∈ closedBall (saddle p q a b) (1/(2*M))) : x ≠ p a :=
  (h.peer _).ball_left hx

/-- Recovery from the weaker strong site contracts on the whole ball. -/
theorem contracting :
    Contracting p q b (closedBall (saddle p q a b) (1/(2*M))) (7/8) where
  active := h.active
  nonneg := by norm_num
  rate := by norm_num
  convex := convex_closedBall _ _
  closed := isClosed_closedBall
  off := fun x hx j jb => by
    have hm := h.pos
    by_cases ja : j = a
    · exact ja ▸ h.ball_left hx
    exact dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_outer hx j ja jb))
  target_ne := fun x hx => (h.balanced_step (h.ball_outer hx) (h.ball_left hx)).1
  deriv := fun x hx => h.step_deriv (h.ball_outer hx) (h.ball_left hx)

/-- At the selected zero the recovered displacement is almost the true one. -/
theorem center_step :
    ‖step p q b (saddle p q a b) - (saddle p q a b - p b)‖ ≤ 1/M^37 :=
  (h.peer _).center_step

theorem inside : Set.MapsTo (fun z => p b + step p q b z)
    (closedBall (saddle p q a b) (1/(2*M))) (closedBall (saddle p q a b) (1/(2*M))) := by
  intro x hx
  have hm := h.pos
  have mem : saddle p q a b ∈ closedBall (saddle p q a b) (1/(2*M)) :=
    mem_closedBall_self (by positivity)
  have l := h.contracting.lipschitz hx mem
  have t := dist_triangle (p b + step p q b x) (p b + step p q b (saddle p q a b))
    (saddle p q a b)
  have c : dist (p b + step p q b (saddle p q a b)) (saddle p q a b) ≤ 1/M^37 := by
    rw [dist_eq_norm, show p b + step p q b (saddle p q a b) - saddle p q a b =
      step p q b (saddle p q a b) - (saddle p q a b - p b) by abel]
    exact h.center_step
  have g : 1/M^37 ≤ 1/8 * (1/(2*M)) := by
    have := h.pow_gain (j := 1) (k := 36) (m := 37) rfl (c := 16) (by norm_num)
    rw [pow_one, show (16:ℝ) / M^37 = 16 * (1/M^37) by ring] at this
    rw [show 1/8 * (1/(2*M)) = 1/16 * (1/M) by field_simp; ring]
    linarith only [this]
  have r := mem_closedBall.mp hx
  refine mem_closedBall.mpr ?_
  change dist (p b + step p q b x) (saddle p q a b) ≤ 1/(2*M)
  linarith only [l, t, c, g, r]

/-- Exactly one equilibrium in the ball around the selected zero. It is regular
and far closer to the zero than the radius of the ball. -/
theorem saddle_unique : ∃ z, dist z (saddle p q a b) ≤ 1/M^37 ∧ Nondegenerate p q z ∧
    ∀ y ∈ closedBall (saddle p q a b) (1/(2*M)), Equilibrium p q y → y = z := by
  have hm := h.pos
  obtain ⟨z, hz, root, only⟩ := h.contracting.unique h.inside
    ⟨saddle p q a b, mem_closedBall_self (by positivity)⟩
  exact ⟨z, h.outer_near root (h.ball_outer hz), h.contracting.regular hz root, only⟩

end
end Max.Hypotheses.PolyMax.Annulus.Duo
