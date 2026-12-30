import Max.Hypotheses.PolyMax.Packing.Shells.Signs
import Max.Hypotheses.PolyMax.Angular

/-! # From physical doubling to a bound for cube maxima

Three doublings control the whole cube of half-side r/4, starting
with the half ball for the cube of half-side r/8. The factor 15 from
the Harnack comparison is absorbed in the exponential bound.
-/

namespace Max.Hypotheses.PolyMax.Packing.Shells

open Electrostatics Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {r W : ℝ}

private theorem double (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i))
    (small : ∀ y, dist x y ≤ r → |component p q v y| ≤ W) :
    ∀ y, dist x y ≤ 2*r → |component p q v y| ≤ ((2:ℝ)^132)^n * W := by
  have h := Angular.component_bound (q := q) (b := v) (W := W) hr far (by
    intro z hz
    rw [real_inner_comm]
    exact small z (by rw [dist_comm]; exact (mem_ball.mp hz).le))
  intro y hy
  rw [component, real_inner_comm]
  simpa only [Fintype.card_fin] using h y (mem_closedBall.mpr (by rwa [dist_comm]))

private theorem absorb [NeZero n] (hw : 0 ≤ W) :
    ((2:ℝ)^132)^n * (((2:ℝ)^132)^n * (((2:ℝ)^132)^n * (15*W))) ≤
      2^(400*n) * W := by
  calc
    _ = (((2:ℝ)^132)^n)^3 * 15 * W := by ring
    _ ≤ (((2:ℝ)^132)^n)^3 * 2^4 * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) hw
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      have hn := Nat.pos_of_ne_zero (NeZero.ne n)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hw

theorem growth [NeZero n] (v : Space) (eq : Equilibrium p q x) (hr : 0 < r)
    (far : ∀ i, 2*r ≤ dist x (p i)) :
    peak p q v x (r/4) ≤ 2^(400*n) * peak p q v x (r/8) := by
  have init : ∀ y, dist x y ≤ r/16 → |component p q v y| ≤ 15 * peak p q v x (r/8) := by
    intro y hy
    exact inner_bound v eq (by positivity) (fun i => by linarith [far i]) (by linarith)
  have a := double (by positivity) (fun i => by linarith [far i]) init
  have b := double (by positivity) (fun i => by linarith [far i]) a
  have d := double (by positivity) (fun i => by linarith [far i]) b
  obtain ⟨y, hy, e⟩ := (maximum (x := x) (p := p) q v (by positivity : 0 < r/4)
    (fun i => by linarith [far i])).2
  have nn := (maximum (x := x) (p := p) q v (by positivity : 0 < r/8)
    (fun i => by linarith [far i])).1 x (center x (by positivity))
  rw [component, eq.2, inner_zero_left] at nn
  rw [← e]
  exact (le_abs_self _).trans ((d y (by linarith [cube_radius hy.1])).trans (absorb nn))

end
end Max.Hypotheses.PolyMax.Packing.Shells
