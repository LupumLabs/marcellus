import Navier.CyclicTail.FiveSectorOrbit
import Navier.CyclicTail.Parity

/-! Signed cyclic transport of reflection columns. -/

namespace Navier.CyclicTail.Lattice.Five

open SquareSymmetry

set_option autoImplicit false

def turn (r : Fin 3) (σ : Sector) : Sector := fun i => σ (i - r)

@[simp] theorem turn_zero (σ : Sector) : turn 0 σ = σ := by
  funext i
  simp [turn]

@[simp] theorem rotate_zero (u : Key) : rotate 0 u = u := by
  refine Prod.ext (funext fun i => ?_) (add_zero u.2)
  simp [rotate, moved, mode, sign]

theorem turn_add (r s : Fin 3) (σ : Sector) : turn r (turn s σ) = turn (s + r) σ := by
  funext i
  simp [turn, sub_sub, add_comm s r]

theorem rotate_add (r s : Fin 3) (u : Key) : rotate r (rotate s u) = rotate (s + r) u := by
  refine Prod.ext (funext fun i => ?_) (add_assoc u.2 s r)
  simp [rotate, moved, mode, sign, sub_sub, add_comm s r]

private theorem turn_coord (r : Fin 3) (σ : Sector) (i : Fin 3) :
    turn r σ (i + r) = σ i := by simp [turn]

private theorem rotate_apply (r : Fin 3) (u : Key) (i : Fin 3) :
    (rotate r u).1 (i + r) = u.1 i := by simp [rotate, moved, mode_coord, sign]

theorem rotate_mult (r : Fin 3) (u : Key) : mult (rotate r u).1 = mult u.1 := by
  unfold mult
  rw [← Equiv.prod_comp (Equiv.addRight r)]
  simp only [Equiv.coe_addRight, rotate_apply]

theorem rotate_checker (r : Fin 3) (u : Key) : color (rotate r u).1 = color u.1 := by
  unfold color
  rw [← Equiv.sum_comp (Equiv.addRight r)]
  simp only [Equiv.coe_addRight, rotate_apply]

theorem turn_valid (r : Fin 3) {σ : Sector} {u : Key} (hu : valid σ u) :
    valid (turn r σ) (rotate r u) :=
  rotate_valid r (turn_coord r σ) hu

theorem char_sq (σ e : Sector) : char σ e * char σ e = 1 := by
  unfold char
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases σ i <;> cases e i <;>
    first | exact one_mul (1 : ℝ) | exact (neg_mul_neg (1 : ℝ) 1).trans (one_mul _)

def turnPerm (r : Fin 3) : Equiv.Perm Sector where
  toFun := turn r
  invFun := turn (-r)
  left_inv σ := by rw [turn_add, add_neg_cancel, turn_zero]
  right_inv σ := by rw [turn_add, neg_add_cancel, turn_zero]

private theorem amp_turn (r : Fin 3) (σ f : Sector) (u : Key) :
    amp (turn r σ) (turn r f) (rotate r u) = amp σ f u := by
  have hc : char (turn r σ) (turn r f) = char σ f := by
    unfold char
    rw [← Equiv.prod_comp (Equiv.addRight r)]
    simp only [Equiv.coe_addRight, turn_coord]
  have hp : phase (turn r f) (rotate r u).1 = phase f u.1 := by
    unfold phase
    rw [← Equiv.sum_comp (Equiv.addRight r)]
    simp only [Equiv.coe_addRight, rotate_apply, mask, turn_coord, add_right_comm _ r 1]
  rw [amp, amp, hc, twist, twist, hp, show (rotate r u).2 = u.2 + r from rfl, turn_coord]

private theorem reflect_turn (r : Fin 3) (f : Sector) (u : Key) :
    reflect (turn r f) (rotate r u) = rotate r (reflect f u) := by
  refine Prod.ext (funext fun i => ?_) (by simp [reflect, rotate, moved])
  simp [reflect_coord, turn, rotate, moved, mode, sign]

private theorem rotate_reflect (r : Fin 3) (e : Sector) (u : Key) :
    rotate r (reflect e u) = moved r e u := by
  refine Prod.ext (funext fun i => ?_) (by simp [rotate, reflect, moved])
  simp [rotate, reflect, moved, mode, sign]

theorem carried_smul (r : Fin 3) (e : Sector) {x y : Lattice}
    (a : ℝ) (h : carried r e x y) : carried r e (a • x) (a • y) := by
  intro k
  simp only [lp.coeFn_smul, Pi.smul_apply, h k, map_smul]
  exact smul_comm _ _ _

private theorem carried_term (r : Fin 3) (e σ f : Sector) (u : Key) :
    carried r e (amp σ f u • impulse (reflect f u))
      (char σ e • amp (turn r σ) (turn r (translate e f)) (rotate r u) •
        impulse (reflect (turn r (translate e f)) (rotate r u))) := by
  have hs : char σ e * amp σ (translate e f) u = amp σ f u * twist e (reflect f u) := by
    rw [amp_translate, twist_reflect, amp, ← mul_assoc, ← mul_assoc, char_sq, one_mul, mul_comm]
  rw [smul_smul, amp_turn, hs, reflect_turn, reflect_translate, rotate_reflect, mul_smul]
  exact carried_smul r e _ (carried_impulse r e _)

/-- Reindex the reflected impulses by translating the signs before rotating them. -/
theorem carried_column (r : Fin 3) (e σ : Sector) (u : Key) :
    carried r e (column σ u) (char σ e • column (turn r σ) (rotate r u)) := by
  rw [column, column, rotate_mult, smul_comm (char σ e)]
  apply carried_smul
  rw [← Equiv.sum_comp ((translate e).trans (turnPerm r))
    (fun f => amp (turn r σ) f (rotate r u) • impulse (reflect f (rotate r u))),
    Finset.smul_sum]
  intro k
  simp only [lp.coeFn_sum, Finset.sum_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun f _ => carried_term r e σ f u k

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.rotate_checker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.rotate_checker

/-- info: 'Navier.CyclicTail.Lattice.Five.turn_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.turn_valid

/-- info: 'Navier.CyclicTail.Lattice.Five.carried_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.carried_column
