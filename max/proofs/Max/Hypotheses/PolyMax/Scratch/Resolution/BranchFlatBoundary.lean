import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatNormal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatIdeal

/-! # A quadratic barrier at roots with small full derivative

The pole gap and slope may vary arbitrarily between centres. At each
flat root with controlled quadratic model, no small-field point lies
on the selected sphere. This traps the full connected component there.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatBoundary

open Electrostatics Conditioned SplitScale BranchSpectrum Component
open BranchFlatMoment BranchFlatCost BranchFlatIdeal BranchFlatNormal Set

set_option autoImplicit false
noncomputable section

variable {n d m W j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y : Space}

/-- Coordinates of an observation relative to the rescaled ball. -/
def localPoint (p : Fin n → Space) (x : Space) (d : ℕ) (y : Space) :=
  (reach p x d)⁻¹ • (y-x)

theorem undo (off : ∀ i, x ≠ p i) (d : ℕ) (y : Space) :
    x + reach p x d • localPoint p x d y = y := by
  rw [localPoint,smul_inv_smul₀ (reach_pos off d).ne',add_sub_cancel]

theorem size (off : ∀ i, x ≠ p i) (d : ℕ) (y : Space) :
    ‖localPoint p x d y‖ = dist x y / reach p x d := by
  rw [localPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (reach_pos off d)),
    ← dist_eq_norm,dist_comm,inv_mul_eq_div]

private theorem scalar {g s r a : ℝ} (gp : 0 < g) (sp : 0 < s)
    (eq : r = g / (2:ℝ)^(d+18)) (low : (2:ℝ)^level d * a ≤ s*r/8) :
    g / (s*r^2) * a ≤ 1 / (2:ℝ)^(d+18) := by
  rw [level,mul_comm 2 (d+18),pow_mul,eq] at low
  rw [eq]
  field_simp at low ⊢
  linarith only [low,mul_pos sp gp]

theorem small_radius (d : ℕ) : (2:ℝ)^d * (65543 / (2:ℝ)^(d+18)) < 1 := by
  rw [pow_add,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [show (0:ℝ) < 2^d by positivity]

theorem boundary (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+m))) (control : Control (leading p q x) m W)
    (fine : 2*level (W+m)+24 ≤ 2^j) (edge : dist x y = reach p x (W+m)) :
    y ∉ smallField p q (tau j) := by
  intro small
  let d := W+m
  have le : d ≤ level d := by unfold level; omega
  have f := BranchTrap.edge_field live root.1 le fine edge small
  rw [edge] at f
  have bd : factor p q x d * ‖field p q y‖ ≤ 1 / (2:ℝ)^(d+18) :=
    scalar (gap_pos root.1) (slope_pos live root.1) (radius p x d) f
  let w := localPoint p x d y
  have unit : ‖w‖ = 1 := by
    rw [show w = localPoint p x d y from rfl,size root.1,edge]
    exact div_self (reach_pos root.1 d).ne'
  let v : Unit → Space := fun _ => w
  have box : UnitBox v := fun _ k => BranchFlatKernel.coordinate unit.le k
  refine (small_radius d).not_ge (sphere control unit ?_)
  intro k
  have h := (comparison box live root flat k).point box ()
  change |factor p q x d * field p q (x + reach p x d • localPoint p x d y) k -
    leading p q x w k| ≤ 65542 / (2:ℝ)^(d+18) at h
  rw [undo root.1] at h
  have coord : |field p q y k| ≤ ‖field p q y‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  have fp := BranchFlatNormal.positive live root.1 d
  have cmp := (mul_le_mul_of_nonneg_left coord fp.le).trans bd
  rw [← abs_of_pos (BranchFlatNormal.positive live root.1 d),← abs_mul] at cmp
  have t := abs_sub_abs_le_abs_sub (leading p q x w k) (factor p q x d * field p q y k)
  rw [abs_sub_comm] at t
  exact ((sub_le_iff_le_add.mp t).trans (add_le_add h cmp)).trans_eq (by ring)

theorem trapped (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+m))) (control : Control (leading p q x) m W)
    (fine : 2*level (W+m)+24 ≤ 2^j) (hy : y ∈ connectedComponentIn (smallField p q (tau j)) x) :
    dist x y < reach p x (W+m) := by
  by_contra! far
  have cont : Continuous (fun z => dist x z) := continuous_const.dist continuous_id
  have hx := mem_connectedComponentIn (core_small (j := j) live (root_core live root))
  obtain ⟨z,hz,hit⟩ := isPreconnected_connectedComponentIn.intermediate_value hx hy
    cont.continuousOn (show reach p x (W+m) ∈ Icc (dist x x) (dist x y) from
      ⟨by rw [dist_self]; exact (reach_pos root.1 _).le,far⟩)
  exact boundary live root flat control fine hit (connectedComponentIn_subset _ _ hz)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatBoundary
