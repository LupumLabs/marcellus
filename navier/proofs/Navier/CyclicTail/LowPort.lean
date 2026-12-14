import Navier.CyclicTail.CubeProjection
import Navier.CyclicTail.SymmetricStencil

/-! The two axial impulses and their primal and adjoint images stay in cube three. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

def portSite (s : Bool) : Wave := ![0, sign s * 3, 0]

def portVec : Vec := EuclideanSpace.single 2 1

def port (s : Bool) : Lattice := lp.single 2 (portSite s) portVec

private theorem small (s : Bool) : ¬ ∃ i, 3 < (portSite s i).natAbs := by
  cases s <;> decide

private theorem crossing (s : Bool) (j : Fin 3) (t : Bool) :
    (∃ i, 3 < (neighbor (portSite s) j t i).natAbs) → j = 1 :=
  (by decide : ∀ (s : Bool) (j : Fin 3) (t : Bool),
    (∃ i, 3 < (neighbor (portSite s) j t i).natAbs) → j = 1) s j t

-- On the shift axis the transport vanishes and Leray removes the input's axial component.
private theorem axial_block {k : Wave} (h₀ : k 0 = 0) (h₂ : k 2 = 0) (t : Bool) (v : Vec) :
    block k 1 t v = 0 := by
  let l := neighbor k 1 t
  have hl₀ : l 0 = 0 := h₀
  have hl₂ : l 2 = 0 := h₂
  dsimp only [block]
  split
  · rename_i ht
    have hl : (l 1 : ℝ) ≠ 0 := by
      have hw : 9 ≤ weight l := tail_weight ht.2
      simp only [weight, Fin.sum_univ_three, hl₀, hl₂] at hw
      intro hz
      have h₁ : l 1 = 0 := by exact_mod_cast hz
      norm_num [h₁] at hw
    have h := project_transverse l v
    simp only [transverse, Fin.sum_univ_three, hl₀, hl₂, Int.cast_zero, zero_mul, zero_add,
      add_zero] at h
    have hz : project (neighbor k 1 t) v 1 = 0 := (mul_eq_zero.mp h).resolve_left hl
    rw [hz, show (1 : Fin 3) + 1 = 2 from rfl, h₂]
    simp [project]
  · rfl

theorem port_support (s : Bool) : exterior 3 (port s) = 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  split
  · rename_i hk
    exact lp.single_apply_ne _ _ _ (show k ≠ portSite s from fun he => small s (he ▸ hk))
  · rfl

private theorem action_at (x : Lattice) (k : Wave) :
    operator x k = x k + ∑ j, ∑ t, block k j t (x (neighbor k j t)) :=
  realization.action x k

theorem source_support (s : Bool) : exterior 3 (operator (port s)) = 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  split
  · rename_i hk
    have hne : k ≠ portSite s := fun he => small s (he ▸ hk)
    rw [action_at, port, lp.single_apply_ne _ _ _ hne, zero_add]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h : neighbor k j t = portSite s
    · have he : k = neighbor (portSite s) j (!t) := by rw [← h, neighbor_reverse]
      have hj := crossing s j (!t) (he ▸ hk)
      subst j
      rw [he]
      exact axial_block rfl rfl _ _
    · rw [lp.single_apply_ne _ _ _ h]
      simp [block, project]
  · rfl

theorem readout_support (s : Bool) : exterior 3 (adjoint operator (port s)) = 0 := by
  apply ext_inner_right ℝ
  intro x
  rw [exterior_inner, adjoint_inner_left, port, lp.inner_single_left, action_at,
    exterior_apply, if_neg (small s), zero_add, inner_zero_left]
  have hz : ∑ j, ∑ t, block (portSite s) j t (exterior 3 x (neighbor (portSite s) j t)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    rw [exterior_apply]
    split
    · rename_i hk
      have hj := crossing s j t hk
      subst j
      exact axial_block rfl rfl _ _
    · simp [block, project]
  rw [hz, inner_zero_right]

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.port_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.port_support

/-- info: 'Navier.CyclicTail.Lattice.source_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.source_support

/-- info: 'Navier.CyclicTail.Lattice.readout_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.readout_support
