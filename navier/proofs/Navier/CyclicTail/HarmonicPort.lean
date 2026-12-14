import Navier.CyclicTail.LowPort
import Navier.CyclicTail.Harmonic

/-! The extra harmonic sends an axial impulse to two sites with opposite signs.
Pairing on the way back replaces the input weight 9 by m² + 9. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def satellite (m : ℕ) (s t : Bool) : Lattice :=
  lp.single 2 (jumpInput m t (portSite s)) portVec

private theorem port_tail (s : Bool) : tail (portSite s) := by cases s <;> decide

private theorem satellite_tail (m : ℕ) (s t : Bool) : tail (jumpInput m t (portSite s)) := by
  refine ⟨1, ?_⟩
  change 2 < (sign s * 3).natAbs
  cases s <;> decide

private theorem port_project {k : Wave} (h : k 2 = 0) : project k portVec = portVec :=
  project_of_transverse (by simp [transverse, portVec, h])

private theorem outward_block (m : ℕ) (s t : Bool) (k : Wave) :
    jumpBlock m t k (port s (jumpInput m t k)) =
      ((sign t : ℝ) * (sign s : ℝ) / 3) • satellite m s (!t) k := by
  by_cases h : jumpInput m t k = portSite s
  · have he : k = jumpInput m (!t) (portSite s) := by rw [← h, jumpInput_reverse]
    have ht : tail k := he.symm ▸ satellite_tail m s (!t)
    have hk₂ : k 2 = 0 := by rw [he]; rfl
    have hk₁ : k 1 = sign s * 3 := by rw [he]; rfl
    have hp (a : ℝ) : project k (a • portVec) = a • portVec :=
      project_of_transverse (by simp [transverse, portVec, hk₂])
    have hw : weight (portSite s) = 9 := by cases s <;> decide
    dsimp only [jumpBlock]
    rw [port, h, lp.single_apply_self, if_pos ⟨ht, port_tail s⟩,
      port_project (show portSite s 2 = 0 from rfl), show portVec 0 = 0 by simp [portVec],
      mul_zero, zero_smul, add_zero, hp, smul_smul, hk₁, hw, satellite, he,
      lp.single_apply_self]
    congr 1
    push_cast
    ring
  · have hn : k ≠ jumpInput m (!t) (portSite s) := by
      intro he
      apply h
      rw [he]
      simpa using jumpInput_reverse m (!t) (portSite s)
    rw [port, lp.single_apply_ne _ _ _ h, jumpBlock_zero, satellite,
      lp.single_apply_ne _ _ _ hn, smul_zero]

theorem harmonic_port (m : ℕ) (c : ℝ) (s : Bool) :
    harmonic m c (port s) =
      (c * (sign s : ℝ) / 3) • (satellite m s false - satellite m s true) := by
  refine lp.ext (funext fun k => ?_)
  simp only [harmonic_apply, Fintype.sum_bool, outward_block, lp.coeFn_smul, lp.coeFn_sub,
    Pi.smul_apply, Pi.sub_apply, Bool.not_true, Bool.not_false]
  rw [show sign true = 1 from rfl, show sign false = -1 from rfl]
  push_cast
  module

private theorem satellite_weight (m : ℕ) (s t : Bool) :
    (weight (jumpInput m t (portSite s)) : ℝ) = (m : ℝ) ^ 2 + 9 := by
  rw [weight, Fin.sum_univ_three]
  change (((0 - sign t * (m : ℤ)) ^ 2 + (sign s * 3) ^ 2 + 0 ^ 2 : ℤ) : ℝ) = _
  cases t <;> cases s <;> norm_num [sign]

private theorem inward_pair (m : ℕ) (s t : Bool) (x : Lattice) :
    ⟪jumpBlock m t (portSite s) (x (jumpInput m t (portSite s))), portVec⟫_ℝ =
      1 / ((m : ℝ) ^ 2 + 9) * ((sign t : ℝ) * (sign s : ℝ) * 3) *
        ⟪x, satellite m s t⟫_ℝ := by
  have hz : ⟪(EuclideanSpace.single 1 1 : Vec), portVec⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [portVec]
  dsimp only [jumpBlock]
  rw [if_pos ⟨port_tail s, satellite_tail m s t⟩, satellite_weight, real_inner_smul_left,
    project_inner, port_project (show portSite s 2 = 0 from rfl), inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hz, project_inner,
    port_project (show jumpInput m t (portSite s) 2 = 0 from rfl), satellite,
    lp.inner_single_right, show portSite s 1 = sign s * 3 from rfl]
  push_cast
  ring

theorem harmonic_reciprocal (m : ℕ) (c : ℝ) (s : Bool) (x : Lattice) :
    ⟪harmonic m c x, port s⟫_ℝ =
      -(9 / ((m : ℝ) ^ 2 + 9)) * ⟪x, harmonic m c (port s)⟫_ℝ := by
  rw [harmonic_port, port, lp.inner_single_right, harmonic_apply, Fintype.sum_bool,
    real_inner_smul_left, inner_add_left, inward_pair, inward_pair,
    real_inner_smul_right, inner_sub_right, show sign true = 1 from rfl,
    show sign false = -1 from rfl]
  push_cast
  ring

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.harmonic_port' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_port

/-- info: 'Navier.CyclicTail.Lattice.harmonic_reciprocal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_reciprocal
