import Mhd.Hall.HallFrozenStencil
import Mhd.Hall.HallMidpointBranchWitness

/-!
# Rejection of the two-root native Hall witness

Changing the constant subtracted from the initial total field cannot certify
a step whose two exact endpoints give opposite helicity increments.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple)
open NativeHallGuide

/-- Global midpoint uniqueness also gives global uniqueness in total endpoint
coordinates, without a restriction on the endpoint's curl sector. -/
theorem FrozenSolution.endpoint_unique {Site : Type*} [Fintype Site]
    {grid : Grid Site} {k : Site → ℝ} {guide : Triple}
    {h r q : ℝ} {x₀ c m : Density Site}
    (S : FrozenSolution grid k guide h x₀ c r q m) {x : Density Site}
    (hx : faradayResidual grid k h (x₀ + constant guide) x = 0) :
    x = (2 : ℝ) • m - x₀ + constant guide := by
  let v := x - constant guide
  have hv : v + constant guide = x := sub_add_cancel _ _
  have hr := faradayResidual_eq_two_smul grid k guide h x₀ v
  rw [hv, hx] at hr
  have hm := S.unique (midpoint x₀ v)
    ((smul_eq_zero.mp hr.symm).resolve_left (by norm_num))
  rw [← hm, NativeHallGuide.midpoint]
  unfold v
  module

end Mhd.HallMidpoint

namespace Mhd.HallMidpointBranchWitness

open HallAdjoint (Triple)
open HallMidpoint
open NativeHallGuide

/-- No choice of constant guide, candidate center, radius or factor can give
the frozen solution conclusions at the ambiguous step. -/
theorem no_frozen_solution (g : Triple) (c m : Density Site) (r q : ℝ) :
    ¬ FrozenSolution grid coefficient g 2 (start - constant g) c r q m := by
  intro S
  have he (s : Bool) : faradayResidual grid coefficient 2
      (start - constant g + constant g) (endpoint s) = 0 := by
    rw [sub_add_cancel, faradayResidual, same_start_opposite_helicity.1 s, rate,
      neg_smul, smul_neg, sub_self]
  exact same_start_opposite_helicity.2.2.1
    ((S.endpoint_unique (he true)).trans (S.endpoint_unique (he false)).symm)

/-- Every valid coefficient majorant fails the strict initial-ball test,
including after an arbitrary change of constant guide. -/
theorem frozen_factor_ge_one (g : Triple) {K : ℝ} (hk : ∀ p, |coefficient p| ≤ K) :
    1 ≤ frozenFactor grid K 2 (start - constant g) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hk (0, 0, 0))
  by_contra! hlt
  obtain ⟨b, _, hb⟩ := frozen_stencil_branch grid coefficient g hK hk 2
    (start - constant g) hlt
  exact no_frozen_solution g _ _ _ _ (hb 2 le_rfl).1

/-- The sharp coefficient bound of two is already too large. -/
theorem frozen_factor_two_ge_one (g : Triple) :
    1 ≤ frozenFactor grid 2 2 (start - constant g) := by
  apply frozen_factor_ge_one
  intro p
  unfold coefficient coefficientQ
  split <;> norm_num

/-- info: 'Mhd.HallMidpointBranchWitness.no_frozen_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_frozen_solution

/-- info: 'Mhd.HallMidpointBranchWitness.frozen_factor_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_factor_ge_one

/-- info: 'Mhd.HallMidpointBranchWitness.frozen_factor_two_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_factor_two_ge_one

end Mhd.HallMidpointBranchWitness
