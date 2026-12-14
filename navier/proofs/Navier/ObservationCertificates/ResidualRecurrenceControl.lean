import Navier.ObservationCertificates.ResidualRecurrence

/-! The order-two sign change in the reduction. The source terms start `1,1,-1`.
The first crossing is at horizon three on the explicit eight-state strictly positive law. -/

namespace Navier.ObservationCertificates.ResidualRecurrence.Control

open Matrix ProjectedRate ResidualMemory
open scoped BigOperators

noncomputable section

def data : Block (Fin 2) ℝ where
  M := !![0,-1; 1,0]
  x := ![1,1]
  y := ![1,0]
  ε := 1 / 2744

private def g : Fin 2 → ℝ := ![2744 / (2744^2+1), 1 / (2744^2+1)]

private theorem solved : data.Solves g := by
  apply (data.solves_iff g).mpr
  funext i
  fin_cases i <;> norm_num [g, data, Block.Z, mulVec, dotProduct, Fin.sum_univ_two]

private theorem small : Lift.Small data.T := by
  rintro (i | i | i) (j | j | j) <;> try fin_cases i <;> try fin_cases j <;>
    norm_num [Block.T, Block.p, Block.beta, Block.alpha, Block.N, Block.Z, data, Lift.mass,
      Lift.gramScale, Coord, vecMul, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, Matrix.mul_apply, Matrix.sub_apply]

private theorem positive : 0 < data.ε := by norm_num [data]

private theorem terms :
    (data.x ⬝ᵥ (data.M.mulVec^[0]) data.y = 1) ∧
    (data.x ⬝ᵥ (data.M.mulVec^[1]) data.y = 1) ∧
    (data.x ⬝ᵥ (data.M.mulVec^[2]) data.y = -1) := by
  norm_num [data, dotProduct, mulVec, Function.iterate_succ_apply', Fin.sum_univ_two]

private theorem rate : (data.law small).varianceRate (Lift.Q (data.primal g)) = 7529537 / 15059072 := by
  have zero := centered_of_poisson _ (data.source_primal solved small)
  have first := normalizedVariance_one _ _ zero
  rw [covariance_eq_pairing_of_centered _ _ zero, power, Block.residual, Block.law, Lift.pairing_Q,
    Block.readout, pack_dot] at first
  norm_num [Lift.gramScale, Coord] at first
  have excess := data.variance_excess solved small 0
  rw [terms.1] at excess
  norm_num [data, Lift.gramScale, Coord] at excess
  change normalizedVariance (data.law small) (Block.residual (Fin 2)) 1 = 1/2 at first
  change normalizedVariance (data.law small) (Block.residual (Fin 2)) 1 -
    (data.law small).varianceRate (Lift.Q (data.primal g)) = -(1 / 15059072) at excess
  linarith only [first, excess]

theorem first_crossing :
    normalizedVariance (data.law small) (Block.residual (Fin 2)) 1 ≤ 7529537 / 15059072 ∧
    normalizedVariance (data.law small) (Block.residual (Fin 2)) 2 ≤ 7529537 / 15059072 ∧
    normalizedVariance (data.law small) (Block.residual (Fin 2)) 3 - 7529537 / 15059072 =
      1 / (6 * 2744 ^ 4) := by
  rw [← rate]
  refine ⟨(data.horizon_iff solved small positive 0).mpr (terms.1.symm ▸ zero_le_one),
    (data.horizon_iff solved small positive 1).mpr (terms.2.1.symm ▸ zero_le_one), ?_⟩
  have excess := data.variance_excess solved small 2
  rw [terms.2.2] at excess
  norm_num [data, Lift.gramScale, Coord] at excess ⊢
  exact excess

end

end Navier.ObservationCertificates.ResidualRecurrence.Control

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Control.first_crossing'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Control.first_crossing
