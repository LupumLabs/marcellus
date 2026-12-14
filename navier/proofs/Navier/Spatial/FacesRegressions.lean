import Navier.Spatial.Faces

namespace Navier.Spatial.FacesRegressions

open scoped NNReal

noncomputable section

private def domain : Domain := ⟨6, by norm_num⟩
private def grid : Grid domain := ⟨3, by decide⟩
private def actual : Fin 3 → ℝ := fun cell => if cell.val = 2 then 2 else 0
private def ideal : Fin 3 → ℝ := fun cell => if cell.val = 0 then 2 else 0

theorem equal_mass : (∑ i, actual i) = ∑ i, ideal i := by
  norm_num [actual, ideal, Fin.sum_univ_succ]

theorem full_distance : Endpoint.distance actual ideal = 4 := by
  norm_num [Endpoint.distance, actual, ideal, Fin.sum_univ_succ]

theorem seam_amount_sharp :
    |grid.amountSlope actual 2 - grid.amountSlope ideal 2| =
      Endpoint.distance actual ideal / grid.spacing ∧
    |grid.amountSlope actual 2 - grid.amountSlope ideal 2| = 2 := by
  norm_num [Endpoint.distance, Fin.sum_univ_succ, Grid.amountSlope, Grid.next, Grid.spacing, grid, domain, actual, ideal, full_distance]

theorem seam_density_sharp :
    |grid.densitySlope actual 2 - grid.densitySlope ideal 2| =
      Endpoint.distance actual ideal / grid.spacing ^ 2 ∧
    |grid.densitySlope actual 2 - grid.densitySlope ideal 2| = 1 := by
  norm_num [Endpoint.distance, Fin.sum_univ_succ, Grid.densitySlope, Grid.next, Grid.spacing, grid, domain, actual, ideal, full_distance]

theorem seam_transfer_sharp :
    |grid.faceTransfer 3 3 actual 2 - grid.faceTransfer 3 3 ideal 2| =
      3 * Endpoint.distance actual ideal ∧
    |grid.faceTransfer 3 3 actual 2 - grid.faceTransfer 3 3 ideal 2| = 12 := by
  norm_num [Endpoint.distance, Fin.sum_univ_succ, Grid.faceTransfer, Grid.next, grid, actual, ideal, full_distance]

theorem directed_seam : grid.faceTransfer 3 1 actual 2 = 6 ∧
    grid.faceTransfer 3 1 ideal 2 = -2 := by
  norm_num [Endpoint.distance, Fin.sum_univ_succ, Grid.faceTransfer, Grid.next, grid, actual, ideal]

end
end Navier.Spatial.FacesRegressions

/-- info: 'Navier.Spatial.FacesRegressions.equal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.FacesRegressions.equal_mass

/-- info: 'Navier.Spatial.FacesRegressions.full_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.FacesRegressions.full_distance

/-- info: 'Navier.Spatial.FacesRegressions.seam_amount_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.FacesRegressions.seam_amount_sharp

/-- info: 'Navier.Spatial.FacesRegressions.seam_density_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.FacesRegressions.seam_density_sharp

/-- info: 'Navier.Spatial.FacesRegressions.seam_transfer_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.FacesRegressions.seam_transfer_sharp

/-- info: 'Navier.Spatial.FacesRegressions.directed_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.FacesRegressions.directed_seam
