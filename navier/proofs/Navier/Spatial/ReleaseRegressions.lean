import Navier.Spatial.ReleaseStability
import Navier.Spatial.Projection

namespace Navier.Spatial.ReleaseRegressions

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

private def domain : Domain := ⟨6, by norm_num⟩
private def grid : Grid domain := ⟨3, by decide⟩

private theorem spacing : grid.spacing = 2 := by norm_num [grid, domain, Grid.spacing]

private theorem origin_owner : grid.owner (0 : Position domain) = (0 : Fin 3) := by
  simpa [Grid.center] using grid.center_owner (0 : Fin 3)

private theorem origin_lift : grid.lift (0 : Position domain) = 0 := by
  convert grid.lift_coe 0 (by norm_num [spacing, domain]) using 1
  norm_num

theorem boundary_left : (grid.barycentric ((1 : ℝ) : Position domain)).left = (0 : Fin 3) := by
  change grid.owner (((1 : ℝ) : Position domain) - ((grid.spacing / 2 : ℝ) : Position domain)) = (0 : Fin 3)
  simpa [spacing] using origin_owner

theorem boundary_fraction : (grid.barycentric ((1 : ℝ) : Position domain)).fraction.val = 1 / 2 := by
  change (grid.lift (((1 : ℝ) : Position domain) - ((grid.spacing / 2 : ℝ) : Position domain)) +
    grid.spacing / 2 - grid.center (grid.owner (((1 : ℝ) : Position domain) -
      ((grid.spacing / 2 : ℝ) : Position domain)))) / grid.spacing = 1 / 2
  norm_num [spacing, origin_owner, origin_lift, Grid.center]

theorem boundary_weights : (grid.barycentric ((1 : ℝ) : Position domain)).weights = ![1 / 2, 1 / 2, 0] := by
  funext cell
  change Fin 3 at cell
  apply NNReal.eq
  rw [Barycentric.weights_coe]
  have next : grid.next (0 : Fin 3) = (1 : Fin 3) := rfl
  simp only [Barycentric.right, boundary_left, boundary_fraction, next]
  change (if cell = (0 : Fin 3) then 1 - (1 : ℝ) / 2 else 0) +
    (if cell = (1 : Fin 3) then (1 : ℝ) / 2 else 0) =
      ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ≥0) cell : ℝ)
  fin_cases cell <;> norm_num

theorem center_weights : (grid.barycentric (0 : Position domain)).weights = ![1, 0, 0] := by
  have location : (0 : Position domain) =
      ((grid.center (0 : Fin 3) + (0 : ℝ) * grid.spacing : ℝ) : Position domain) := by
    norm_num [Grid.center]
  have left := (congrArg (fun point => (grid.barycentric point).left) location).trans
    (grid.barycentric_at_left (0 : Fin 3) ⟨0, by norm_num⟩)
  have fraction := (congrArg (fun point => (grid.barycentric point).fraction.val) location).trans
    (grid.barycentric_at_fraction (0 : Fin 3) ⟨0, by norm_num⟩)
  funext cell
  change Fin 3 at cell
  apply NNReal.eq
  rw [Barycentric.weights_coe]
  have next : grid.next (0 : Fin 3) = (1 : Fin 3) := rfl
  simp only [Barycentric.right, left, fraction, next]
  change (if cell = (0 : Fin 3) then 1 - (0 : ℝ) else 0) +
    (if cell = (1 : Fin 3) then (0 : ℝ) else 0) = ((![1, 0, 0] : Fin 3 → ℝ≥0) cell : ℝ)
  fin_cases cell <;> norm_num

theorem seam_weights : (grid.barycentric ((5 : ℝ) : Position domain)).weights = ![1 / 2, 0, 1 / 2] := by
  have location : ((5 : ℝ) : Position domain) =
      ((grid.center (2 : Fin 3) + (1 / 2 : ℝ) * grid.spacing : ℝ) : Position domain) := by
    norm_num [Grid.center, spacing]
  have left := (congrArg (fun point => (grid.barycentric point).left) location).trans
    (grid.barycentric_at_left (2 : Fin 3) ⟨1 / 2, by norm_num⟩)
  have fraction := (congrArg (fun point => (grid.barycentric point).fraction.val) location).trans
    (grid.barycentric_at_fraction (2 : Fin 3) ⟨1 / 2, by norm_num⟩)
  funext cell
  change Fin 3 at cell
  apply NNReal.eq
  rw [Barycentric.weights_coe]
  have next : grid.next (2 : Fin 3) = (0 : Fin 3) := rfl
  simp only [Barycentric.right, left, fraction, next]
  change (if cell = (2 : Fin 3) then 1 - (1 : ℝ) / 2 else 0) +
    (if cell = (0 : Fin 3) then (1 : ℝ) / 2 else 0) =
      ((![1 / 2, 0, 1 / 2] : Fin 3 → ℝ≥0) cell : ℝ)
  fin_cases cell <;> norm_num <;> decide

theorem period_wraps : (grid.barycentric ((6 : ℝ) : Position domain)).weights = ![1, 0, 0] := by
  have period : ((6 : ℝ) : Position domain) = 0 := AddCircle.coe_period domain.length
  rw [period, center_weights]

theorem boundary_projection_distinct :
    (grid.barycentric ((1 : ℝ) : Position domain)).weights ≠
      grid.project ⟨Measure.dirac ((1 : ℝ) : Position domain), inferInstance⟩ := by
  have owner : grid.owner ((1 : ℝ) : Position domain) = (1 : Fin 3) := by
    convert grid.lower_owner (1 : Fin 3) using 1
    norm_num [Grid.lower, Grid.center, grid, domain, Grid.spacing]
  intro same
  have first := congrArg (fun weights : Fin 3 → ℝ≥0 => weights 0) same
  rw [boundary_weights, grid.project_dirac] at first
  rw [owner] at first
  change (1 / 2 : ℝ≥0) = (if (1 : Fin 3) = (0 : Fin 3) then 1 else 0) at first
  norm_num at first

theorem midpoint_distance :
    ((1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, |u - 1|) / 2 +
      (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, |u - (-1)|) / 2) = 1 := by
  rw [interval_abs_sub (-1) 1 1 (by norm_num) le_rfl,
    interval_abs_sub (-1) (-1) 1 le_rfl (by norm_num)]
  norm_num

theorem weak_reset (field : Fin 3 → ℝ) (probe : Position domain → ℝ)
    (lipschitz : LipschitzWith 1 probe) (bounded : ∀ point, |probe point| ≤ 1) :
    |(∫ x, probe x * grid.reconstruct ((grid.barycentric ((1 : ℝ) : Position domain)).reset 2 field) x) -
      ((∫ x, probe x * grid.reconstruct field x) +
        ∫ x, probe x ∂((2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ) : Position domain)))| ≤ 2 := by
  have bound := (grid.barycentric ((1 : ℝ) : Position domain)).reset_error 2 field probe 1 lipschitz 1 bounded
  norm_num [spacing] at bound ⊢
  exact bound

theorem zero_stock_reset (point : Position domain) (field : Fin 3 → ℝ) :
    (grid.barycentric point).reset 0 field = field := by
  funext cell
  simp [Barycentric.reset, Barycentric.amounts]

theorem seam_distance (offset : Set.Icc (0 : ℝ) 1) :
    dist ((6 - offset.val : ℝ) : Position domain) (offset.val : Position domain) = 2 * offset.val := by
  have wraps : ((6 - offset.val : ℝ) : Position domain) = ((-offset.val : ℝ) : Position domain) := by
    convert AddCircle.coe_add_period (p := domain.length) (-offset.val) using 1
    congr 1
    dsimp [domain]
    ring
  rw [wraps, dist_eq_norm, ← AddCircle.coe_sub]
  have length : domain.length = 6 := rfl
  have absolute : |-offset.val - offset.val| = 2 * offset.val := by
    rw [abs_of_nonpos (by linarith [offset.property.1])]
    ring
  rw [(AddCircle.norm_coe_eq_abs_iff (p := domain.length) domain.positive.ne').mpr
    (by rw [absolute, length]; norm_num; linarith [offset.property.2]), absolute]

theorem seam_readout (offset : Set.Icc (0 : ℝ) 1) (probe : Position domain → ℝ)
    (lipschitz : LipschitzWith 1 probe) :
    |(grid.barycentric ((6 - offset.val : ℝ) : Position domain)).observe probe -
      (grid.barycentric (offset.val : Position domain)).observe probe| ≤ 2 * offset.val := by
  simpa only [NNReal.coe_one, one_mul, seam_distance] using
    (grid.barycentric ((6 - offset.val : ℝ) : Position domain)).observe_position
      (grid.barycentric (offset.val : Position domain)) probe 1 lipschitz

theorem antipodal_distance : dist (0 : Position domain) ((3 : ℝ) : Position domain) = 3 := by
  rw [dist_comm, dist_zero_right]
  convert AddCircle.norm_half_period_eq domain.length using 1 <;> norm_num [domain]

theorem antipodal_deposit_cap (probe : Position domain → ℝ)
    (lipschitz : LipschitzWith 1 probe) (bounded : ∀ point, |probe point| ≤ 1) :
    |(∫ x, probe x * grid.reconstruct
        (fun i => ((grid.barycentric (0 : Position domain)).amounts 3 i : ℝ)) x) -
      (∫ x, probe x * grid.reconstruct
        (fun i => ((grid.barycentric ((3 : ℝ) : Position domain)).amounts 1 i : ℝ)) x)| ≤ 4 := by
  have bound := (grid.barycentric (0 : Position domain)).deposit_error
    (grid.barycentric ((3 : ℝ) : Position domain)) 3 1 probe 1 lipschitz 1 bounded
  norm_num [antipodal_distance] at bound ⊢
  exact bound

theorem seam_reset_stability (offset : Set.Icc (0 : ℝ) 1) (field otherField : Fin 3 → ℝ)
    (probe : Position domain → ℝ) (lipschitz : LipschitzWith 1 probe)
    (bounded : ∀ point, |probe point| ≤ 1) :
    |(∫ x, probe x * grid.reconstruct
        ((grid.barycentric ((6 - offset.val : ℝ) : Position domain)).reset 3 field) x) -
      (∫ x, probe x * grid.reconstruct
        ((grid.barycentric (offset.val : Position domain)).reset 1 otherField) x)| ≤
      |(∫ x, probe x * grid.reconstruct field x) -
        (∫ x, probe x * grid.reconstruct otherField x)| + 2 + 2 * offset.val := by
  have bound := (grid.barycentric ((6 - offset.val : ℝ) : Position domain)).reset_stability
    (grid.barycentric (offset.val : Position domain)) 3 1 field otherField probe 1 lipschitz 1 bounded
  have cap : min (2 : ℝ) (2 * offset.val) = 2 * offset.val := min_eq_right (by linarith [offset.property.2])
  rw [seam_distance] at bound
  norm_num [cap] at bound ⊢
  exact bound

theorem absent_stock_position_free (point otherPoint : Position domain) (field otherField : Fin 3 → ℝ)
    (probe : Position domain → ℝ) (lipschitz : LipschitzWith 1 probe)
    (bounded : ∀ point, |probe point| ≤ 1) :
    |(∫ x, probe x * grid.reconstruct ((grid.barycentric point).reset 0 field) x) -
      (∫ x, probe x * grid.reconstruct ((grid.barycentric otherPoint).reset 0 otherField) x)| ≤
      |(∫ x, probe x * grid.reconstruct field x) -
        (∫ x, probe x * grid.reconstruct otherField x)| := by
  simpa only [NNReal.coe_zero, sub_self, abs_zero, zero_mul, min_self, add_zero] using
    (grid.barycentric point).reset_stability (grid.barycentric otherPoint)
      0 0 field otherField probe 1 lipschitz 1 bounded

end
end Navier.Spatial.ReleaseRegressions

/-- info: 'Navier.Spatial.ReleaseRegressions.boundary_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.boundary_left

/-- info: 'Navier.Spatial.ReleaseRegressions.boundary_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.boundary_fraction

/-- info: 'Navier.Spatial.ReleaseRegressions.boundary_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.boundary_weights

/-- info: 'Navier.Spatial.ReleaseRegressions.center_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.center_weights

/-- info: 'Navier.Spatial.ReleaseRegressions.seam_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.seam_weights

/-- info: 'Navier.Spatial.ReleaseRegressions.period_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.period_wraps

/-- info: 'Navier.Spatial.ReleaseRegressions.boundary_projection_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.boundary_projection_distinct

/-- info: 'Navier.Spatial.ReleaseRegressions.midpoint_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.midpoint_distance

/-- info: 'Navier.Spatial.ReleaseRegressions.weak_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.weak_reset

/-- info: 'Navier.Spatial.ReleaseRegressions.zero_stock_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.zero_stock_reset

/-- info: 'Navier.Spatial.ReleaseRegressions.seam_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.seam_distance

/-- info: 'Navier.Spatial.ReleaseRegressions.seam_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.seam_readout

/-- info: 'Navier.Spatial.ReleaseRegressions.antipodal_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.antipodal_distance

/-- info: 'Navier.Spatial.ReleaseRegressions.antipodal_deposit_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.antipodal_deposit_cap

/-- info: 'Navier.Spatial.ReleaseRegressions.seam_reset_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.seam_reset_stability

/-- info: 'Navier.Spatial.ReleaseRegressions.absent_stock_position_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ReleaseRegressions.absent_stock_position_free
