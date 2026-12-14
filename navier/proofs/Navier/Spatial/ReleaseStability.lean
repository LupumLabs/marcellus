import Navier.Spatial.Release

/-! Circular position and joint stock/position bounds for release readouts. -/

namespace Navier.Spatial

open MeasureTheory
open scoped NNReal

noncomputable section

private def blend (values : ℝ → ℝ) (center spacing fraction : ℝ) : ℝ :=
  (1 - fraction) * values center + fraction * values (center + spacing)

private theorem blend_same (values : ℝ → ℝ) (constant : ℝ≥0)
    (lipschitz : LipschitzWith constant values) (center spacing left right : ℝ)
    (positive : 0 < spacing) :
    |blend values center spacing left - blend values center spacing right| ≤
      (constant : ℝ) * |(center + left * spacing) - (center + right * spacing)| := by
  have slope := lipschitz.dist_le_mul (center + spacing) center
  simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos positive] at slope
  have identity : blend values center spacing left - blend values center spacing right =
      (left - right) * (values (center + spacing) - values center) := by
    dsimp [blend]
    ring
  rw [identity, abs_mul]
  calc
    _ ≤ |left - right| * ((constant : ℝ) * spacing) :=
      mul_le_mul_of_nonneg_left slope (abs_nonneg _)
    _ = _ := by
      rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos positive]
      ring

private theorem blend_ordered (values : ℝ → ℝ) (constant : ℝ≥0)
    (lipschitz : LipschitzWith constant values) (spacing : ℝ) (positive : 0 < spacing)
    (left right : ℤ) (ordered : left ≤ right) (one two : Set.Icc (0 : ℝ) 1) :
    |blend values (left * spacing) spacing one.val -
      blend values (right * spacing) spacing two.val| ≤
        (constant : ℝ) * |((left : ℝ) * spacing + one.val * spacing) -
          ((right : ℝ) * spacing + two.val * spacing)| := by
  rcases ordered.eq_or_lt with same | apart
  · subst right
    exact blend_same values constant lipschitz _ _ _ _ positive
  have indices : (left : ℝ) + 1 ≤ right := by exact_mod_cast apart
  have centers : (left : ℝ) * spacing + spacing ≤ (right : ℝ) * spacing := by
    nlinarith [mul_le_mul_of_nonneg_right indices positive.le]
  have oneUpper := mul_le_mul_of_nonneg_right one.property.2 positive.le
  have twoLower := mul_nonneg two.property.1 positive.le
  have first := blend_same values constant lipschitz (left * spacing) spacing one.val 1 positive
  have last := blend_same values constant lipschitz (right * spacing) spacing 0 two.val positive
  have middle := lipschitz.dist_le_mul ((left : ℝ) * spacing + spacing) (right * spacing)
  simp only [blend, sub_self, zero_mul, one_mul, zero_add] at first
  simp only [blend, sub_zero, one_mul, zero_mul, add_zero] at last
  rw [abs_of_nonpos (by linarith : (left : ℝ) * spacing + one.val * spacing -
    ((left : ℝ) * spacing + spacing) ≤ 0)] at first
  rw [abs_of_nonpos (by linarith : (right : ℝ) * spacing -
    ((right : ℝ) * spacing + two.val * spacing) ≤ 0)] at last
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith :
    (left : ℝ) * spacing + spacing - (right : ℝ) * spacing ≤ 0)] at middle
  rw [abs_of_nonpos (by linarith : (left : ℝ) * spacing + one.val * spacing -
    ((right : ℝ) * spacing + two.val * spacing) ≤ 0)]
  have triangle := (abs_sub_le (blend values (left * spacing) spacing one.val)
    (values ((left : ℝ) * spacing + spacing)) (blend values (right * spacing) spacing two.val)).trans
    (add_le_add le_rfl (abs_sub_le (values ((left : ℝ) * spacing + spacing))
      (values (right * spacing)) (blend values (right * spacing) spacing two.val)))
  dsimp [blend] at *
  linarith

private theorem blend_distance (values : ℝ → ℝ) (constant : ℝ≥0)
    (lipschitz : LipschitzWith constant values) (spacing : ℝ) (positive : 0 < spacing)
    (left right : ℤ) (one two : Set.Icc (0 : ℝ) 1) :
    |blend values (left * spacing) spacing one.val -
      blend values (right * spacing) spacing two.val| ≤
        (constant : ℝ) * |((left : ℝ) * spacing + one.val * spacing) -
          ((right : ℝ) * spacing + two.val * spacing)| := by
  rcases le_total left right with ordered | ordered
  · exact blend_ordered values constant lipschitz spacing positive left right ordered one two
  · simpa only [abs_sub_comm] using
      blend_ordered values constant lipschitz spacing positive right left ordered two one

variable {domain : Domain} {grid : Grid domain} {point otherPoint : Position domain}

private theorem coe_winding (value : ℝ) (winding : ℤ) :
    ((value + winding * domain.length : ℝ) : Position domain) = (value : Position domain) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    zsmul_zero, add_zero]

private theorem observe_blend (release : Barycentric grid point) (probe : Position domain → ℝ)
    (integrable : Integrable probe) (winding : ℤ) :
    blend (fun value : ℝ => grid.boxAverage probe (value : Position domain))
      (grid.center release.left + winding * domain.length) grid.spacing release.fraction.val =
        release.observe probe := by
  have shifted : grid.center release.left + winding * domain.length + grid.spacing =
      (grid.center release.left + grid.spacing) + winding * domain.length := by ring
  rw [blend, shifted, coe_winding, coe_winding, ← grid.center_next,
    ← grid.average_eq_box probe integrable, ← grid.average_eq_box probe integrable]
  rfl

theorem Barycentric.observe_position (release : Barycentric grid point)
    (other : Barycentric grid otherPoint) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) :
    |release.observe probe - other.observe probe| ≤ (constant : ℝ) * dist point otherPoint := by
  have integrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let values : ℝ → ℝ := fun value => grid.boxAverage probe (value : Position domain)
  have sampled : LipschitzWith constant values := by
    apply LipschitzWith.of_dist_le_mul
    intro left right
    exact ((grid.boxAverage_lipschitz probe constant lipschitz).dist_le_mul
      (left : Position domain) (right : Position domain)).trans
      (mul_le_mul_of_nonneg_left (domain.dist_coe_le left right) constant.property)
  obtain ⟨winding, distance⟩ := domain.exists_dist_lift
    (grid.center release.left + release.fraction.val * grid.spacing)
    (grid.center other.left + other.fraction.val * grid.spacing)
  rw [release.locates, other.locates] at distance
  have shifted : (((other.left.val : ℤ) + winding * grid.cells : ℤ) : ℝ) * grid.spacing =
      grid.center other.left + winding * domain.length := by
    push_cast
    rw [Grid.center, ← grid.cover_length]
    ring
  have bound := blend_distance values constant sampled grid.spacing grid.spacing_positive
    release.left.val ((other.left.val : ℤ) + winding * grid.cells)
    ⟨release.fraction.val, release.fraction.property.1, release.fraction.property.2.le⟩
    ⟨other.fraction.val, other.fraction.property.1, other.fraction.property.2.le⟩
  simp only [Int.cast_natCast, shifted] at bound
  change |blend values (grid.center release.left) grid.spacing release.fraction.val -
      blend values (grid.center other.left + winding * domain.length) grid.spacing other.fraction.val| ≤
    (constant : ℝ) * |grid.center release.left + release.fraction.val * grid.spacing -
      (grid.center other.left + winding * domain.length + other.fraction.val * grid.spacing)| at bound
  have first := observe_blend release probe integrable 0
  simp only [Int.cast_zero, zero_mul, add_zero] at first
  rw [show grid.center other.left + winding * domain.length + other.fraction.val * grid.spacing =
      (grid.center other.left + other.fraction.val * grid.spacing) + winding * domain.length by ring,
    distance, first, observe_blend other probe integrable winding] at bound
  exact bound

theorem Grid.release_observe_lipschitz (grid : Grid domain) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) :
    LipschitzWith constant (fun point => (grid.barycentric point).observe probe) := by
  apply LipschitzWith.of_dist_le_mul
  intro point otherPoint
  exact (grid.barycentric point).observe_position (grid.barycentric otherPoint) probe constant lipschitz

theorem Barycentric.observe_position_bounded (release : Barycentric grid point)
    (other : Barycentric grid otherPoint) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |release.observe probe - other.observe probe| ≤
      min (2 * (bound : ℝ)) ((constant : ℝ) * dist point otherPoint) := by
  apply le_min _ (release.observe_position other probe constant lipschitz)
  have triangle := abs_sub_le (release.observe probe) 0 (other.observe probe)
  simp only [sub_zero, zero_sub, abs_neg] at triangle
  linarith [release.observe_bound probe bound bounded, other.observe_bound probe bound bounded]

private theorem scaled_difference_left (left right : ℝ) (stock other : ℝ≥0)
    (bound radius : ℝ) (bounded : |right| ≤ bound) (close : |left - right| ≤ radius) :
    |(stock : ℝ) * left - (other : ℝ) * right| ≤
      |(stock : ℝ) - (other : ℝ)| * bound + (stock : ℝ) * radius := by
  have identity : (stock : ℝ) * left - (other : ℝ) * right =
      ((stock : ℝ) - (other : ℝ)) * right + (stock : ℝ) * (left - right) := by ring
  rw [identity]
  calc
    _ ≤ |((stock : ℝ) - (other : ℝ)) * right| + |(stock : ℝ) * (left - right)| := abs_add_le _ _
    _ = |(stock : ℝ) - (other : ℝ)| * |right| + (stock : ℝ) * |left - right| := by
      rw [abs_mul, abs_mul, NNReal.abs_eq]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left bounded (abs_nonneg _))
      (mul_le_mul_of_nonneg_left close stock.property)

private theorem scaled_difference (left right : ℝ) (stock other : ℝ≥0) (bound radius : ℝ)
    (leftBound : |left| ≤ bound) (rightBound : |right| ≤ bound) (close : |left - right| ≤ radius) :
    |(stock : ℝ) * left - (other : ℝ) * right| ≤
      |(stock : ℝ) - (other : ℝ)| * bound + min (stock : ℝ) (other : ℝ) * radius := by
  rcases le_total stock other with ordered | ordered
  · rw [min_eq_left (show (stock : ℝ) ≤ (other : ℝ) from ordered)]
    exact scaled_difference_left left right stock other bound radius rightBound close
  · rw [min_eq_right (show (other : ℝ) ≤ (stock : ℝ) from ordered)]
    simpa only [abs_sub_comm] using scaled_difference_left right left other stock bound radius
      leftBound (by simpa only [abs_sub_comm] using close)

theorem Barycentric.deposit_error (release : Barycentric grid point)
    (other : Barycentric grid otherPoint) (stock otherStock : ℝ≥0) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |(∫ x, probe x * grid.reconstruct (fun i => (release.amounts stock i : ℝ)) x) -
      (∫ x, probe x * grid.reconstruct (fun i => (other.amounts otherStock i : ℝ)) x)| ≤
        |(stock : ℝ) - (otherStock : ℝ)| * (bound : ℝ) +
          min (stock : ℝ) (otherStock : ℝ) *
            min (2 * (bound : ℝ)) ((constant : ℝ) * dist point otherPoint) := by
  have integrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [release.reconstruct_readout stock probe integrable,
    other.reconstruct_readout otherStock probe integrable]
  exact scaled_difference _ _ stock otherStock _ _
    (release.observe_bound probe bound bounded) (other.observe_bound probe bound bounded)
    (release.observe_position_bounded other probe constant lipschitz bound bounded)

theorem Barycentric.reset_stability (release : Barycentric grid point)
    (other : Barycentric grid otherPoint) (stock otherStock : ℝ≥0)
    (field otherField : Fin grid.cells → ℝ) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |(∫ x, probe x * grid.reconstruct (release.reset stock field) x) -
      (∫ x, probe x * grid.reconstruct (other.reset otherStock otherField) x)| ≤
        |(∫ x, probe x * grid.reconstruct field x) -
          (∫ x, probe x * grid.reconstruct otherField x)| +
        |(stock : ℝ) - (otherStock : ℝ)| * (bound : ℝ) +
          min (stock : ℝ) (otherStock : ℝ) *
            min (2 * (bound : ℝ)) ((constant : ℝ) * dist point otherPoint) := by
  have integrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have deposited := release.deposit_error other stock otherStock probe constant lipschitz bound bounded
  rw [release.reconstruct_readout stock probe integrable,
    other.reconstruct_readout otherStock probe integrable] at deposited
  rw [release.reset_readout stock field probe integrable,
    other.reset_readout otherStock otherField probe integrable, add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Barycentric.observe_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.observe_position

/-- info: 'Navier.Spatial.Grid.release_observe_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.release_observe_lipschitz

/-- info: 'Navier.Spatial.Barycentric.observe_position_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.observe_position_bounded

/-- info: 'Navier.Spatial.Barycentric.deposit_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.deposit_error

/-- info: 'Navier.Spatial.Barycentric.reset_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reset_stability
