import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Basis
import Navier.HangingFaceFlux.RepairContract.TargetGap.Moments

/-! The checked rational matrices are the physical Gram and coupling matrices on the split. -/

open MeasureTheory InnerProductSpace
open scoped BigOperators Matrix

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Child Field box lo hi)
open FrozenTrace (dot gradient)
open FiniteComparison.SplitRT0 (realMatrix RealizesMoments polynomialProductMoment
  polynomialProductMoment_eq_integral polynomialValue localMass localStiffness coefficientIndex
  horizontalComponent verticalComponent)

noncomputable section

private def constantCoefficients : Fin 1 → ℚ := ![1]
private def centeredCoefficients : Fin 2 → ℚ := ![-1, 2]
private def nodalMean : Fin 3 → ℚ := ![1 / 12, 1 / 3, 1 / 12]
private def slopeMean : Fin 3 → ℚ := ![-1, 0, 1]
private def centeredSlopeMean : Fin 3 → ℚ := ![2 / 3, -4 / 3, 2 / 3]

/-- These are the same local polynomials and tables used by the rational matrix assembly. -/
private theorem checked_moments :
    (∀ i j, localMass i j = polynomialProductMoment
      (referenceNodalCoefficients i) (referenceNodalCoefficients j) / 2) ∧
    (∀ i j, localStiffness i j = 2 * polynomialProductMoment
      (derivativeCoefficients (referenceNodalCoefficients i))
      (derivativeCoefficients (referenceNodalCoefficients j))) ∧
    (∀ i, nodalMean i =
      polynomialProductMoment (referenceNodalCoefficients i) constantCoefficients / 2) ∧
    (∀ i, slopeMean i =
      polynomialProductMoment (derivativeCoefficients (referenceNodalCoefficients i))
        constantCoefficients) ∧
    (∀ i, centeredSlopeMean i =
      polynomialProductMoment (derivativeCoefficients (referenceNodalCoefficients i))
        centeredCoefficients) ∧
    polynomialProductMoment constantCoefficients constantCoefficients / 4 = 1 / 4 ∧
    polynomialProductMoment centeredCoefficients constantCoefficients / 4 = 0 ∧
    polynomialProductMoment centeredCoefficients centeredCoefficients / 4 = 1 / 12 :=
  FiniteComparison.SplitRT0.local_moments_exact

private theorem reference_integral (c : Fin 2) (f : ℝ → ℝ) :
    (∫ x in lo c..hi c, f (referenceCoordinate c x)) = (1/2) * ∫ r : ℝ in 0..1, f r := by
  simp_rw [referenceCoordinate, mul_sub]
  rw [intervalIntegral.integral_comp_mul_sub f (by norm_num : (2 : ℝ) ≠ 0)]
  simp [hi, smul_eq_mul, mul_add]

private theorem interval_moment {m n : ℕ} (c : Fin 2) (p : Fin m → ℚ) (q : Fin n → ℚ)
    (a b : ℝ) :
    (∫ x in lo c..hi c, (a * polynomialValue p (referenceCoordinate c x)) *
        (b * polynomialValue q (referenceCoordinate c x))) =
      a * b * (polynomialProductMoment p q : ℝ) / 2 := by
  let f (r : ℝ) := polynomialValue p r * polynomialValue q r
  calc
    _ = ∫ x in lo c..hi c, (a * b) * f (referenceCoordinate c x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [f]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, reference_integral]
      have h := polynomialProductMoment_eq_integral p q
      change _ = ∫ r : ℝ in 0..1, f r at h
      rw [← h]
      ring

private theorem polynomialValue_constant (r : ℝ) : polynomialValue constantCoefficients r = 1 := by
  norm_num [constantCoefficients, polynomialValue, Fin.sum_univ_succ]

private theorem polynomialValue_centered (r : ℝ) :
    polynomialValue centeredCoefficients r = 2 * r - 1 := by
  norm_num [centeredCoefficients, polynomialValue, Fin.sum_univ_succ]
  ring

private theorem interval_length (c : Fin 2) : (∫ _ : ℝ in lo c..hi c, (1 : ℝ)) = 1/2 := by
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, hi]
  ring

private theorem centered_integral (c : Fin 2) :
    (∫ x in lo c..hi c, centeredCoordinate c x) = 0 := by
  have h := interval_moment c centeredCoefficients constantCoefficients 1 1
  have hm := checked_moments.2.2.2.2.2.2.1
  have hz : polynomialProductMoment centeredCoefficients constantCoefficients = 0 := by
    linarith only [hm]
  simpa [polynomialValue_constant, polynomialValue_centered, centeredCoordinate, hz] using h

private theorem centered_square_integral (c : Fin 2) :
    (∫ x in lo c..hi c, centeredCoordinate c x * centeredCoordinate c x) = 1/6 := by
  have h := interval_moment c centeredCoefficients centeredCoefficients 1 1
  have hm := checked_moments.2.2.2.2.2.2.2
  have hq : polynomialProductMoment centeredCoefficients centeredCoefficients = 1/3 := by
    linarith only [hm]
  norm_num [polynomialValue_centered, centeredCoordinate, hq] at h
  exact h

private def cellMass (c : Fin 2) (i j : Fin 5) : ℚ :=
  onCell c i (fun a => onCell c j (localMass a))

private def cellStiffness (c : Fin 2) (i j : Fin 5) : ℚ :=
  onCell c i (fun a => onCell c j (localStiffness a))

private theorem nodal_pair_integral (c : Fin 2) (i j : Fin 5) :
    (∫ x in lo c..hi c, nodalPiece i c x * nodalPiece j c x) = cellMass c i j := by
  unfold nodalPiece cellMass onCell
  split_ifs
  · let a : Fin 3 := ⟨i.val - 2 * c.val, by omega⟩
    let b : Fin 3 := ⟨j.val - 2 * c.val, by omega⟩
    have h := interval_moment c (referenceNodalCoefficients a) (referenceNodalCoefficients b) 1 1
    change _ = (localMass a b : ℝ)
    rw [checked_moments.1]
    simpa using h
  all_goals simp

private theorem slope_pair_integral (c : Fin 2) (i j : Fin 5) :
    (∫ x in lo c..hi c, nodalSlope i c x * nodalSlope j c x) = cellStiffness c i j := by
  unfold nodalSlope cellStiffness onCell
  split_ifs
  · let a : Fin 3 := ⟨i.val - 2 * c.val, by omega⟩
    let b : Fin 3 := ⟨j.val - 2 * c.val, by omega⟩
    have h := interval_moment c (derivativeCoefficients (referenceNodalCoefficients a))
      (derivativeCoefficients (referenceNodalCoefficients b)) 2 2
    change _ = (localStiffness a b : ℝ)
    rw [h, checked_moments.2.1]
    push_cast
    ring
  all_goals simp

private theorem nodal_integral (c : Fin 2) (i : Fin 5) :
    (∫ x in lo c..hi c, nodalPiece i c x) = (onCell c i nodalMean : ℚ) := by
  unfold nodalPiece onCell
  split_ifs
  · have h := interval_moment c (referenceNodalCoefficients ⟨i.val - 2 * c.val, by omega⟩)
      constantCoefficients 1 1
    simpa [polynomialValue_constant, checked_moments.2.2.1] using h
  · simp

private theorem slope_integral (c : Fin 2) (i : Fin 5) :
    (∫ x in lo c..hi c, nodalSlope i c x) = (onCell c i slopeMean : ℚ) := by
  unfold nodalSlope onCell
  split_ifs
  · have h := interval_moment c
      (derivativeCoefficients (referenceNodalCoefficients ⟨i.val - 2 * c.val, by omega⟩))
      constantCoefficients 2 1
    simp only [polynomialValue_constant, mul_one] at h
    rw [h, checked_moments.2.2.2.1]
    ring
  · simp

private theorem centered_slope_integral (c : Fin 2) (i : Fin 5) :
    (∫ x in lo c..hi c, nodalSlope i c x * centeredCoordinate c x) =
      (onCell c i centeredSlopeMean : ℚ) := by
  unfold nodalSlope onCell
  split_ifs
  · have h := interval_moment c
      (derivativeCoefficients (referenceNodalCoefficients ⟨i.val - 2 * c.val, by omega⟩))
      centeredCoefficients 2 1
    simp only [polynomialValue_centered, one_mul, mul_one] at h
    unfold centeredCoordinate
    rw [h, checked_moments.2.2.2.2.1]
    ring
  · simp

private theorem cell_product_integral (c : Child) (f g : ℝ → ℝ) :
    (∫ z in (box c).cell, f z.re * g z.im) =
      (∫ x in lo c.1..hi c.1, f x) * (∫ y in lo c.2..hi c.2, g y) := by
  have ord (i : Fin 2) : lo i ≤ hi i := by unfold hi; linarith
  change (∫ z in Set.Ioc (lo c.1) (hi c.1) ×ℂ Set.Ioc (lo c.2) (hi c.2), f z.re * g z.im) = _
  rw [RectGrid.integral_reProdIm_eq_prod]
  simp_rw [intervalIntegral.integral_of_le (ord _)]
  change (∫ xy in _ ×ˢ _, f xy.1 * g xy.2 ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_mul f g

private def coefficientCell (j : Fin 16) : Child :=
  (⟨j.val / 8, by omega⟩, ⟨j.val / 4 % 2, by omega⟩)

private def coefficientMode (j : Fin 16) : Fin 4 := ⟨j.val % 4, by omega⟩

private theorem cell_of_coefficientIndex (c : Child) (m : Fin 4) :
    coefficientCell (coefficientIndex c.1 c.2 m) = c := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [coefficientCell, coefficientIndex] <;> omega

private theorem mode_of_coefficientIndex (c : Child) (m : Fin 4) :
    coefficientMode (coefficientIndex c.1 c.2 m) = m := by
  apply Fin.ext
  dsimp [coefficientMode, coefficientIndex]
  omega

private theorem coefficientIndex_of_parts (j : Fin 16) :
    coefficientIndex (coefficientCell j).1 (coefficientCell j).2 (coefficientMode j) = j := by
  apply Fin.ext
  dsimp [coefficientCell, coefficientMode, coefficientIndex]
  omega

private def fluxOnCell (c : Child) (m : Fin 4) (z : ℂ) : ℂ :=
  match m.val with
  | 0 => 1
  | 1 => ⟨centeredCoordinate c.1 z.re, 0⟩
  | 2 => Complex.I
  | _ => ⟨0, centeredCoordinate c.2 z.im⟩

private theorem flux_piece_on_cell (c : Child) (m : Fin 4) (z : ℂ) :
    fluxPiece (Pi.single (coefficientIndex c.1 c.2 m) 1) c z = fluxOnCell c m z := by
  have h (k l : Fin 4) : coefficientIndex c.1 c.2 k = coefficientIndex c.1 c.2 l ↔ k = l := by
    refine ⟨fun he => ?_, fun he => congrArg (coefficientIndex c.1 c.2) he⟩
    simpa only [mode_of_coefficientIndex c] using congrArg coefficientMode he
  have hm : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +kernel
  rcases hm m with rfl | rfl | rfl | rfl <;> apply Complex.ext <;>
     norm_num [fluxPiece, horizontalComponent, verticalComponent, Pi.single_apply, h, fluxOnCell, Fin.ext_iff]

private theorem flux_piece_at (j : Fin 16) (z : ℂ) :
    fluxPiece (Pi.single j 1) (coefficientCell j) z =
      fluxOnCell (coefficientCell j) (coefficientMode j) z := by
  simpa only [coefficientIndex_of_parts] using
    flux_piece_on_cell (coefficientCell j) (coefficientMode j) z

private theorem flux_piece_elsewhere (j : Fin 16) (c : Child) (z : ℂ)
    (h : c ≠ coefficientCell j) : fluxPiece (Pi.single j 1) c z = 0 := by
  have hne (m : Fin 4) : coefficientIndex c.1 c.2 m ≠ j := by
    intro he
    exact h ((cell_of_coefficientIndex c m).symm.trans (congrArg coefficientCell he))
  apply Complex.ext <;>
    simp [fluxPiece, horizontalComponent, verticalComponent, hne]

private theorem mass_on_cell (c : Child) (m n : Fin 4) :
    (∫ z in (box c).cell, dot (fluxOnCell c m z) (fluxOnCell c n z)) =
      if m = n then (if m.val % 2 = 0 then (1/4 : ℝ) else 1/12) else 0 := by
  have h1 : (∫ _ : ℂ in (box c).cell, (1 : ℝ)) = 1/4 := by
    simpa only [mul_one, interval_length, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] using
      cell_product_integral c (fun _ => 1) (fun _ => 1)
  have hx0 : (∫ z in (box c).cell, centeredCoordinate c.1 z.re) = 0 := by
    simpa [centered_integral] using cell_product_integral c (centeredCoordinate c.1) (fun _ => 1)
  have hy0 : (∫ z in (box c).cell, centeredCoordinate c.2 z.im) = 0 := by
    simpa [centered_integral] using cell_product_integral c (fun _ => 1) (centeredCoordinate c.2)
  have hx2 : (∫ z in (box c).cell, centeredCoordinate c.1 z.re * centeredCoordinate c.1 z.re) =
      1/12 := by
    simpa only [mul_one, centered_square_integral, interval_length,
      show (1/6 : ℝ) * (1/2) = 1/12 by norm_num] using
      cell_product_integral c (fun x => centeredCoordinate c.1 x * centeredCoordinate c.1 x)
        (fun _ => 1)
  have hy2 : (∫ z in (box c).cell, centeredCoordinate c.2 z.im * centeredCoordinate c.2 z.im) =
      1/12 := by
    simpa only [one_mul, centered_square_integral, interval_length,
      show (1/2 : ℝ) * (1/6) = 1/12 by norm_num] using
      cell_product_integral c (fun _ => 1)
        (fun y => centeredCoordinate c.2 y * centeredCoordinate c.2 y)
  fin_cases m <;> fin_cases n <;> norm_num [fluxOnCell, dot, h1, hx0, hy0, hx2, hy2]

/-- The rational diagonal mass matrix is the actual broken RT₀ field Gram matrix. -/
theorem flux_mass (i j : Fin 16) :
    realMatrix FiniteComparison.SplitRT0.G i j = ⟪fluxBasis i, fluxBasis j⟫_ℝ := by
  simp only [fluxBasis, fluxField, TargetGap.inner_field]
  rw [Finset.sum_eq_single (coefficientCell i)]
  · simp_rw [flux_piece_at i]
    by_cases hc : coefficientCell i = coefficientCell j
    · have hj (z : ℂ) : fluxPiece (Pi.single j 1) (coefficientCell i) z =
          fluxOnCell (coefficientCell i) (coefficientMode j) z := by
        simpa only [← hc] using flux_piece_at j z
      simp_rw [hj]
      rw [mass_on_cell]
      have he : coefficientMode i = coefficientMode j ↔ i = j := by
        refine ⟨fun hm => ?_, fun h => congrArg coefficientMode h⟩
        rw [← coefficientIndex_of_parts i, ← coefficientIndex_of_parts j, hc, hm]
      have hparity : (coefficientMode i).val % 2 = i.val % 2 := by
        change (i.val % 4) % 2 = i.val % 2
        omega
      simp only [hparity]
      by_cases hij : i = j
      · subst j
        by_cases hp : i.val % 2 = 0 <;>
          norm_num [realMatrix, FiniteComparison.SplitRT0.G, Matrix.diagonal,
            FiniteComparison.SplitRT0.massDiagonal, hp]
      · simp [he, hij, realMatrix, FiniteComparison.SplitRT0.G, Matrix.diagonal]
    · have hh : i ≠ j := fun h => hc (congrArg coefficientCell h)
      simp [flux_piece_elsewhere j (coefficientCell i) _ hc, dot, realMatrix,
        FiniteComparison.SplitRT0.G, Matrix.diagonal, hh]
  · intro c _ hc
    simp [flux_piece_elsewhere i c _ hc, dot]
  · simp

private theorem test_cell_gram (a b : Fin 24) (c : Child) :
    (∫ z in (box c).cell, dot (gradient (testPotential a c) z) (gradient (testPotential b c) z)) =
      (cellStiffness c.1 (testX a) (testX b) : ℝ) * cellMass c.2 (testY a) (testY b) +
        (cellMass c.1 (testX a) (testX b) : ℝ) * cellStiffness c.2 (testY a) (testY b) := by
  let nx (x : ℝ) := nodalPiece (testX a) c.1 x * nodalPiece (testX b) c.1 x
  let ny (y : ℝ) := nodalPiece (testY a) c.2 y * nodalPiece (testY b) c.2 y
  let dx (x : ℝ) := nodalSlope (testX a) c.1 x * nodalSlope (testX b) c.1 x
  let dy (y : ℝ) := nodalSlope (testY a) c.2 y * nodalSlope (testY b) c.2 y
  have he (z : ℂ) :
      dot (gradient (testPotential a c) z) (gradient (testPotential b c) z) =
        dx z.re * ny z.im + nx z.re * dy z.im := by
    simp only [dot, test_gradient_components, dx, dy, nx, ny]
    ring
  have hdx : Continuous dx := (nodalSlope_smooth _ _).continuous.mul (nodalSlope_smooth _ _).continuous
  have hdy : Continuous dy := (nodalSlope_smooth _ _).continuous.mul (nodalSlope_smooth _ _).continuous
  have hnx : Continuous nx := (nodalPiece_smooth _ _).continuous.mul (nodalPiece_smooth _ _).continuous
  have hny : Continuous ny := (nodalPiece_smooth _ _).continuous.mul (nodalPiece_smooth _ _).continuous
  have hx : Integrable (fun z : ℂ => dx z.re * ny z.im) (volume.restrict (box c).cell) :=
    (box c).integrable_cell
      (((hdx.comp Complex.continuous_re).mul (hny.comp Complex.continuous_im)).continuousOn)
  have hy : Integrable (fun z : ℂ => nx z.re * dy z.im) (volume.restrict (box c).cell) :=
    (box c).integrable_cell
      (((hnx.comp Complex.continuous_re).mul (hdy.comp Complex.continuous_im)).continuousOn)
  calc
    _ = ∫ z in (box c).cell, dx z.re * ny z.im + nx z.re * dy z.im :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = (∫ z in (box c).cell, dx z.re * ny z.im) +
        (∫ z in (box c).cell, nx z.re * dy z.im) := integral_add hx hy
    _ = _ := by
      rw [cell_product_integral c dx ny, cell_product_integral c nx dy]
      simp only [dx, dy, nx, ny, slope_pair_integral, nodal_pair_integral]

private theorem stiffness_entry (a b : Fin 24) :
    FiniteComparison.SplitRT0.S a b = ∑ c : Child,
      (cellStiffness c.1 (testX a) (testX b) * cellMass c.2 (testY a) (testY b) +
        cellMass c.1 (testX a) (testX b) * cellStiffness c.2 (testY a) (testY b)) := by
  let kx (c : Fin 2) := cellStiffness c (testX a) (testX b)
  let ky (c : Fin 2) := cellStiffness c (testY a) (testY b)
  let mx (c : Fin 2) := cellMass c (testX a) (testX b)
  let my (c : Fin 2) := cellMass c (testY a) (testY b)
  change (kx 0 + kx 1) * (my 0 + my 1) + (mx 0 + mx 1) * (ky 0 + ky 1) =
    ∑ c : Child, (kx c.1 * my c.2 + mx c.1 * ky c.2)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

/-- The tensor stiffness matrix is the Gram matrix of the actual cellwise gradients. -/
theorem test_stiffness (a b : Fin 24) :
    realMatrix FiniteComparison.SplitRT0.S a b = ⟪testGrad a, testGrad b⟫_ℝ := by
  simp only [testGrad, TargetGap.inner_field, test_cell_gram]
  change ((FiniteComparison.SplitRT0.S a b : ℚ) : ℝ) = _
  rw [stiffness_entry]
  push_cast
  rfl

private def cellCoupling (i : Fin 24) (c : Child) (m : Fin 4) : ℚ :=
  let mx := onCell c.1 (testX i)
  let my := onCell c.2 (testY i)
  match m.val with
  | 0 => mx slopeMean * my nodalMean
  | 1 => mx centeredSlopeMean * my nodalMean
  | 2 => mx nodalMean * my slopeMean
  | _ => mx nodalMean * my centeredSlopeMean

private theorem coupling_on_cell (i : Fin 24) (c : Child) (m : Fin 4) :
    (∫ z in (box c).cell, dot (gradient (testPotential i c) z) (fluxOnCell c m z)) =
      (cellCoupling i c m : ℝ) := by
  fin_cases m
  · simpa [test_gradient_components, dot, fluxOnCell, cellCoupling, nodal_integral, slope_integral]
      using cell_product_integral c (nodalSlope (testX i) c.1) (nodalPiece (testY i) c.2)
  · calc
      _ = ∫ z in (box c).cell, (nodalSlope (testX i) c.1 z.re * centeredCoordinate c.1 z.re) *
          nodalPiece (testY i) c.2 z.im := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by
          simp [test_gradient_components, fluxOnCell, dot]
          ring)
      _ = _ := by
        rw [cell_product_integral c
          (fun x => nodalSlope (testX i) c.1 x * centeredCoordinate c.1 x)
          (nodalPiece (testY i) c.2), centered_slope_integral, nodal_integral]
        simp [cellCoupling]
  · simpa [test_gradient_components, dot, fluxOnCell, cellCoupling, nodal_integral, slope_integral]
      using cell_product_integral c (nodalPiece (testX i) c.1) (nodalSlope (testY i) c.2)
  · calc
      _ = ∫ z in (box c).cell, nodalPiece (testX i) c.1 z.re *
          (nodalSlope (testY i) c.2 z.im * centeredCoordinate c.2 z.im) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by
          simp [test_gradient_components, fluxOnCell, dot]
          ring)
      _ = _ := by
        rw [cell_product_integral c (nodalPiece (testX i) c.1)
          (fun y => nodalSlope (testY i) c.2 y * centeredCoordinate c.2 y),
          nodal_integral, centered_slope_integral]
        simp [cellCoupling]

/-- The rational coupling matrix pairs the gradient fields with the broken flux basis. -/
theorem test_flux_coupling (i : Fin 24) (j : Fin 16) :
    realMatrix FiniteComparison.SplitRT0.B i j = ⟪testGrad i, fluxBasis j⟫_ℝ := by
  simp only [testGrad, fluxBasis, fluxField, TargetGap.inner_field]
  rw [Finset.sum_eq_single (coefficientCell j)]
  · simp_rw [flux_piece_at j]
    exact (coupling_on_cell i (coefficientCell j) (coefficientMode j)).symm
  · intro c _ hc
    simp [flux_piece_elsewhere j c _ hc, dot]
  · simp

/-- The exact rational certificate applies to the physical half-square RT₀ and Q₂ fields. -/
theorem realizesMoments : RealizesMoments fluxBasis testGrad :=
  ⟨flux_mass, test_stiffness, test_flux_coupling⟩

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
