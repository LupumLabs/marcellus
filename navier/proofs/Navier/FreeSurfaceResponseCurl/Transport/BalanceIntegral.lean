import Navier.FreeSurfaceResponseCurl.Transport.BalanceCalculus
import Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial
import Navier.Semantics.FreeSurfaceTriadMoments

/-! Periodic cancellation and boundary traces in the physical slab chart. -/

namespace Navier.FreeSurfaceResponseCurl.Transport

open Navier.FreeSurfaceResponse Navier.Semantics MeasureTheory Set
open FreeSurfaceHorizontalRealization
open FreeSurfaceTriadGreen hiding period period_pos
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Average over one horizontal period in each direction and the full reference depth. -/
def columnMean (p : Parameters) (f : SlabScalar) : ℝ :=
  p.physical.1.depth⁻¹ * ∫ z in -p.physical.1.depth..(0 : ℝ), normalizedMean p (f z)

private def slabChart (p : Parameters) (q : SlabPoint) : SlabPoint :=
  let h := p.physical.1.depth
  ((p.fundamental⁻¹ * q.1.1, p.fundamental⁻¹ * q.1.2), h * q.2 - h)

private theorem slabChart_continuous (p : Parameters) : Continuous (slabChart p) := by
  unfold slabChart
  fun_prop

private theorem chartHorizontal_eq (p : Parameters) {f : SlabScalar}
    (hf : Continuous (packed f)) (r : ℝ) :
    horizontalIntegral (fun xy => packed f (slabChart p (xy, r))) =
      normalizedMean p (f (p.physical.1.depth * r - p.physical.1.depth)) := by
  have smooth : Continuous (fun xy : ℝ × ℝ => packed f (slabChart p (xy, r))) :=
    (hf.comp (slabChart_continuous p)).comp (continuous_id.prodMk continuous_const)
  rw [FreeSurfaceTriadMoments.horizontalIntegral_eq_patchMean _ smooth]
  apply congrArg patchMean
  funext x
  dsimp only [packed, slabChart]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem slabIntegral_chart_eq (p : Parameters) {f : SlabScalar}
    (hf : Continuous (packed f)) : slabIntegral (packed f ∘ slabChart p) = columnMean p f := by
  rw [slabIntegral, slabMeasure, integral_prod_symm _ (continuous_integrable (hf.comp (slabChart_continuous p))),
    ← integral_const_mul]
  change (∫ r in Icc (0 : ℝ) 1, horizontalIntegral (fun xy => packed f (slabChart p (xy, r)))) = _
  simp_rw [chartHorizontal_eq p hf]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact Stretching.CellPolynomial.normalizedDepthIntegral_eq_physical
    (fun z => normalizedMean p (f z)) p.physical.2.depth

theorem columnMean_sub (p : Parameters) {f g : SlabScalar}
    (hf : Continuous (packed f)) (hg : Continuous (packed g)) :
    columnMean p (fun z x => f z x - g z x) = columnMean p f - columnMean p g := by
  have hsub : Continuous (packed fun z x => f z x - g z x) := hf.sub hg
  rw [← slabIntegral_chart_eq p hsub, ← slabIntegral_chart_eq p hf, ← slabIntegral_chart_eq p hg]
  change slabIntegral (fun q => (packed f ∘ slabChart p) q - (packed g ∘ slabChart p) q) = _
  simp only [slabIntegral, integral_sub (continuous_integrable (hf.comp (slabChart_continuous p)))
    (continuous_integrable (hg.comp (slabChart_continuous p))), mul_sub]

theorem columnMean_sum {ι : Type} [Fintype ι] (p : Parameters) (f : ι → SlabScalar)
    (hf : ∀ i, Continuous (packed (f i))) :
    columnMean p (fun z x => ∑ i, f i z x) = ∑ i, columnMean p (f i) := by
  have hc : Continuous (packed fun z x => ∑ i, f i z x) := continuous_finsetSum _ (fun i _ => hf i)
  rw [← slabIntegral_chart_eq p hc]
  simp_rw [← slabIntegral_chart_eq p (hf _)]
  exact slabIntegral_sum _ (fun i => (hf i).comp (slabChart_continuous p))

private def chartScalar (p : Parameters) (f : SlabScalar) (hf : ContDiff ℝ ∞ (packed f)) : ScalarC1 where
  value := packed f ∘ slabChart p
  dx q := p.fundamental⁻¹ * coordinateDerivative (packed f) 0 (slabChart p q)
  dy q := p.fundamental⁻¹ * coordinateDerivative (packed f) 1 (slabChart p q)
  dr q := p.physical.1.depth * coordinateDerivative (packed f) 2 (slabChart p q)
  continuous_value := hf.continuous.comp (slabChart_continuous p)
  continuous_dx := ((coordinateDerivative_smooth hf 0).continuous.comp (slabChart_continuous p)).const_mul _
  continuous_dy := ((coordinateDerivative_smooth hf 1).continuous.comp (slabChart_continuous p)).const_mul _
  continuous_dr := ((coordinateDerivative_smooth hf 2).continuous.comp (slabChart_continuous p)).const_mul _
  derivative_x x y r := by
    have line : HasDerivAt (fun t => slabChart p ((t, y), r)) (p.fundamental⁻¹ • axisVector 0) x := by
      convert ((((hasDerivAt_id' x).const_mul p.fundamental⁻¹).prodMk
        (hasDerivAt_const x (p.fundamental⁻¹ * y))).prodMk
        (hasDerivAt_const x (p.physical.1.depth * r - p.physical.1.depth))) using 1 <;> simp [slabChart, axisVector]
    have d := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x line
    simpa only [Function.comp_def, coordinateDerivative, map_smul, smul_eq_mul] using d
  derivative_y x y r := by
    have line : HasDerivAt (fun t => slabChart p ((x, t), r)) (p.fundamental⁻¹ • axisVector 1) y := by
      convert (((hasDerivAt_const y (p.fundamental⁻¹ * x)).prodMk
        ((hasDerivAt_id' y).const_mul p.fundamental⁻¹)).prodMk
        (hasDerivAt_const y (p.physical.1.depth * r - p.physical.1.depth))) using 1 <;> simp [slabChart, axisVector]
    have d := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt y line
    simpa only [Function.comp_def, coordinateDerivative, map_smul, smul_eq_mul] using d
  derivative_r x y r := by
    have line : HasDerivAt (fun t => slabChart p ((x, y), t)) (p.physical.1.depth • axisVector 2) r := by
      convert ((hasDerivAt_const r (p.fundamental⁻¹ * x, p.fundamental⁻¹ * y)).prodMk
        (((hasDerivAt_id' r).const_mul p.physical.1.depth).sub_const p.physical.1.depth)) using 1 <;> simp [slabChart, axisVector]
    have d := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r line
    simpa only [Function.comp_def, coordinateDerivative, map_smul, smul_eq_mul] using d

private theorem slabIntegral_chart_derivative (p : Parameters) {f : SlabScalar}
    (hf : ContDiff ℝ ∞ (packed f)) (j : Fin 3) (c : ℝ) :
    slabIntegral (fun q => c * coordinateDerivative (packed f) j (slabChart p q)) =
      c * columnMean p (fun z x => derivative f j z x) := by
  have hd : Continuous (packed fun z x => derivative f j z x) := by
    rw [packed_derivative]
    exact (coordinateDerivative_smooth hf j).continuous
  rw [← slabIntegral_chart_eq p hd, packed_derivative]
  simp only [slabIntegral, Function.comp_apply, integral_const_mul]
  ring

private theorem period_chart_scale (p : Parameters) : p.fundamental⁻¹ * period = p.period := by
  have h : p.fundamental * p.period = period := by
    simpa only [period, mul_one] using p.turn_coordinate 1
  rw [← h, ← mul_assoc, inv_mul_cancel₀ p.fundamental_pos.ne', one_mul]

theorem columnMean_horizontal_derivative_zero (p : Parameters) {f : SlabScalar}
    (hf : ContDiff ℝ ∞ (packed f)) (j : Fin 2)
    (periodic : ∀ z x, f z (x + p.period • Pi.single j 1) = f z x) :
    columnMean p (fun z x => derivative f j.castSucc z x) = 0 := by
  let g := chartScalar p f hf
  have scaled : p.fundamental⁻¹ * columnMean p (fun z x => derivative f j.castSucc z x) = 0 := by
    rw [← slabIntegral_chart_derivative p hf j.castSucc]
    fin_cases j
    · apply g.integral_dx_zero
      intro x y r
      change packed f (slabChart p ((x + FreeSurfaceTriadGreen.period, y), r)) = _
      change f (p.physical.1.depth * r - p.physical.1.depth)
        ![p.fundamental⁻¹ * (x + period), p.fundamental⁻¹ * y] =
        f (p.physical.1.depth * r - p.physical.1.depth) ![p.fundamental⁻¹ * x, p.fundamental⁻¹ * y]
      rw [mul_add, period_chart_scale]
      convert periodic (p.physical.1.depth * r - p.physical.1.depth)
        ![p.fundamental⁻¹ * x, p.fundamental⁻¹ * y] using 2
      funext i
      fin_cases i <;> simp
    · apply g.integral_dy_zero
      intro x y r
      change packed f (slabChart p ((x, y + FreeSurfaceTriadGreen.period), r)) = _
      change f (p.physical.1.depth * r - p.physical.1.depth)
        ![p.fundamental⁻¹ * x, p.fundamental⁻¹ * (y + period)] =
        f (p.physical.1.depth * r - p.physical.1.depth) ![p.fundamental⁻¹ * x, p.fundamental⁻¹ * y]
      rw [mul_add, period_chart_scale]
      convert periodic (p.physical.1.depth * r - p.physical.1.depth)
        ![p.fundamental⁻¹ * x, p.fundamental⁻¹ * y] using 2
      funext i
      fin_cases i <;> simp
  exact (mul_eq_zero.mp scaled).resolve_left (inv_ne_zero p.fundamental_pos.ne')

theorem columnMean_vertical_derivative (p : Parameters) {f : SlabScalar}
    (hf : ContDiff ℝ ∞ (packed f)) :
    columnMean p (fun z x => derivative f 2 z x) =
      (normalizedMean p (f 0) - normalizedMean p (f (-p.physical.1.depth))) / p.physical.1.depth := by
  let g := chartScalar p f hf
  have htop : Continuous (fun xy : ℝ × ℝ => g.value (xy, 1)) :=
    g.continuous_value.comp (continuous_id.prodMk continuous_const)
  have hbed : Continuous (fun xy : ℝ × ℝ => g.value (xy, 0)) :=
    g.continuous_value.comp (continuous_id.prodMk continuous_const)
  have boundary : horizontalIntegral (fun xy => g.value (xy, 1) - g.value (xy, 0)) =
      normalizedMean p (f 0) - normalizedMean p (f (-p.physical.1.depth)) := by
    have split : horizontalIntegral (fun xy => g.value (xy, 1) - g.value (xy, 0)) =
        horizontalIntegral (fun xy => g.value (xy, 1)) - horizontalIntegral (fun xy => g.value (xy, 0)) := by
      simp only [horizontalIntegral, integral_sub (horizontal_continuous_integrable htop)
        (horizontal_continuous_integrable hbed), mul_sub]
    rw [split]
    change horizontalIntegral (fun xy => packed f (slabChart p (xy, 1))) -
      horizontalIntegral (fun xy => packed f (slabChart p (xy, 0))) = _
    rw [chartHorizontal_eq p hf.continuous, chartHorizontal_eq p hf.continuous]
    simp
  have integrated := g.integral_dr
  change slabIntegral (fun q => p.physical.1.depth * coordinateDerivative (packed f) 2 (slabChart p q)) = _
    at integrated
  rw [slabIntegral_chart_derivative p hf 2, boundary] at integrated
  exact (eq_div_iff p.physical.2.depth.ne').2 (by simpa only [mul_comm] using integrated)

end
end Navier.FreeSurfaceResponseCurl.Transport
