import Navier.HangingFaceFlux.RepairContract.TargetGap.Fields

/-! Exact physical moments of a cubic on each horizontal half-interval. -/

open MeasureTheory Set

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (Square dot)

noncomputable section

def cubic (r : ℝ) : ℝ := r*(1-r)*(r-1/2)
/-- The derivative with respect to physical x, where `r = 2(x − left)`. -/
def cubicDx (r : ℝ) : ℝ := -6*r^2 + 6*r - 1

def shape (y : ℝ) : ℝ := y*(1-y)
def slope (y : ℝ) : ℝ := 1-2*y

/-- Integrate in the horizontal coordinate first on the actual physical cell. -/
theorem cell_iterated (i j : Fin 2) (f : ℂ → ℝ) (hf : Continuous f) :
    (∫ z in (box (i,j)).cell, f z) =
      ∫ y in lo j..hi j, ∫ x in lo i..hi i, f ⟨x,y⟩ := by
  have ord (k : Fin 2) : lo k ≤ hi k := by unfold hi; linarith
  let g := fun p : ℝ × ℝ => f ⟨p.1, p.2⟩
  have hg : Continuous g := hf.comp Complex.equivRealProdCLM.symm.continuous
  change (∫ z in Ioc (lo i) (hi i) ×ℂ Ioc (lo j) (hi j), f z) = _
  rw [RectGrid.integral_reProdIm_eq_prod, intervalIntegral.integral_of_le (ord j)]
  simp_rw [intervalIntegral.integral_of_le (ord i)]
  change (∫ xy in _ ×ˢ _, g xy ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_symm g (by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

private theorem normalize_x (i : Fin 2) (f : ℝ → ℝ) :
    (∫ x in lo i..hi i, f (2*(x-lo i))) = (1/2) * ∫ r : ℝ in 0..1, f r := by
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_comp_mul_sub f (by norm_num : (2:ℝ) ≠ 0)]
  simp [hi, smul_eq_mul, mul_add]

/-- One linear functional suffices for all the degree-six polynomials below. -/
private theorem int6 (a b c d e f g : ℝ) :
    (∫ r : ℝ in 0..1, a + b*r^1 + c*r^2 + d*r^3 + e*r^4 + f*r^5 + g*r^6) =
      a + b/2 + c/3 + d/4 + e/5 + f/6 + g/7 := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

private theorem pair_ref (a b c d e k w : ℝ) :
    (∫ r : ℝ in 0..1, (a + b*r + c*r^2)*(cubic r*k) + (d+e*r)*(-cubicDx r*w)) =
      (b+c)*k/120 := by
  calc
    _ = ∫ r : ℝ in 0..1, d*w + (-a*k/2+(e-6*d)*w)*r^1 +
        ((3*a-b)*k/2+(6*d-6*e)*w)*r^2 + ((-a+3*b/2-c/2)*k+6*e*w)*r^3 +
        ((-b+3*c/2)*k)*r^4 + (-c*k)*r^5 + 0*r^6 := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp [cubic, cubicDx]
      ring
    _ = _ := by rw [int6]; ring

private theorem energy_ref (k w : ℝ) :
    (∫ r : ℝ in 0..1, (cubic r * k)^2 + (-cubicDx r*w)^2) = k^2/840 + w^2/5 := by
  calc
    _ = ∫ r : ℝ in 0..1, w^2 + (-12*w^2)*r^1 + (k^2/4+48*w^2)*r^2 +
        (-3*k^2/2-72*w^2)*r^3 + (13*k^2/4+36*w^2)*r^4 + (-3*k^2)*r^5 + k^2*r^6 := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp [cubic, cubicDx]
      ring
    _ = _ := by rw [int6]; ring

/-- A piecewise polynomial solenoidal test, the curl of `cubic r * shape y`. -/
def witness (c : Child) (z : ℂ) : ℂ :=
  let r := 2*(z.re-lo c.1)
  ⟨cubic r * slope z.im, -cubicDx r * shape z.im⟩

theorem pair_x (p : RT1) (i : Fin 2) (j : Fin 2) (y : ℝ) :
    (∫ x in lo i..hi i, dot (p.eval (lo i) ⟨x,y⟩) (witness (i,j) ⟨x,y⟩)) =
      ((p.eval (lo i) ⟨hi i,y⟩).re - (p.eval (lo i) ⟨lo i,y⟩).re)*slope y/240 := by
  let a := fun n => (p.a n).1 + (p.a n).2*y
  let b := fun n => (p.b n).1 + (p.b n).2.1*y + (p.b n).2.2*y^2
  let f := fun r => (a 0+a 1*r+a 2*r^2)*(cubic r*slope y)+(b 0+b 1*r)*(-cubicDx r*shape y)
  change (∫ x in lo i..hi i, f (2*(x-lo i))) = _
  rw [normalize_x]
  dsimp only [f]
  rw [pair_ref]
  dsimp [a, RT1.eval, hi]
  ring

theorem energy_x (i j : Fin 2) (y : ℝ) :
    (∫ x in lo i..hi i, ‖witness (i,j) ⟨x,y⟩‖^2) =
      (slope y^2/840 + shape y^2/5)/2 := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
  change (∫ x in lo i..hi i, (fun r => (cubic r*slope y)^2 + (-cubicDx r*shape y)^2)
    (2*(x-lo i))) = _
  rw [normalize_x i (fun r => (cubic r*slope y)^2 + (-cubicDx r*shape y)^2), energy_ref]
  ring

theorem split_y (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ y in lo 0..hi 0, f y) + (∫ y in lo 1..hi 1, f y) = ∫ y : ℝ in 0..1, f y := by
  norm_num [lo, hi]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem boundary_moment : (∫ y : ℝ in 0..1, datum y * slope y/240) = -1/1440 := by
  calc
    _ = ∫ y : ℝ in 0..1, -1/480 + (1/120)*y^1 + (-1/120)*y^2 + 0*y^3 + 0*y^4 + 0*y^5 + 0*y^6 := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [datum, slope]
      ring
    _ = _ := by rw [int6]; norm_num

theorem half_test_energy : (∫ y : ℝ in 0..1, (slope y^2/840 + shape y^2/5)/2) = 89/25200 := by
  calc
    _ = ∫ y : ℝ in 0..1, 1/1680 + (-1/420)*y^1 + (1/420+1/10)*y^2 + (-1/5)*y^3 +
        (1/10)*y^4 + 0*y^5 + 0*y^6 := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [slope, shape]
      ring
    _ = _ := by rw [int6]; norm_num

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
