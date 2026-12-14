import Navier.FreeSurfaceResponseCurl.GraphKinetic.Calculus
import Navier.FreeSurfaceResponseCurl.Transport.Balance

/-! Periodic Cartesian divergence on a column with a graph-shaped top. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization MeasureTheory Set Transport
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The physical depth integral, with no reference-depth normalization. -/
def columnIntegral (p : Parameters) (eta : Horizontal → ℝ) (f : SlabScalar) (x : Horizontal) : ℝ :=
  ∫ z in -p.physical.1.depth..eta x, f z x

/-- A physical depth integral per unit horizontal area of one period cell. -/
def columnMean (p : Parameters) (eta : Horizontal → ℝ) (f : SlabScalar) : ℝ :=
  normalizedMean p (columnIntegral p eta f)

theorem value_continuous {f : SlabScalar} (hf : Continuous (packed f))
    {height : Horizontal → ℝ} (hh : Continuous height) :
    Continuous (fun x => f (height x) x) := by
  have h := hf.comp (show Continuous (fun x : Horizontal => position (height x) x) by
    unfold position
    fun_prop)
  simpa only [Function.comp_def, packed_position] using h

theorem columnIntegral_continuous (p : Parameters) {eta : Horizontal → ℝ} {f : SlabScalar}
    (heta : Continuous eta) (hf : Continuous (packed f)) : Continuous (columnIntegral p eta f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ heta
  have h := hf.comp (show Continuous (fun q : Horizontal × ℝ => position q.2 q.1) by
    unfold position
    fun_prop)
  change Continuous (fun q : Horizontal × ℝ => f q.2 q.1)
  simpa only [Function.comp_def, packed_position] using h

theorem depth_continuous {f : SlabScalar} (hf : Continuous (packed f)) (x : Horizontal) :
    Continuous (fun z => f z x) := by
  have h := hf.comp (show Continuous (fun z : ℝ => position z x) by unfold position; fun_prop)
  simpa only [Function.comp_def, packed_position] using h

theorem normalizedMean_add (p : Parameters) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    normalizedMean p (fun x => f x + g x) = normalizedMean p f + normalizedMean p g :=
  patchMean_add (hf.comp (by fun_prop)) (hg.comp (by fun_prop))

theorem normalizedMean_const_mul (p : Parameters) (c : ℝ) (f : Horizontal → ℝ) :
    normalizedMean p (fun x => c * f x) = c * normalizedMean p f :=
  patchMean_smul c _

theorem normalizedMean_sub (p : Parameters) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    normalizedMean p (fun x => f x - g x) = normalizedMean p f - normalizedMean p g := by
  simp only [sub_eq_add_neg]
  rw [normalizedMean_add p hf hg.neg]
  simpa using normalizedMean_const_mul p (-1) g

theorem columnMean_add (p : Parameters) {eta : Horizontal → ℝ} {f g : SlabScalar}
    (heta : Continuous eta) (hf : Continuous (packed f)) (hg : Continuous (packed g)) :
    columnMean p eta (fun z x => f z x + g z x) = columnMean p eta f + columnMean p eta g := by
  have sum (x : Horizontal) : columnIntegral p eta (fun z y => f z y + g z y) x =
      columnIntegral p eta f x + columnIntegral p eta g x :=
    intervalIntegral.integral_add ((depth_continuous hf x).intervalIntegrable _ _)
      ((depth_continuous hg x).intervalIntegrable _ _)
  unfold columnMean
  rw [show columnIntegral p eta (fun z y => f z y + g z y) = _ from funext sum]
  exact normalizedMean_add p (columnIntegral_continuous p heta hf) (columnIntegral_continuous p heta hg)

theorem normalizedMean_nonneg (p : Parameters) {f : Horizontal → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ normalizedMean p f := by
  unfold normalizedMean patchMean
  apply mul_nonneg (inv_nonneg.mpr period_pos.le)
  apply intervalIntegral.integral_nonneg period_pos.le
  intro u _
  apply mul_nonneg (inv_nonneg.mpr period_pos.le)
  exact intervalIntegral.integral_nonneg period_pos.le fun v _ => hf _

theorem columnMean_nonneg (p : Parameters) {eta : Horizontal → ℝ} {f : SlabScalar}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) (hf : ∀ z x, 0 ≤ f z x) :
    0 ≤ columnMean p eta f :=
  normalizedMean_nonneg p fun x => intervalIntegral.integral_nonneg (wet x) fun z _ => hf z x

theorem derivative_smooth {f : SlabScalar} (hf : ContDiff ℝ ∞ (packed f)) (j : Fin 3) :
    ContDiff ℝ ∞ (packed fun z x => derivative f j z x) := by
  rw [packed_derivative]
  exact coordinateDerivative_smooth hf j

theorem derivative_horizontal_hasDerivAt {f : SlabScalar} (hf : Differentiable ℝ (packed f))
    (z : ℝ) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => f z (x + t • Pi.single j 1)) (derivative f j.castSucc z x) 0 := by
  have d := coordinateDerivative_hasDerivAt hf j.castSucc (position z x)
  have line (t : ℝ) : position z (x + t • Pi.single j 1) = position z x + t • axisVector j.castSucc := by
    fin_cases j <;> simp [position, axisVector, Matrix.cons_val_one, Prod.smul_mk, Prod.mk_add_mk]
  simpa only [← line, packed_position, derivative] using d

theorem derivative_vertical_hasDerivAt {f : SlabScalar} (hf : Differentiable ℝ (packed f))
    (z : ℝ) (x : Horizontal) :
    HasDerivAt (fun t : ℝ => f t x) (derivative f 2 z x) z := by
  have line : HasDerivAt (fun t : ℝ => position t x) (axisVector 2) z := by
    change HasDerivAt (fun t : ℝ => ((x 0, x 1), t)) ((0 : ℝ × ℝ), 1) z
    exact (hasDerivAt_const z (x 0, x 1)).prodMk (hasDerivAt_id' z)
  have h := (hf (position z x)).hasFDerivAt.comp_hasDerivAt z line
  change HasDerivAt (fun t : ℝ => packed f (position t x)) (derivative f 2 z x) z at h
  simpa only [packed_position] using h

theorem horizontalPartial_smooth {f : Horizontal → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 2) : ContDiff ℝ ∞ (fun x => horizontalPartial f x j) := by
  have lift : ContDiff ℝ ∞ (packed fun _ x => f x) := by
    unfold packed
    apply hf.comp
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have eq (x : Horizontal) : horizontalPartial f x j = derivative (fun _ y => f y) j.castSucc 0 x :=
    (GraphFlux.horizontalPartial_hasDerivAt (hf.differentiable (by simp)) x j).unique
      (derivative_horizontal_hasDerivAt (lift.differentiable (by simp)) 0 x j)
  simp_rw [eq]
  have h := (derivative_smooth lift j.castSucc).comp
    (show ContDiff ℝ ∞ (fun x : Horizontal => position 0 x) by unfold position; fun_prop)
  simpa only [Function.comp_def, packed_position] using h

/-- Leibniz differentiation in a horizontal direction, including the sloping top. -/
theorem columnIntegral_horizontal_hasDerivAt (p : Parameters) {eta : Horizontal → ℝ}
    {f : SlabScalar} (heta : ContDiff ℝ ∞ eta) (hf : ContDiff ℝ ∞ (packed f))
    (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => columnIntegral p eta f (x + t • Pi.single j 1))
      (columnIntegral p eta (fun z y => derivative f j.castSucc z y) x +
        f (eta x) x * horizontalPartial eta x j) 0 := by
  let line (t : ℝ) := x + t • Pi.single j 1
  have cline : Continuous (fun q : ℝ × ℝ => position q.2 (line q.1)) := by
    unfold position line
    fun_prop
  have derivatives (t z : ℝ) :
      HasDerivAt (fun s => f z (line s)) (derivative f j.castSucc z (line t)) t := by
    have shift (s : ℝ) : line t + (s - t) • Pi.single j 1 = line s := by
      dsimp only [line]
      rw [add_assoc, ← add_smul]
      ring_nf
    have d := (derivative_horizontal_hasDerivAt (hf.differentiable (by simp)) z (line t) j).comp_of_eq
      t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def, shift, mul_one] using d
  have d := movingInterval_hasDerivAt (a := -p.physical.1.depth)
    (f := fun t z => f z (line t)) (ft := fun t z => derivative f j.castSucc z (line t))
    (show Continuous (Function.uncurry (fun t z => f z (line t))) by
      change Continuous (fun q : ℝ × ℝ => f q.2 (line q.1))
      simpa only [Function.comp_def, packed_position] using hf.continuous.comp cline)
    (show Continuous (Function.uncurry (fun t z => derivative f j.castSucc z (line t))) by
      change Continuous (fun q : ℝ × ℝ => derivative f j.castSucc q.2 (line q.1))
      simpa only [Function.comp_def, packed_position] using
        (derivative_smooth hf j.castSucc).continuous.comp cline)
    derivatives (heta.continuous.comp (by fun_prop : Continuous (fun t : ℝ => x + t • Pi.single j 1)))
    (GraphFlux.horizontalPartial_hasDerivAt (heta.differentiable (by simp)) x j)
  simpa [line, columnIntegral] using d

private theorem normalizedMean_eq_horizontalIntegral (p : Parameters) {f : Horizontal → ℝ}
    (hf : Continuous f) : normalizedMean p f = FreeSurfaceTriadGreen.horizontalIntegral
      (fun xy => f (p.fundamental⁻¹ • (![xy.1, xy.2] : Horizontal))) := by
  have c : Continuous (fun xy : ℝ × ℝ => f (p.fundamental⁻¹ • (![xy.1, xy.2] : Horizontal))) :=
    hf.comp (by fun_prop)
  rw [FreeSurfaceTriadMoments.horizontalIntegral_eq_patchMean _ c]
  have rebuild (x : Horizontal) : (![x 0, x 1] : Horizontal) = x := by
    funext j
    fin_cases j <;> rfl
  simp only [normalizedMean, rebuild]

private theorem normalizedMean_direction_zero (p : Parameters) {g d : Horizontal → ℝ}
    (hd : Continuous d) (j : Fin 2)
    (directional : ∀ x, HasDerivAt (fun t : ℝ => g (x + t • Pi.single j 1)) (d x) 0)
    (periodic : ∀ x, g (x + p.period • Pi.single j 1) = g x) : normalizedMean p d = 0 := by
  let k := p.fundamental⁻¹
  let line (t y : ℝ) : Horizontal := k • (if j = 0 then ![t, y] else ![y, t])
  have periodScale : k * period = p.period := by
    have h : p.fundamental * p.period = period := by simpa [period] using p.turn_coordinate 1
    dsimp only [k]
    rw [← h, ← mul_assoc, inv_mul_cancel₀ p.fundamental_pos.ne', one_mul]
  have shift (s t y : ℝ) : line t y + (k * (s - t)) • Pi.single j 1 = line s y := by
    funext i
    fin_cases j <;> fin_cases i <;> simp [line, Pi.smul_apply, smul_eq_mul] <;> ring
  have endpoints (y : ℝ) : g (line period y) = g (line 0 y) := by
    rw [← shift period 0 y, sub_zero, periodScale, periodic]
  have integral (y : ℝ) : (∫ t in Icc (0 : ℝ) period, d (line t y)) = 0 := by
    have diff (t : ℝ) : HasDerivAt (fun s => g (line s y)) (k * d (line t y)) t := by
      have h := (directional (line t y)).comp_of_eq t (((hasDerivAt_id' t).sub_const t).const_mul k)
        (by simp)
      have shift' (s : ℝ) : line t y + ((s - t) * k) • Pi.single j 1 = line s y := by
        rw [mul_comm (s - t), shift]
      simpa only [Function.comp_def, shift', one_mul, mul_comm k] using h
    have cont : Continuous (fun t => k * d (line t y)) := by
      apply Continuous.const_mul
      apply hd.comp
      fin_cases j <;> simp [line] <;> fun_prop
    have mean := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => diff t)
      (cont.intervalIntegrable 0 period)
    rw [intervalIntegral.integral_of_le period_pos.le, ← integral_Icc_eq_integral_Ioc,
      integral_const_mul, endpoints, sub_self] at mean
    exact (mul_eq_zero.mp mean).resolve_left (inv_ne_zero p.fundamental_pos.ne')
  have hc : Continuous (fun xy : ℝ × ℝ => d (k • (![xy.1, xy.2] : Horizontal))) := hd.comp (by fun_prop)
  rw [normalizedMean_eq_horizontalIntegral p hd, FreeSurfaceTriadGreen.horizontalIntegral]
  have hint := FreeSurfaceTriadGreen.horizontal_continuous_integrable hc
  fin_cases j
  · rw [FreeSurfaceTriadGreen.horizontalMeasure, integral_prod_symm _ hint]
    change period ^ (-2 : ℤ) * (∫ y in Icc 0 period, ∫ t in Icc 0 period, d (line t y)) = 0
    simp [integral]
  · rw [FreeSurfaceTriadGreen.horizontalMeasure, integral_prod _ hint]
    change period ^ (-2 : ℤ) * (∫ y in Icc 0 period, ∫ t in Icc 0 period, d (line t y)) = 0
    simp [integral]

/-- A horizontal Cartesian derivative gives the negative slope contribution
at the moving top after averaging over the periodic sides. -/
theorem columnMean_horizontal_boundary (p : Parameters) {eta : Horizontal → ℝ}
    {f : SlabScalar} (heta : ContDiff ℝ ∞ eta) (hf : ContDiff ℝ ∞ (packed f)) (j : Fin 2)
    (periodicEta : ∀ x, eta (x + p.period • Pi.single j 1) = eta x)
    (periodicF : ∀ z x, f z (x + p.period • Pi.single j 1) = f z x) :
    columnMean p eta (fun z x => derivative f j.castSucc z x) =
      -normalizedMean p (fun x => f (eta x) x * horizontalPartial eta x j) := by
  have cont := columnIntegral_continuous p heta.continuous (derivative_smooth hf j.castSucc).continuous
  have top : Continuous (fun x => f (eta x) x * horizontalPartial eta x j) :=
    (value_continuous hf.continuous heta.continuous).mul (horizontalPartial_smooth heta j).continuous
  have zero := normalizedMean_direction_zero p (cont.add top) j
    (columnIntegral_horizontal_hasDerivAt p heta hf · j)
    (fun x => by simp only [columnIntegral, periodicEta, periodicF])
  change normalizedMean p (fun x => columnIntegral p eta (fun z y => derivative f j.castSucc z y) x +
    f (eta x) x * horizontalPartial eta x j) = 0 at zero
  rw [normalizedMean_add p cont top] at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- The vertical Cartesian derivative gives the upward flux at the top
minus the upward flux at the fixed bed. -/
theorem columnMean_vertical_boundary (p : Parameters) {eta : Horizontal → ℝ}
    {f : SlabScalar} (heta : Continuous eta) (hf : ContDiff ℝ ∞ (packed f)) :
    columnMean p eta (fun z x => derivative f 2 z x) =
      normalizedMean p (fun x => f (eta x) x) - normalizedMean p (f (-p.physical.1.depth)) := by
  have pointwise (x : Horizontal) : columnIntegral p eta (fun z y => derivative f 2 z y) x =
      f (eta x) x - f (-p.physical.1.depth) x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => derivative_vertical_hasDerivAt (hf.differentiable (by simp)) z x)
      ((depth_continuous (derivative_smooth hf 2).continuous x).intervalIntegrable _ _)
  unfold columnMean
  rw [show columnIntegral p eta (fun z y => derivative f 2 z y) = _ from funext pointwise]
  exact normalizedMean_sub p (value_continuous hf.continuous heta)
    (value_continuous hf.continuous continuous_const)

theorem graphFlux_continuous {f : SlabVelocity} {eta : Horizontal → ℝ}
    (heta : ContDiff ℝ ∞ eta) (hf : ∀ i, Continuous (packed fun z x => f z x i)) :
    Continuous (GraphFlux.graphFlux f eta) := by
  unfold GraphFlux.graphFlux
  exact (value_continuous (hf 2) heta.continuous).sub (continuous_finsetSum _ fun j _ =>
    (value_continuous (hf j.castSucc) heta.continuous).mul (horizontalPartial_smooth heta j).continuous)

/-- Periodic divergence theorem for a moving Cartesian column, with its
surface normal carrying the graph area factor. -/
theorem columnMean_divergence (p : Parameters) {eta : Horizontal → ℝ} {f : SlabVelocity}
    (heta : ContDiff ℝ ∞ eta) (hf : SmoothVelocity f)
    (periodicEta : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (periodicF : ∀ z x i j, f z (x + p.period • Pi.single j 1) i = f z x i) :
    columnMean p eta (fun z x => ∑ j, derivative (fun d y => f d y j) j z x) =
      normalizedMean p (GraphFlux.graphFlux f eta) -
        normalizedMean p (fun x => f (-p.physical.1.depth) x 2) := by
  let a (j : Fin 3) : SlabScalar := fun z x => derivative (fun d y => f d y j) j z x
  let b (j : Fin 2) (x : Horizontal) := f (eta x) x j.castSucc * horizontalPartial eta x j
  have ha (j : Fin 3) : Continuous (packed (a j)) := (derivative_smooth (hf j) j).continuous
  have hb (j : Fin 2) : Continuous (b j) :=
    (value_continuous (hf j.castSucc).continuous heta.continuous).mul (horizontalPartial_smooth heta j).continuous
  have htop := value_continuous (hf 2).continuous heta.continuous
  have boundary (j : Fin 2) : columnMean p eta (a j.castSucc) = -normalizedMean p (b j) :=
    columnMean_horizontal_boundary p heta (hf j.castSucc) j (periodicEta · j) (fun z x => periodicF z x j.castSucc j)
  simp only [Fin.sum_univ_three]
  change columnMean p eta (fun z x => a 0 z x + a 1 z x + a 2 z x) = _
  have h01 : Continuous (packed fun z x => a 0 z x + a 1 z x) := (ha 0).add (ha 1)
  rw [columnMean_add p heta.continuous h01 (ha 2),
    columnMean_add p heta.continuous (ha 0) (ha 1)]
  have h0 : columnMean p eta (a 0) = -normalizedMean p (b 0) := boundary 0
  have h1 : columnMean p eta (a 1) = -normalizedMean p (b 1) := boundary 1
  rw [h0, h1]
  change _ + columnMean p eta (fun z x => derivative (fun d y => f d y 2) 2 z x) = _
  rw [columnMean_vertical_boundary p heta.continuous (hf 2)]
  unfold GraphFlux.graphFlux
  simp only [Fin.sum_univ_two]
  have hB : Continuous (fun x => b 0 x + b 1 x) := (hb 0).add (hb 1)
  change _ = normalizedMean p (fun x => f (eta x) x 2 - (b 0 x + b 1 x)) - _
  rw [normalizedMean_sub p htop hB, normalizedMean_add p (hb 0) (hb 1)]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
