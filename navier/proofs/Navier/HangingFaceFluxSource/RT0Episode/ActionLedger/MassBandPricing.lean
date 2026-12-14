import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ChordTiming

/-! Rational mass-band prices for wet polynomial RT₀ cells in physical time. -/

open MeasureTheory Set Polynomial
open scoped BigOperators Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.MassBandPricing

open ChordTiming (value)

noncomputable section

/-- Integrate a rational polynomial by its coefficients on the unit interval. -/
def unitIntegral (p : ℚ[X]) : ℚ :=
  ∑ j ∈ p.support, p.coeff j / (j + 1 : ℕ)

/-- On the admitted band the geometric series parameter is in `[0, 7/8]`. -/
def massDefect (m : ℚ[X]) (a : ℚ) : ℚ[X] := 1 - m * C ((4 * a)⁻¹)

def reciprocalLower (m : ℚ[X]) (a : ℚ) (k : ℕ) : ℚ[X] :=
  (∑ j ∈ Finset.range k, massDefect m a ^ j) * C ((4 * a)⁻¹)

def reciprocalUpper (m : ℚ[X]) (a : ℚ) (k : ℕ) : ℚ[X] :=
  reciprocalLower m a k + C (8 / (4 * a)) * massDefect m a ^ k

def lowerPrice (q m : ℚ[X]) (a duration : ℚ) (k : ℕ) : ℚ :=
  unitIntegral (q * reciprocalLower m a k) / duration

def upperPrice (q m : ℚ[X]) (a duration : ℚ) (k : ℕ) : ℚ :=
  unitIntegral (q * reciprocalUpper m a k) / duration

/-- Polynomials for the four signed coordinate-normal quantities. -/
structure FacePolynomials where
  west : ℚ[X]
  east : ℚ[X]
  south : ℚ[X]
  north : ℚ[X]

def FacePolynomials.derivative (p : FacePolynomials) : FacePolynomials :=
  ⟨p.west.derivative, p.east.derivative, p.south.derivative, p.north.derivative⟩

def FacePolynomials.net (p : FacePolynomials) : ℚ[X] :=
  p.east - p.west + (p.north - p.south)

/-- The cell quadratic, computed in rational coefficients. -/
def FacePolynomials.quadratic (p : FacePolynomials) (side : ℚ) : ℚ[X] :=
  C (side ^ 4 / 3) * (p.west ^ 2 + p.west * p.east + p.east ^ 2 +
    p.south ^ 2 + p.south * p.north + p.north ^ 2)

/-- Candidate cell polynomials in a unit parameter with a rational physical duration. -/
structure CellPanel where
  mass : ℚ[X]
  cumulative : FacePolynomials
  duration : ℚ

def CellPanel.numerator (p : CellPanel) (side : ℚ) : ℚ[X] :=
  p.cumulative.derivative.quadratic side

/-- The rate of change of cell amount equals the negative outward flux. -/
def CellPanel.HasIncidence (p : CellPanel) (side : ℚ) : Prop :=
  p.mass.derivative = -(C side * p.cumulative.derivative.net)

/-- Admission is a positive rational band with both bounds certified over the closed leaf. -/
structure Admitted (m : ℚ[X]) (a : ℚ) : Prop where
  scale_pos : 0 < a
  between : ∀ s ∈ Icc (0 : ℝ) 1, (a : ℝ) / 2 ≤ value m s ∧ value m s ≤ 4 * (a : ℝ)

theorem Admitted.mass_pos {m : ℚ[X]} {a : ℚ} (h : Admitted m a) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 < value m s :=
  (half_pos (Rat.cast_pos.mpr h.scale_pos)).trans_le (h.between s hs).1

/-- The enclosure and its relative error guarantees use the same actual action. -/
structure Encloses (lower upper : ℚ) (k : ℕ) (action : ℝ) : Prop where
  lower_le : (lower : ℝ) ≤ action
  le_upper : action ≤ (upper : ℝ)
  relative : (upper : ℝ) ≤ (1 + 7 * (7 / 8 : ℝ) ^ k) * action
  width : (upper : ℝ) - (lower : ℝ) ≤ (8 * (7 / 8 : ℝ) ^ k) * action

private theorem value_eq_eval₂ (p : ℚ[X]) (s : ℝ) :
    value p s = p.eval₂ (Rat.castHom ℝ) s := Polynomial.eval_map _ _

theorem unitIntegral_eq (p : ℚ[X]) :
    (unitIntegral p : ℝ) = ∫ s in (0 : ℝ)..1, value p s :=
  (ChordTiming.Panel.upper_eq_rational ⟨0, p⟩).symm

theorem unitIntegral_monomial (r : ℚ) (j : ℕ) :
    unitIntegral (C r * X ^ j) = r / (j + 1 : ℕ) := by
  by_cases hr : r = 0
  · simp [hr, unitIntegral]
  · simp [unitIntegral, support_C_mul_X_pow j hr]

private theorem value_defect (m : ℚ[X]) (a : ℚ) (s : ℝ) :
    value (massDefect m a) s = 1 - value m s / (4 * (a : ℝ)) := by
  simp [massDefect, value_eq_eval₂, eval₂_mul, div_eq_mul_inv]

private theorem reciprocal_multiply (m : ℚ[X]) (a : ℚ) (k : ℕ) (s : ℝ) :
    value (reciprocalLower m a k) s * value m s = 1 - value (massDefect m a) s ^ k ∧
    value (reciprocalUpper m a k) s * value m s =
      1 + (7 - 8 * value (massDefect m a) s) * value (massDefect m a) s ^ k := by
  let z := value (massDefect m a) s
  have hm : value m s / (4 * (a : ℝ)) = 1 - z := by
    simp [z, value_defect]
  have hlo : value (reciprocalLower m a k) s * value m s = 1 - z ^ k := by
    calc
      _ = (∑ j ∈ Finset.range k, z ^ j) * (value m s / (4 * (a : ℝ))) := by
        simp [reciprocalLower, value_eq_eval₂, eval₂_mul, eval₂_finsetSum, eval₂_pow, div_eq_mul_inv, z]
        ring
      _ = _ := by rw [hm, geom_sum_mul_neg]
  refine ⟨hlo, ?_⟩
  calc
    _ = 1 - z ^ k + 8 * (value m s / (4 * (a : ℝ))) * z ^ k := by
      rw [show value (reciprocalUpper m a k) s = value (reciprocalLower m a k) s +
          (8 / (4 * (a : ℝ))) * z ^ k by
        simp [reciprocalUpper, value_eq_eval₂, eval₂_mul, eval₂_pow, z]]
      rw [add_mul, hlo]
      ring
    _ = _ := by rw [hm]; ring

/-- Pointwise enclosure before integration, including the case of an empty sum at order zero. -/
private theorem density_bounds {q m : ℚ[X]} {a : ℚ} (h : Admitted m a) (k : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 1) (hq : 0 ≤ value q s) :
    let d := value q s / value m s
    let lo := value q s * value (reciprocalLower m a k) s
    let hi := value q s * value (reciprocalUpper m a k) s
    lo ≤ d ∧ d ≤ hi ∧ hi ≤ (1 + 7 * (7 / 8 : ℝ) ^ k) * d ∧
      hi - lo ≤ (8 * (7 / 8 : ℝ) ^ k) * d := by
  let z := value (massDefect m a) s
  have ha : 0 < (a : ℝ) := Rat.cast_pos.mpr h.scale_pos
  have hb : 0 < 4 * (a : ℝ) := mul_pos (by norm_num) ha
  have hm := h.mass_pos hs
  have hz : 0 ≤ z := by
    rw [show z = _ from value_defect m a s, sub_nonneg, div_le_one hb]
    exact (h.between s hs).2
  have hz' : z ≤ (7 / 8 : ℝ) := by
    have hl : 1 - (7 / 8 : ℝ) ≤ value m s / (4 * (a : ℝ)) :=
      (le_div_iff₀ hb).2 (by linarith only [(h.between s hs).1])
    rw [show z = _ from value_defect m a s]
    linarith only [hl]
  have powNonneg : 0 ≤ z ^ k := pow_nonneg hz _
  have powLe : z ^ k ≤ (7 / 8 : ℝ) ^ k := pow_le_pow_left₀ hz hz' _
  have coefNonneg : 0 ≤ 7 - 8 * z := by linarith
  have coefLe : 7 - 8 * z ≤ 7 := by linarith
  have ⟨hlo, hhi⟩ := reciprocal_multiply m a k s
  change value (reciprocalLower m a k) s * value m s = 1 - z ^ k at hlo
  change value (reciprocalUpper m a k) s * value m s = 1 + (7 - 8 * z) * z ^ k at hhi
  let d := value q s / value m s
  have mulAmount (x : ℝ) : d * (x * value m s) = value q s * x := by
    dsimp [d]
    field_simp [hm.ne']
  have mulMono : Monotone (d * ·) := fun _ _ hle =>
    mul_le_mul_of_nonneg_left hle (div_nonneg hq hm.le)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [← hlo, mulAmount, mul_one, d] using
      mulMono (show 1 - z ^ k ≤ 1 by linarith)
  · simpa only [← hhi, mulAmount, mul_one, d] using
      mulMono (show 1 ≤ 1 + (7 - 8 * z) * z ^ k from le_add_of_nonneg_right
        (mul_nonneg coefNonneg powNonneg))
  · rw [mul_comm (1 + 7 * (7 / 8 : ℝ) ^ k)]
    simpa only [← hhi, mulAmount, d] using
      mulMono (add_le_add (le_refl (1 : ℝ))
        (mul_le_mul coefLe powLe powNonneg (by norm_num : (0 : ℝ) ≤ 7)))
  · have width_identity : (value (reciprocalUpper m a k) s - value (reciprocalLower m a k) s) *
        value m s = 8 * (1 - z) * z ^ k := by rw [sub_mul, hlo, hhi]; ring
    have coefWidth : 8 * (1 - z) ≤ 8 := by linarith
    rw [mul_comm (8 * (7 / 8 : ℝ) ^ k)]
    have hwidth : d * (8 * (1 - z) * z ^ k) ≤ d * (8 * (7 / 8 : ℝ) ^ k) :=
      mulMono (mul_le_mul coefWidth powLe powNonneg (by norm_num : (0 : ℝ) ≤ 8))
    rw [← width_identity, mulAmount, mul_sub] at hwidth
    exact hwidth

theorem ratio_continuousOn {q m : ℚ[X]} {a : ℚ} (h : Admitted m a) :
    ContinuousOn (fun s => value q s / value m s) (Icc (0 : ℝ) 1) :=
  (ChordTiming.Panel.value_continuous q).continuousOn.div
    (ChordTiming.Panel.value_continuous m).continuousOn fun _ hs => (h.mass_pos hs).ne'

/-- Scalar action on the leaf after the physical time rescaling. -/
def parameterAction (q m : ℚ[X]) (duration : ℚ) : ℝ :=
  (∫ s in (0 : ℝ)..1, value q s / value m s) / (duration : ℝ)

/-- The exact coefficient prices enclose the wet scalar action at any truncation order. -/
theorem price_bounds {q m : ℚ[X]} {a duration : ℚ} (h : Admitted m a)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ value q s) (hd : 0 < duration) (k : ℕ) :
    Encloses (lowerPrice q m a duration k) (upperPrice q m a duration k) k
      (parameterAction q m duration) := by
  let lo (s : ℝ) := value q s * value (reciprocalLower m a k) s
  let hi (s : ℝ) := value q s * value (reciprocalUpper m a k) s
  let d (s : ℝ) := value q s / value m s
  have hd' : 0 < (duration : ℝ) := Rat.cast_pos.mpr hd
  have lowerEq : (lowerPrice q m a duration k : ℝ) = (∫ s in (0 : ℝ)..1, lo s) / (duration : ℝ) := by
    simp [lowerPrice, unitIntegral_eq, lo, value_eq_eval₂, eval₂_mul]
  have upperEq : (upperPrice q m a duration k : ℝ) = (∫ s in (0 : ℝ)..1, hi s) / (duration : ℝ) := by
    simp [upperPrice, unitIntegral_eq, hi, value_eq_eval₂, eval₂_mul]
  have intLo : IntervalIntegrable lo volume 0 1 := ((ChordTiming.Panel.value_continuous q).mul
    (ChordTiming.Panel.value_continuous _)).intervalIntegrable ..
  have intHi : IntervalIntegrable hi volume 0 1 := ((ChordTiming.Panel.value_continuous q).mul
    (ChordTiming.Panel.value_continuous _)).intervalIntegrable ..
  have intD : IntervalIntegrable d volume 0 1 := (ratio_continuousOn h).intervalIntegrable_of_Icc zero_le_one
  have bound (s : ℝ) (hs : s ∈ Icc 0 1) := density_bounds h k hs (hq s hs)
  constructor
  · rw [lowerEq, parameterAction]
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on zero_le_one intLo intD fun s hs => (bound s hs).1) hd'.le
  · rw [upperEq, parameterAction]
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on zero_le_one intD intHi fun s hs => (bound s hs).2.1) hd'.le
  · rw [upperEq, parameterAction, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on zero_le_one intHi
      (intD.const_mul _) fun s hs => (bound s hs).2.2.1) hd'.le
  · rw [upperEq, lowerEq, parameterAction, ← sub_div, ← intervalIntegral.integral_sub intHi intLo,
      ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on zero_le_one (intHi.sub intLo)
      (intD.const_mul _) fun s hs => (bound s hs).2.2.2) hd'.le

open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open FrozenTrace (Square)
open OldOptimum (Faces Side)
open RectangularSweep.RT0Representation (faceSmul)
open ChordTiming (uniformDensity uniformVelocity)
open PhaseLift (cellQuadratic)

def FacePolynomials.atParameter (p : FacePolynomials) (s : ℝ) : Faces :=
  ⟨value p.west s, value p.east s, value p.south s, value p.north s⟩

theorem FacePolynomials.quadratic_value (p : FacePolynomials) (cell : Square) {side : ℚ}
    (hside : (side : ℝ) = cell.side) (s : ℝ) :
    value (p.quadratic side) s = cellQuadratic cell (p.atParameter s) := by
  simp [FacePolynomials.quadratic, atParameter, cellQuadratic, Faces.meanSq,
    value_eq_eval₂, eval₂_mul, eval₂_pow, hside]
  ring

private theorem value_hasDerivAt (q : ℚ[X]) (s : ℝ) :
    HasDerivAt (value q) (value q.derivative s) s := by
  change HasDerivAt (fun t => (q.map (Rat.castHom ℝ)).eval t) ((q.derivative.map (Rat.castHom ℝ)).eval s) s
  rw [← derivative_map]
  exact (q.map (Rat.castHom ℝ)).hasDerivAt s

namespace CellPanel

def parameter (p : CellPanel) (start t : ℝ) : ℝ := (t - start) / (p.duration : ℝ)

def amount (p : CellPanel) (start t : ℝ) : ℝ := value p.mass (p.parameter start t)

/-- Normal rates per unit physical time, evaluated from derivatives in the unit parameter. -/
def physicalFaces (p : CellPanel) (start t : ℝ) : Faces :=
  faceSmul (p.duration : ℝ)⁻¹ (p.cumulative.derivative.atParameter (p.parameter start t))

def current (p : CellPanel) (cell : Square) (start t : ℝ) : ℂ → ℂ :=
  (p.physicalFaces start t).onSquare cell

def density (p : CellPanel) (cell : Square) (start t : ℝ) : ℂ → ℝ :=
  uniformDensity cell (p.amount start t)

def velocity (p : CellPanel) (cell : Square) (start t : ℝ) : ℂ → ℂ :=
  uniformVelocity cell (p.physicalFaces start t) (p.amount start t)

def energy (p : CellPanel) (cell : Square) (start : ℝ) : ℝ × ℂ → ℝ :=
  FiniteAction.actionDensity (p.density cell start) (p.velocity cell start)

abbrev timeMeasure (p : CellPanel) (start : ℝ) : Measure ℝ :=
  volume.restrict (Ioo start (start + (p.duration : ℝ)))

abbrev spaceTime (p : CellPanel) (cell : Square) (start : ℝ) : Measure (ℝ × ℂ) :=
  (p.timeMeasure start).prod (volume.restrict cell.cell)

def action (p : CellPanel) (cell : Square) (start : ℝ) : ℝ :=
  ∫ tz, p.energy cell start tz ∂p.spaceTime cell start

theorem parameter_mem {p : CellPanel} (hd : 0 < p.duration) {start t : ℝ}
    (ht : t ∈ Icc start (start + (p.duration : ℝ))) : p.parameter start t ∈ Icc 0 1 := by
  have hd' : 0 < (p.duration : ℝ) := Rat.cast_pos.mpr hd
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hd'.le, (div_le_one hd').2 (sub_le_iff_le_add'.2 ht.2)⟩

theorem realizes (p : CellPanel) (cell : Square) {a : ℚ} (h : Admitted p.mass a)
    (hd : 0 < p.duration) {start t : ℝ} (ht : t ∈ Icc start (start + (p.duration : ℝ))) :
    RealizesCell cell (p.physicalFaces start t) (p.amount start t)
      (p.density cell start t) (p.velocity cell start t) :=
  have wet := h.mass_pos (parameter_mem hd ht)
  ChordTiming.realizes_uniform cell _ _ wet.le (.inl wet)

private theorem parameter_continuous (p : CellPanel) (start : ℝ) : Continuous (p.parameter start) :=
  (continuous_id.sub (continuous_const (y := start))).div_const _

private theorem amount_continuous (p : CellPanel) (start : ℝ) : Continuous (p.amount start) :=
  (ChordTiming.Panel.value_continuous _).comp (p.parameter_continuous start)

private theorem timedPolynomial_hasDerivAt (p : CellPanel) (q : ℚ[X]) (start t : ℝ) :
    HasDerivAt (fun u => value q (p.parameter start u))
      ((p.duration : ℝ)⁻¹ * value q.derivative (p.parameter start t)) t := by
  change HasDerivAt (value q ∘ p.parameter start) _ t
  have timeDeriv : HasDerivAt (p.parameter start) ((p.duration : ℝ)⁻¹) t := by
    rw [← one_div]
    exact ((hasDerivAt_id t).sub_const start).div_const (p.duration : ℝ)
  rw [mul_comm]
  exact (value_hasDerivAt q (p.parameter start t)).comp t timeDeriv

/-- The outward normal of the physical RT₀ current along a side. -/
theorem current_trace (p : CellPanel) (cell : Square) (side : Side) (start t r : ℝ) :
    PhaseLift.outwardTrace cell side (p.current cell start t) r = side.normal (p.physicalFaces start t) := by
  obtain ⟨west, east, south, north⟩ := (p.physicalFaces start t).onSquare_faces cell r
  cases side <;> simp [current, PhaseLift.outwardTrace, Side.normal, west, east, south, north]

/-- The physical normal trace is the time derivative of the corresponding cumulative trace. -/
theorem normal_hasDerivAt (p : CellPanel) (side : Side) (start t : ℝ) :
    HasDerivAt (fun u => side.normal (p.cumulative.atParameter (p.parameter start u)))
      (side.normal (p.physicalFaces start t)) t := by
  cases side
  · exact (p.timedPolynomial_hasDerivAt p.cumulative.west start t).neg
  · exact p.timedPolynomial_hasDerivAt p.cumulative.east start t
  · exact (p.timedPolynomial_hasDerivAt p.cumulative.south start t).neg
  · exact p.timedPolynomial_hasDerivAt p.cumulative.north start t

/-- A polynomial incidence identity implies the local continuity equation in physical time. -/
theorem continuity (p : CellPanel) (cell : Square) {side : ℚ} (hside : (side : ℝ) = cell.side)
    (balance : p.HasIncidence side) (start t : ℝ) (z : ℂ) :
    HasDerivAt (fun u => p.density cell start u z) (-planarDivergence (p.current cell start t) z) t := by
  unfold HasIncidence at balance
  apply ((p.timedPolynomial_hasDerivAt p.mass start t).div_const (cell.side ^ 2)).congr_deriv
  rw [current, Faces.onSquare_divergence, balance]
  simp [physicalFaces, FacePolynomials.net, FacePolynomials.atParameter, faceSmul, Faces.net,
    value_eq_eval₂, eval₂_mul, hside]
  field_simp [cell.side_pos.ne']

private theorem current_continuous (p : CellPanel) (cell : Square) (start : ℝ) :
    Continuous (fun tz : ℝ × ℂ => p.current cell start tz.1 tz.2) := by
  have component (q : ℚ[X]) : Continuous (fun tz : ℝ × ℂ =>
      (p.duration : ℝ)⁻¹ * value q (p.parameter start tz.1)) :=
    ((ChordTiming.Panel.value_continuous q).comp ((p.parameter_continuous start).comp
      continuous_fst)).const_mul _
  change Continuous (fun tz : ℝ × ℂ => Complex.equivRealProdCLM.symm (_, _))
  simp only [Faces.parent, physicalFaces, FacePolynomials.atParameter, faceSmul]
  fun_prop

private theorem energy_measurable (p : CellPanel) (cell : Square) (start : ℝ) :
    Measurable (p.energy cell start) := by
  have hρ : Measurable (fun tz : ℝ × ℂ => p.amount start tz.1 / cell.side ^ 2) :=
    (((p.amount_continuous start).comp continuous_fst).div_const _).measurable
  have hj := (p.current_continuous cell start).measurable
  exact hρ.mul ((hρ.inv.smul hj).norm.pow_const 2)

private theorem energy_spatial (p : CellPanel) (cell : Square) (start t : ℝ) :
    Integrable (fun z => p.energy cell start (t, z)) (volume.restrict cell.cell) := by
  let ρ := p.amount start t / cell.side ^ 2
  have hj : Continuous (p.current cell start t) :=
    (p.current_continuous cell start).comp (continuous_const.prodMk continuous_id)
  apply cell.integrable_cell
  change ContinuousOn (fun z => ρ * ‖ρ⁻¹ • p.current cell start t z‖ ^ 2) cell.closed
  exact (continuous_const.mul ((continuous_const.smul hj).norm.pow 2)).continuousOn

private def timedDensity (p : CellPanel) (side : ℚ) (start t : ℝ) : ℝ :=
  (value (p.numerator side) (p.parameter start t) / p.amount start t) / (p.duration : ℝ) ^ 2

private theorem spatial_action (p : CellPanel) (cell : Square) {side : ℚ}
    (hside : (side : ℝ) = cell.side) (start t : ℝ) :
    (∫ z in cell.cell, p.energy cell start (t, z)) = p.timedDensity side start t := by
  change (∫ z in cell.cell, uniformDensity cell (p.amount start t) z *
    ‖uniformVelocity cell (p.physicalFaces start t) (p.amount start t) z‖ ^ 2) = _
  rw [ChordTiming.uniform_spatial_action, physicalFaces, ChordTiming.cellQuadratic_smul]
  unfold timedDensity numerator
  rw [FacePolynomials.quadratic_value _ cell hside]
  simp only [div_eq_mul_inv, inv_pow]
  ring

private theorem timedDensity_integrable (p : CellPanel) {a : ℚ} (h : Admitted p.mass a)
    (hd : 0 < p.duration) (side : ℚ) (start : ℝ) :
    Integrable (p.timedDensity side start) (p.timeMeasure start) := by
  have hd' : 0 < (p.duration : ℝ) := Rat.cast_pos.mpr hd
  have order : start ≤ start + (p.duration : ℝ) := le_add_of_nonneg_right hd'.le
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le order).1
  apply ContinuousOn.intervalIntegrable_of_Icc order
  exact ((ratio_continuousOn h).comp (p.parameter_continuous start).continuousOn
    fun _ ht => parameter_mem hd ht).div_const _

private theorem timedDensity_integral (p : CellPanel) (hd : 0 < p.duration) (side : ℚ) (start : ℝ) :
    (∫ t, p.timedDensity side start t ∂p.timeMeasure start) =
      parameterAction (p.numerator side) p.mass p.duration := by
  let f (s : ℝ) := value (p.numerator side) s / value p.mass s
  let δ : ℝ := p.duration
  have hd' : 0 < δ := Rat.cast_pos.mpr hd
  have order : start ≤ start + δ := le_add_of_nonneg_right hd'.le
  change (∫ t in Ioo start (start + δ), f ((t - start) / δ) / δ ^ 2) =
    (∫ s in (0 : ℝ)..1, f s) / δ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le order,
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun r => f (r / δ)) start,
    sub_self, add_sub_cancel_left, intervalIntegral.integral_comp_div f hd'.ne',
    zero_div, div_self hd'.ne', smul_eq_mul]
  field_simp [hd'.ne']

/-- The product-space energy is integrable, and its actual integral equals the timed scalar action. -/
theorem physical_action (p : CellPanel) (cell : Square) {a side : ℚ} (hside : (side : ℝ) = cell.side)
    (h : Admitted p.mass a) (hd : 0 < p.duration) (start : ℝ) :
    Integrable (p.energy cell start) (p.spaceTime cell start) ∧
      p.action cell start = parameterAction (p.numerator side) p.mass p.duration := by
  let μ := p.timeMeasure start
  let ν := volume.restrict cell.cell
  have inside : ∀ᵐ t ∂μ, t ∈ Ioo start (start + (p.duration : ℝ)) := ae_restrict_mem measurableSet_Ioo
  have eqOn (t : ℝ) : (∫ z, p.energy cell start (t, z) ∂ν) = p.timedDensity side start t :=
    p.spatial_action cell hside start t
  have productInt : Integrable (p.energy cell start) (μ.prod ν) := by
    apply (integrable_prod_iff (p.energy_measurable cell start).aestronglyMeasurable).2
    refine ⟨.of_forall (p.energy_spatial cell start), (p.timedDensity_integrable h hd side start).congr ?_⟩
    filter_upwards [inside] with t ht
    have hm := h.mass_pos (parameter_mem hd (Ioo_subset_Icc_self ht))
    have nonneg (z : ℂ) : 0 ≤ p.energy cell start (t, z) :=
      mul_nonneg (div_nonneg hm.le (sq_nonneg _)) (sq_nonneg _)
    simpa only [Real.norm_of_nonneg (nonneg _)] using (eqOn t).symm
  refine ⟨productInt, ?_⟩
  calc
    p.action cell start = ∫ t, ∫ z, p.energy cell start (t, z) ∂ν ∂μ :=
      integral_prod _ productInt
    _ = ∫ t, p.timedDensity side start t ∂μ := integral_congr_ae (.of_forall eqOn)
    _ = _ := p.timedDensity_integral hd side start

/-- Soundness of the rational mass-band price for a wet physical RT₀ cell leaf. -/
theorem physical_action_bounds (p : CellPanel) (cell : Square) {a side : ℚ}
    (hside : (side : ℝ) = cell.side) (h : Admitted p.mass a) (hd : 0 < p.duration)
    (k : ℕ) (start : ℝ) :
    (∀ t ∈ Icc start (start + (p.duration : ℝ)),
      RealizesCell cell (p.physicalFaces start t) (p.amount start t)
        (p.density cell start t) (p.velocity cell start t)) ∧
    Integrable (p.energy cell start) (p.spaceTime cell start) ∧
    Encloses (lowerPrice (p.numerator side) p.mass a p.duration k)
      (upperPrice (p.numerator side) p.mass a p.duration k) k (p.action cell start) := by
  obtain ⟨hint, heq⟩ := p.physical_action cell hside h hd start
  refine ⟨fun _ ht => p.realizes cell h hd ht, hint, ?_⟩
  rw [heq]
  apply price_bounds h _ hd k
  intro s _
  rw [numerator, FacePolynomials.quadratic_value _ cell hside, PhaseLift.cellQuadratic_eq_integral]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- Bind the price of a wet reconstruction to its exact cell balance. -/
theorem conservative_action_bounds (p : CellPanel) (cell : Square) {a side : ℚ}
    (hside : (side : ℝ) = cell.side) (h : Admitted p.mass a) (hd : 0 < p.duration)
    (balance : p.HasIncidence side) (k : ℕ) (start : ℝ) :
    (∀ t ∈ Icc start (start + (p.duration : ℝ)),
      RealizesCell cell (p.physicalFaces start t) (p.amount start t)
        (p.density cell start t) (p.velocity cell start t)) ∧
    (∀ t z, HasDerivAt (fun u => p.density cell start u z)
      (-planarDivergence (p.current cell start t) z) t) ∧
    Integrable (p.energy cell start) (p.spaceTime cell start) ∧
    Encloses (lowerPrice (p.numerator side) p.mass a p.duration k)
      (upperPrice (p.numerator side) p.mass a p.duration k) k (p.action cell start) := by
  obtain ⟨realizes, integrable, enclosure⟩ := p.physical_action_bounds cell hside h hd k start
  exact ⟨realizes, p.continuity cell hside balance start, integrable, enclosure⟩

end CellPanel

private def constantMassEast : CellPanel := ⟨1, ⟨0, X, 0, 0⟩, 1⟩

/-- An admitted mass band alone allows a constant amount with an outward transfer. -/
theorem constant_mass_east_fails_incidence :
    Admitted constantMassEast.mass 1 ∧ ¬constantMassEast.HasIncidence 1 := by
  refine ⟨⟨by norm_num, fun s _ => ?_⟩, ?_⟩
  · norm_num [constantMassEast, value_eq_eval₂]
  · intro balance
    unfold CellPanel.HasIncidence at balance
    have atZero := congrArg (fun q : ℚ[X] => q.eval 0) balance
    norm_num [constantMassEast, FacePolynomials.derivative, FacePolynomials.net] at atZero

private def throughflow : CellPanel := ⟨C (1 / 2), ⟨X ^ 2, X ^ 2, 0, 0⟩, 2⟩

private theorem throughflow_numerator : throughflow.numerator 1 = C 4 * X ^ 2 := by
  have factor : C (1 / 3 : ℚ) * (3 : ℚ[X]) = 1 := by
    rw [← C_ofNat 3, ← map_mul]
    norm_num
  calc
    _ = (C (1 / 3 : ℚ) * 3) * (4 * X ^ 2) := by
      simp [throughflow, CellPanel.numerator, FacePolynomials.derivative, FacePolynomials.quadratic]
      ring
    _ = _ := by rw [factor, one_mul, C_ofNat 4]

private theorem lower_band_action : throughflow.action TargetGap.unitSquare 3 = 4 / 3 := by
  have h : Admitted throughflow.mass 1 := by
    constructor
    · norm_num
    · intro s _
      norm_num [throughflow, value_eq_eval₂]
  rw [(throughflow.physical_action TargetGap.unitSquare (side := 1) (by norm_num [TargetGap.unitSquare])
    h (by norm_num [throughflow]) 3).2, throughflow_numerator]
  have evalRatio (s : ℝ) : value (C 4 * X ^ 2) s / value (C (1 / 2)) s = value (C 8 * X ^ 2) s := by
    norm_num [value_eq_eval₂, eval₂_mul, eval₂_pow]
    ring
  change (∫ s in (0 : ℝ)..1, value (C 4 * X ^ 2) s / value (C (1 / 2)) s) / 2 = _
  simp_rw [evalRatio]
  rw [← unitIntegral_eq, unitIntegral_monomial]
  norm_num

/-- Nonconstant throughflow at the lower mass-band endpoint, over two physical time units. -/
theorem lower_band_endpoint_throughflow :
    throughflow.action TargetGap.unitSquare 3 = 4 / 3 ∧
    lowerPrice (throughflow.numerator 1) throughflow.mass 1 throughflow.duration 0 = 0 ∧
    upperPrice (throughflow.numerator 1) throughflow.mass 1 throughflow.duration 0 = 4 / 3 ∧
    lowerPrice (throughflow.numerator 1) throughflow.mass 1 throughflow.duration 1 = 1 / 6 ∧
    upperPrice (throughflow.numerator 1) throughflow.mass 1 throughflow.duration 1 = 4 / 3 := by
  have defect : massDefect (C (1 / 2)) 1 = C (7 / 8) := by
    unfold massDefect
    rw [← C_1, ← map_mul, ← map_sub]
    norm_num
  have lowerZero : reciprocalLower (C (1 / 2)) 1 0 = 0 := by simp [reciprocalLower]
  have lowerOne : reciprocalLower (C (1 / 2)) 1 1 = C (1 / 4) := by norm_num [reciprocalLower]
  have upperZero : reciprocalUpper (C (1 / 2)) 1 0 = C 2 := by
    norm_num [reciprocalUpper, lowerZero]
  have upperOne : reciprocalUpper (C (1 / 2)) 1 1 = C 2 := by
    simp only [reciprocalUpper, lowerOne, defect, pow_one]
    rw [← map_mul, ← map_add]
    norm_num
  have coefficientPrice (r : ℚ) : unitIntegral ((C 4 * X ^ 2) * C r) = 4 * r / 3 := by
    rw [show (C 4 * X ^ 2) * C r = C (4 * r) * X ^ 2 by rw [map_mul]; ring, unitIntegral_monomial]
    norm_num
  refine ⟨lower_band_action, ?_⟩
  rw [throughflow_numerator]
  simp only [throughflow, lowerPrice, upperPrice, lowerZero, lowerOne, upperZero, upperOne,
    mul_zero, coefficientPrice]
  norm_num [unitIntegral]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.MassBandPricing
