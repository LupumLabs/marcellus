import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ChordTiming
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A rational reflected profile for the two unit cells sharing one active face.
The receiver stores the cumulative transfer. Each cell contributes rate squared
divided by three times its mass. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ReflectedProfile

open Polynomial Set MeasureTheory
open scoped BigOperators Polynomial

noncomputable section

/-- The submitted rational polynomial, evaluated in physical time. -/
def value (p : ℚ[X]) (t : ℝ) : ℝ := (p.map (Rat.castHom ℝ)).eval t

def reflected (p : ℚ[X]) : ℚ[X] := p.comp (1 - X)

def denominator (p : ℚ[X]) : ℚ[X] := p ^ 2 + reflected p ^ 2

def wronskian (p : ℚ[X]) : ℚ[X] := p.derivative * reflected p - p * (reflected p).derivative

def coefficientNorm (p : ℚ[X]) : ℚ := ∑ j ∈ p.support, |p.coeff j|

/-- Upper bound on the tail after removing a power of X from the second derivative. -/
def tailUpper (tail : ℚ[X]) : ℚ :=
  tail.coeff 0 + ∑ j ∈ tail.support.erase 0, max (tail.coeff j) 0

/-- Rational coefficient and endpoint tests. A zero second derivative uses the zero tail. -/
structure Shape (p : ℚ[X]) : Prop where
  start : p.eval 0 = 0
  finish : 0 < p.eval 1
  endSlope : 0 ≤ p.derivative.eval 1
  second : ∃ (k : ℕ) (tail : ℚ[X]), p.derivative.derivative = X ^ k * tail ∧ tailUpper tail ≤ 0

@[simp] theorem value_rat (p : ℚ[X]) (t : ℚ) : value p (t : ℝ) = (↑(p.eval t) : ℝ) :=
  Polynomial.eval_map_apply (Rat.castHom ℝ) t

private theorem value_zero (p : ℚ[X]) : value p 0 = (↑(p.eval 0) : ℝ) := by
  simpa only [Rat.cast_zero] using value_rat p 0

private theorem value_one (p : ℚ[X]) : value p 1 = (↑(p.eval 1) : ℝ) := by
  simpa only [Rat.cast_one] using value_rat p 1

private theorem value_half (p : ℚ[X]) : value p (1 / 2) = (↑(p.eval (1 / 2)) : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using value_rat p (1 / 2)

private theorem value_sum (p : ℚ[X]) (t : ℝ) :
    value p t = ∑ j ∈ p.support, (p.coeff j : ℝ) * t ^ j := by
  rw [value, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

private theorem half_mem : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num

private theorem reflected_mem {t : ℝ} (ht : t ∈ Icc 0 1) : 1 - t ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem abs_value_le_coefficientNorm (p : ℚ[X]) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |value p t| ≤ (coefficientNorm p : ℝ) := by
  rw [value_sum, coefficientNorm]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

theorem value_le_tailUpper (p : ℚ[X]) {t : ℝ} (ht : t ∈ Icc 0 1) :
    value p t ≤ (tailUpper p : ℝ) := by
  have split : value p t = (p.coeff 0 : ℝ) +
      ∑ j ∈ p.support.erase 0, (p.coeff j : ℝ) * t ^ j := by
    rw [value_sum]
    by_cases h : 0 ∈ p.support
    · simpa only [pow_zero, mul_one] using
        (Finset.add_sum_erase p.support (fun j => (p.coeff j : ℝ) * t ^ j) h).symm
    · simp only [Finset.erase_eq_of_notMem h, Polynomial.notMem_support_iff.mp h, Rat.cast_zero, zero_add]
  rw [split, tailUpper]
  push_cast
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
  rcases le_total 0 (p.coeff j : ℝ) with hj | hj
  · rw [max_eq_left hj]
    exact mul_le_of_le_one_right hj (pow_le_one₀ ht.1 ht.2)
  · rw [max_eq_right hj]
    exact mul_nonpos_of_nonpos_of_nonneg hj (pow_nonneg ht.1 j)

theorem value_hasDerivAt (p : ℚ[X]) (t : ℝ) :
    HasDerivAt (value p) (value p.derivative t) t := by
  change HasDerivAt (fun x => (p.map (Rat.castHom ℝ)).eval x) ((p.derivative.map (Rat.castHom ℝ)).eval t) t
  rw [← Polynomial.derivative_map]
  exact (p.map (Rat.castHom ℝ)).hasDerivAt t

private theorem value_continuous (p : ℚ[X]) : Continuous (value p) :=
  continuous_iff_continuousAt.mpr fun t => (value_hasDerivAt p t).continuousAt

/-- The signed coefficient test suffices even at a zero of the factored power. -/
theorem second_nonpos {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    value p.derivative.derivative t ≤ 0 := by
  obtain ⟨k, tail, hp, htail⟩ := shape.second
  have h := (value_le_tailUpper tail ht).trans (by exact_mod_cast htail : (tailUpper tail : ℝ) ≤ 0)
  rw [hp]
  simpa [value] using mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.1 k) h

theorem slope_nonneg {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ value p.derivative t := by
  have anti : AntitoneOn (value p.derivative) (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (value_continuous _).continuousOn
      (fun t _ => (value_hasDerivAt _ t).hasDerivWithinAt)
      (fun _ ht => second_nonpos shape (interior_subset ht))
  have finish : 0 ≤ value p.derivative 1 := by rw [value_one]; exact_mod_cast shape.endSlope
  exact finish.trans (anti ht (right_mem_Icc.mpr zero_le_one) ht.2)

theorem strictMono {p : ℚ[X]} (shape : Shape p) : StrictMonoOn (value p) (Icc 0 1) := by
  have mono : MonotoneOn (value p) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (value_continuous _).continuousOn
      (fun t _ => (value_hasDerivAt _ t).hasDerivWithinAt)
      (fun _ ht => slope_nonneg shape (interior_subset ht))
  intro x hx y hy hxy
  apply (mono hx hy hxy.le).lt_of_ne
  intro flat
  have eqConst : p.map (Rat.castHom ℝ) = Polynomial.C (value p x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Icc_infinite hxy).mono fun z hz => ?_
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    change value p z = (Polynomial.C (value p x)).eval z
    rw [Polynomial.eval_C]
    exact le_antisymm ((mono hz' hy hz.2).trans_eq flat.symm) (mono hx hz' hz.1)
  have h₀ := congrArg (Polynomial.eval 0) eqConst
  have h₁ := congrArg (Polynomial.eval 1) eqConst
  simp only [Polynomial.eval_C] at h₀ h₁
  have equal : value p 0 = value p 1 := h₀.trans h₁.symm
  rw [value_zero, value_one, shape.start, Rat.cast_zero] at equal
  exact (show (0 : ℝ) < (↑(p.eval 1) : ℝ) by exact_mod_cast shape.finish).ne equal

private theorem start_value {p : ℚ[X]} (shape : Shape p) : value p 0 = 0 := by
  rw [value_zero, shape.start, Rat.cast_zero]

private theorem value_nonneg {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ value p t := (start_value shape) ▸
  (strictMono shape).monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1

private theorem value_pos {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : 0 < t) (h₁ : t ≤ 1) :
    0 < value p t := (start_value shape) ▸
  strictMono shape (left_mem_Icc.mpr zero_le_one) ⟨ht.le, h₁⟩ ht

@[simp] theorem value_reflected (p : ℚ[X]) (t : ℝ) :
    value (reflected p) t = value p (1 - t) := by
  simp [value, reflected, Polynomial.map_comp, Polynomial.eval_comp]

@[simp] theorem value_denominator (p : ℚ[X]) (t : ℝ) :
    value (denominator p) t = value p t ^ 2 + value (reflected p) t ^ 2 := by
  simp [value, denominator]

theorem value_wronskian (p : ℚ[X]) (t : ℝ) :
    value (wronskian p) t = value p.derivative t * value p (1 - t) +
      value p t * value p.derivative (1 - t) := by
  simp [value, wronskian, reflected, Polynomial.derivative_comp_one_sub_X, Polynomial.map_comp,
    Polynomial.eval_comp]

theorem midpoint_pos {p : ℚ[X]} (shape : Shape p) : 0 < value p (1 / 2) :=
  value_pos shape (by norm_num) half_mem.2

theorem denominator_floor {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    value p (1 / 2) ^ 2 ≤ value (denominator p) t := by
  simp only [value_denominator, value_reflected]
  rcases le_total (1 / 2 : ℝ) t with ht' | ht'
  · have h := (strictMono shape).monotoneOn half_mem ht ht'
    exact (pow_le_pow_left₀ (midpoint_pos shape).le h 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have h := (strictMono shape).monotoneOn half_mem (reflected_mem ht) (by linarith only [ht'])
    exact (pow_le_pow_left₀ (midpoint_pos shape).le h 2).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem denominator_pos {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < value (denominator p) t :=
  (sq_pos_of_pos (midpoint_pos shape)).trans_le (denominator_floor shape ht)

def receiver (p : ℚ[X]) (t : ℝ) : ℝ := value p t ^ 2 / value (denominator p) t

/-- Oriented rate on the single active common face. -/
def rate (p : ℚ[X]) (t : ℝ) : ℝ :=
  2 * value p t * value (reflected p) t * value (wronskian p) t / value (denominator p) t ^ 2

theorem donor_eq {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    1 - receiver p t = value (reflected p) t ^ 2 / value (denominator p) t := by
  rw [receiver, one_sub_div (denominator_pos shape ht).ne', value_denominator]
  ring

theorem endpoints {p : ℚ[X]} (shape : Shape p) :
    receiver p 0 = 0 ∧ receiver p 1 = 1 ∧ rate p 0 = 0 ∧ rate p 1 = 0 := by
  have h₁ : value p 1 ≠ 0 := (value_pos shape zero_lt_one le_rfl).ne'
  simp [receiver, rate, start_value shape, h₁]

theorem first_contact {p : ℚ[X]} (shape : Shape p) :
    receiver p (1 / 2) = 1 / 2 ∧ ∀ t ∈ Ico 0 (1 / 2), receiver p t < 1 / 2 := by
  constructor
  · apply (div_eq_iff (denominator_pos shape half_mem).ne').mpr
    rw [value_denominator, value_reflected, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    ring
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le half_mem.2⟩
    have h := strictMono shape ht' (reflected_mem ht') (by linarith only [ht.2])
    have hs := (sq_lt_sq₀ (value_nonneg shape ht') (value_nonneg shape (reflected_mem ht'))).mpr h
    apply (div_lt_iff₀ (denominator_pos shape ht')).mpr
    rw [value_denominator, value_reflected]
    linarith only [hs]

theorem receiver_hasDerivAt {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (receiver p) (rate p t) t := by
  apply (((value_hasDerivAt p t).pow 2).div (value_hasDerivAt (denominator p) t)
    (denominator_pos shape ht).ne').congr_deriv
  simp [rate, value, denominator, wronskian, Polynomial.derivative_pow]
  ring

theorem rate_nonneg {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ rate p t := by
  have a := value_nonneg shape ht
  have b := value_nonneg shape (reflected_mem ht)
  have da := slope_nonneg shape ht
  have db := slope_nonneg shape (reflected_mem ht)
  rw [rate, value_reflected, value_wronskian]
  positivity

theorem receiver_mono {p : ℚ[X]} (shape : Shape p) : MonotoneOn (receiver p) (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ ht => (receiver_hasDerivAt shape ht).continuousAt.continuousWithinAt)
    (fun _ ht => (receiver_hasDerivAt shape (interior_subset ht)).hasDerivWithinAt)
    (fun _ ht => rate_nonneg shape (interior_subset ht))

private theorem rate_continuousOn {p : ℚ[X]} (shape : Shape p) :
    ContinuousOn (rate p) (Icc 0 1) :=
  (((continuousOn_const.mul (value_continuous p).continuousOn).mul
    (value_continuous _).continuousOn).mul (value_continuous _).continuousOn).div
    ((value_continuous _).continuousOn.pow 2) (fun _ ht => pow_ne_zero _ (denominator_pos shape ht).ne')

/-- The single oriented face transfers exactly one unit in physical time. -/
theorem integral_rate {p : ℚ[X]} (shape : Shape p) : (∫ t in (0 : ℝ)..1, rate p t) = 1 := by
  have hint : IntervalIntegrable (rate p) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (rate_continuousOn shape))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => receiver_hasDerivAt shape (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)) hint,
    (endpoints shape).2.1, (endpoints shape).1, sub_zero]

/-- Sum of the two unit-cell perspectives for the one-face rate. At a dry endpoint
the rate vanishes and the corresponding quotient is zero. -/
def density (p : ℚ[X]) (t : ℝ) : ℝ :=
  rate p t ^ 2 / (3 * receiver p t) + rate p t ^ 2 / (3 * (1 - receiver p t))

def continuedDensity (p : ℚ[X]) (t : ℝ) : ℝ :=
  4 * value (wronskian p) t ^ 2 / (3 * value (denominator p) t ^ 2)

theorem wet_interior {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < receiver p t ∧ 0 < 1 - receiver p t := by
  have hd := denominator_pos shape (Ioo_subset_Icc_self ht)
  constructor
  · exact div_pos (sq_pos_of_pos (value_pos shape ht.1 ht.2.le)) hd
  · rw [donor_eq shape (Ioo_subset_Icc_self ht), value_reflected]
    exact div_pos (sq_pos_of_pos (value_pos shape (sub_pos.mpr ht.2) (sub_le_self _ ht.1.le))) hd

theorem density_eq {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    density p t = continuedDensity p t := by
  have hcc := Ioo_subset_Icc_self ht
  have hp := (value_pos shape ht.1 ht.2.le).ne'
  have hq : value (reflected p) t ≠ 0 := by
    rw [value_reflected]
    exact (value_pos shape (sub_pos.mpr ht.2) (sub_le_self _ ht.1.le)).ne'
  have hd := (denominator_pos shape hcc).ne'
  rw [density, donor_eq shape hcc, receiver, rate, continuedDensity]
  field_simp [hd, hp, hq]
  rw [value_denominator]
  ring

open Navier.HangingFaceFlux (planarDivergence)
open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

def donorCell : Square := ⟨0, 0, 1, zero_lt_one⟩
def receiverCell : Square := ⟨1, 0, 1, zero_lt_one⟩

/-- Coordinate-normal densities. The common face is the donor's east side and
the receiver's west side, so the two outward signs are opposite. -/
def donorFaces (v : ℝ) : Faces := ⟨0, v, 0, 0⟩
def receiverFaces (v : ℝ) : Faces := ⟨v, 0, 0, 0⟩

theorem shared_trace (v y : ℝ) :
    ((donorFaces v).onSquare donorCell ⟨1, y⟩).re = v ∧
      ((receiverFaces v).onSquare receiverCell ⟨1, y⟩).re = v := by
  constructor
  · simpa [donorCell, Square.right, donorFaces] using ((donorFaces v).onSquare_faces donorCell y).2.1
  · exact ((receiverFaces v).onSquare_faces receiverCell y).1

theorem cell_continuity {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) (z : ℂ) :
    HasDerivAt (fun s => 1 - receiver p s)
      (-planarDivergence ((donorFaces (rate p t)).onSquare donorCell) z) t ∧
    HasDerivAt (receiver p)
      (-planarDivergence ((receiverFaces (rate p t)).onSquare receiverCell) z) t := by
  simp only [Faces.onSquare_divergence, Faces.net, donorCell, receiverCell, donorFaces, receiverFaces]
  simpa using ⟨(receiver_hasDerivAt shape ht).const_sub 1, receiver_hasDerivAt shape ht⟩

/-- The scalar price uses the actual squared RT₀ norm on each of the two adjacent unit squares. -/
theorem spatial_density (p : ℚ[X]) (t : ℝ) :
    (∫ z in receiverCell.cell, ‖(receiverFaces (rate p t)).onSquare receiverCell z‖ ^ 2) / receiver p t +
    (∫ z in donorCell.cell, ‖(donorFaces (rate p t)).onSquare donorCell z‖ ^ 2) / (1 - receiver p t) =
      density p t := by
  rw [Faces.integral_sq, Faces.integral_sq]
  simp only [receiverCell, donorCell, receiverFaces, donorFaces, Faces.meanSq, density,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- Finite rational residual of the proposed approximate Wronskian ratio. -/
def residual (p : ℚ[X]) (numerator scale : ℚ) : ℚ[X] :=
  Polynomial.C scale * wronskian p - Polynomial.C numerator * denominator p

def speedBound (p : ℚ[X]) (numerator scale : ℚ) : ℚ :=
  numerator / scale + coefficientNorm (residual p numerator scale) / (scale * p.eval (1 / 2) ^ 2)

def upper (p : ℚ[X]) (numerator scale : ℚ) : ℚ := 4 / 3 * speedBound p numerator scale ^ 2

private theorem value_residual (p : ℚ[X]) (numerator scale : ℚ) (t : ℝ) :
    value (residual p numerator scale) t =
      (scale : ℝ) * value (wronskian p) t - (numerator : ℝ) * value (denominator p) t := by
  simp [value, residual]

theorem ratio_le_speedBound {p : ℚ[X]} (shape : Shape p) {numerator scale : ℚ}
    (hnum : 0 ≤ numerator) (hscale : 0 < scale) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |value (wronskian p) t / value (denominator p) t| ≤ (speedBound p numerator scale : ℝ) := by
  have hd := denominator_pos shape ht
  have hm := sq_pos_of_pos (midpoint_pos shape)
  have hs : (0 : ℝ) < scale := by exact_mod_cast hscale
  have hc : (0 : ℝ) ≤ numerator := by exact_mod_cast hnum
  have bound := abs_value_le_coefficientNorm (residual p numerator scale) ht
  have diff : value (wronskian p) t / value (denominator p) t - (numerator : ℝ) / scale =
      value (residual p numerator scale) t / ((scale : ℝ) * value (denominator p) t) := by
    rw [value_residual]
    field_simp [hs.ne', hd.ne']
  have err := (div_le_div_of_nonneg_right bound (mul_pos hs hd).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans bound) (mul_pos hs hm)
      (mul_le_mul_of_nonneg_left (denominator_floor shape ht) hs.le))
  have triangle := abs_sub_le (value (wronskian p) t / value (denominator p) t) ((numerator : ℝ) / scale) 0
  rw [sub_zero, sub_zero, abs_of_nonneg (div_nonneg hc hs.le), diff,
    abs_div (value (residual p numerator scale) t) ((scale : ℝ) * value (denominator p) t),
    abs_of_pos (mul_pos hs hd)] at triangle
  rw [speedBound]
  push_cast
  rw [← value_half]
  linarith only [triangle, err]

theorem continuedDensity_le_upper {p : ℚ[X]} (shape : Shape p) {numerator scale : ℚ}
    (hnum : 0 ≤ numerator) (hscale : 0 < scale) {t : ℝ} (ht : t ∈ Icc 0 1) :
    continuedDensity p t ≤ (upper p numerator scale : ℝ) := by
  have bound := ratio_le_speedBound shape hnum hscale ht
  have squares := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans bound)).mpr bound
  calc
    continuedDensity p t = (4 / 3 : ℝ) * |value (wronskian p) t / value (denominator p) t| ^ 2 := by
      rw [continuedDensity, sq_abs, div_pow]
      ring
    _ ≤ (4 / 3 : ℝ) * (speedBound p numerator scale : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left squares (by norm_num)
    _ = (upper p numerator scale : ℝ) := by norm_num [upper]

private theorem continuedDensity_continuousOn {p : ℚ[X]} (shape : Shape p) :
    ContinuousOn (continuedDensity p) (Icc 0 1) :=
  (continuousOn_const.mul ((value_continuous _).continuousOn.pow 2)).div
    (continuousOn_const.mul ((value_continuous _).continuousOn.pow 2))
    (fun _ ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (denominator_pos shape ht).ne'))

/-- The canceled expression may have a different value at a dry endpoint. Its continuous
extension gives integrability of the actual two-cell perspective. -/
theorem density_integrable {p : ℚ[X]} (shape : Shape p) : IntervalIntegrable (density p) volume 0 1 := by
  have hint : IntervalIntegrable (continuedDensity p) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (continuedDensity_continuousOn shape))
  apply hint.congr_ae
  rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  exact (density_eq shape ht).symm

/-- Scalar interval bound for the sum of the two reduced cell perspectives. -/
theorem action_le_upper {p : ℚ[X]} (shape : Shape p) {numerator scale : ℚ}
    (hnum : 0 ≤ numerator) (hscale : 0 < scale) :
    (∫ t in (0 : ℝ)..1, density p t) ≤ (upper p numerator scale : ℝ) := by
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, (upper p numerator scale : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (density_integrable shape)
        intervalIntegrable_const (fun _ ht => (density_eq shape ht).le.trans
          (continuedDensity_le_upper shape hnum hscale (Ioo_subset_Icc_self ht)))
    _ = _ := by simp

/-- The two unit squares of the fixed oriented transfer. -/
inductive Cell | donor | receiver

namespace Cell

def square : Cell → Square
  | .donor => donorCell
  | .receiver => receiverCell

def faces : Cell → ℝ → Faces
  | .donor => donorFaces
  | .receiver => receiverFaces

def amount (c : Cell) (p : ℚ[X]) (t : ℝ) : ℝ :=
  match c with
  | .donor => 1 - ReflectedProfile.receiver p t
  | .receiver => ReflectedProfile.receiver p t

def massDensity (c : Cell) (p : ℚ[X]) (t : ℝ) : ℂ → ℝ :=
  ChordTiming.uniformDensity c.square (c.amount p t)

def velocity (c : Cell) (p : ℚ[X]) (t : ℝ) : ℂ → ℂ :=
  ChordTiming.uniformVelocity c.square (c.faces (rate p t)) (c.amount p t)

abbrev spacetime (c : Cell) := FiniteAction.slabTime.prod (volume.restrict c.square.cell)

abbrev kinetic (c : Cell) (p : ℚ[X]) :=
  FiniteAction.actionDensity (c.massDensity p) (c.velocity p)

private theorem side_one (c : Cell) : c.square.side = 1 := by cases c <;> rfl

private theorem amount_nonneg (c : Cell) {p : ℚ[X]} (shape : Shape p) {t : ℝ}
    (ht : t ∈ Icc 0 1) : 0 ≤ c.amount p t := by
  have hd := (denominator_pos shape ht).le
  cases c with
  | receiver => exact div_nonneg (sq_nonneg _) hd
  | donor =>
    change 0 ≤ 1 - ReflectedProfile.receiver p t
    rw [donor_eq shape ht]
    exact div_nonneg (sq_nonneg _) hd

private theorem amount_pos (c : Cell) {p : ℚ[X]} (shape : Shape p) {t : ℝ}
    (ht : t ∈ Ioo 0 1) : 0 < c.amount p t := by
  cases c with
  | receiver => exact (wet_interior shape ht).1
  | donor => exact (wet_interior shape ht).2

/-- The decoded uniform mass and velocity realize the prescribed RT₀ momentum on the
whole closed time interval. The zero rate at either endpoint supplies the dry-cell case. -/
theorem realizes (c : Cell) {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    RealizesCell c.square (c.faces (rate p t)) (c.amount p t) (c.massDensity p t) (c.velocity p t) := by
  apply ChordTiming.realizes_uniform _ _ _ (c.amount_nonneg shape ht)
  rcases ht.1.eq_or_lt with h₀ | h₀
  · right
    rw [← h₀, (endpoints shape).2.2.1]
    cases c <;> rfl
  rcases ht.2.lt_or_eq with h₁ | h₁
  · exact Or.inl (c.amount_pos shape ⟨h₀, h₁⟩)
  · right
    rw [h₁, (endpoints shape).2.2.2]
    cases c <;> rfl

/-- The decoded density obeys the local continuity equation at every point of its square. -/
theorem continuity (c : Cell) {p : ℚ[X]} (shape : Shape p) {t : ℝ} (ht : t ∈ Icc 0 1) (z : ℂ) :
    HasDerivAt (fun s => c.massDensity p s z)
      (-planarDivergence ((c.faces (rate p t)).onSquare c.square) z) t := by
  simp only [massDensity, ChordTiming.uniformDensity, c.side_one, one_pow, div_one]
  cases c with
  | donor => exact (cell_continuity shape ht z).1
  | receiver => exact (cell_continuity shape ht z).2

/-- Factor multiplying the fixed unit-flux field's squared norm. -/
private def timeFactor (c : Cell) (p : ℚ[X]) (t : ℝ) : ℝ := rate p t ^ 2 / c.amount p t

private theorem timeFactor_sum (p : ℚ[X]) (t : ℝ) :
    (Cell.receiver.timeFactor p t + Cell.donor.timeFactor p t) / 3 = density p t := by
  simp only [timeFactor, amount, density, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem timeFactor_integrable (c : Cell) {p : ℚ[X]} (shape : Shape p) :
    Integrable (c.timeFactor p) FiniteAction.slabTime := by
  have hr : ContinuousOn (ReflectedProfile.receiver p) (Icc 0 1) := fun _ ht =>
    (receiver_hasDerivAt shape ht).continuousAt.continuousWithinAt
  have hm : ContinuousOn (c.amount p) (Icc 0 1) := by
    cases c with
    | receiver => exact hr
    | donor => exact continuousOn_const.sub hr
  have hc : ContinuousOn (c.timeFactor p) (Ioo 0 1) :=
    ((rate_continuousOn shape).mono Ioo_subset_Icc_self).pow 2 |>.div
      (hm.mono Ioo_subset_Icc_self) (fun _ ht => (c.amount_pos shape ht).ne')
  have total : Integrable (density p) FiniteAction.slabTime :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (density_integrable shape)
  apply (total.const_mul 3).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  have positive (d : Cell) : 0 ≤ d.timeFactor p t := div_nonneg (sq_nonneg _) (d.amount_pos shape ht).le
  rw [Real.norm_eq_abs, abs_of_nonneg (positive c), ← timeFactor_sum]
  cases c <;> linarith only [positive .donor, positive .receiver]

private theorem current_smul (c : Cell) (v : ℝ) (z : ℂ) :
    (c.faces v).onSquare c.square z = v • (c.faces 1).onSquare c.square z := by
  cases c <;> apply Complex.ext <;>
    simp [square, faces, donorFaces, receiverFaces, Faces.onSquare, Faces.parent,
      Navier.HangingFaceFlux.RepairContract.PhysicalRT0.ParentRT0.eval, Complex.real_smul]
  ring

private theorem kinetic_factor (c : Cell) (p : ℚ[X]) (tz : ℝ × ℂ) :
    c.kinetic p tz = c.timeFactor p tz.1 * ‖(c.faces 1).onSquare c.square tz.2‖ ^ 2 := by
  simp only [kinetic, FiniteAction.actionDensity, velocity, massDensity, ChordTiming.uniformVelocity,
    ChordTiming.uniformDensity, c.side_one, one_pow, div_one, c.current_smul (rate p tz.1), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, timeFactor]
  by_cases hm : c.amount p tz.1 = 0
  · simp [hm]
  · field_simp [hm]

private theorem spatial_integral (c : Cell) :
    (∫ z in c.square.cell, ‖(c.faces 1).onSquare c.square z‖ ^ 2) = 1 / 3 := by
  rw [Faces.integral_sq, c.side_one]
  cases c <;> norm_num [faces, receiverFaces, donorFaces, Faces.meanSq]

/-- Integrability and the exact spatial factor for each material kinetic energy. -/
private theorem integrated_kinetic (c : Cell) {p : ℚ[X]} (shape : Shape p) :
    Integrable (c.kinetic p) c.spacetime ∧
      (∫ tz, c.kinetic p tz ∂c.spacetime) = (∫ t, c.timeFactor p t ∂FiniteAction.slabTime) / 3 := by
  let spatial := fun z => ‖(c.faces 1).onSquare c.square z‖ ^ 2
  have hc : Continuous ((c.faces 1).onSquare c.square) := by
    change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
    simp only [Faces.parent]
    fun_prop
  have his : Integrable spatial (volume.restrict c.square.cell) :=
    c.square.integrable_cell (hc.norm.pow 2).continuousOn
  constructor
  · exact ((c.timeFactor_integrable shape).mul_prod his).congr
      (.of_forall fun tz => (c.kinetic_factor p tz).symm)
  · simp only [c.kinetic_factor]
    rw [integral_prod_mul (μ := FiniteAction.slabTime) (ν := volume.restrict c.square.cell)
      (c.timeFactor p) spatial, show (∫ z in c.square.cell, spatial z) = 1 / 3 from c.spatial_integral]
    ring

end Cell

/-- Strict first contact for the actual spatial integral of the receiver density. -/
theorem physical_first_contact {p : ℚ[X]} (shape : Shape p) :
    (∫ z in receiverCell.cell, Cell.receiver.massDensity p (1 / 2) z) = 1 / 2 ∧
    ∀ t ∈ Ico 0 (1 / 2), (∫ z in receiverCell.cell, Cell.receiver.massDensity p t z) < 1 / 2 := by
  constructor
  · exact (Cell.receiver.realizes shape half_mem).total.trans (first_contact shape).1
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans half_mem.2⟩
    exact (Cell.receiver.realizes shape ht').total.trans_lt ((first_contact shape).2 t ht)

/-- The sum of the two actual space-time kinetic integrals equals the scalar price integral.
Both product integrands are integrable even though each cell has a dry endpoint. -/
theorem physical_action {p : ℚ[X]} (shape : Shape p) :
    Integrable (Cell.receiver.kinetic p) Cell.receiver.spacetime ∧
    Integrable (Cell.donor.kinetic p) Cell.donor.spacetime ∧
    (∫ tz, Cell.receiver.kinetic p tz ∂Cell.receiver.spacetime) +
      (∫ tz, Cell.donor.kinetic p tz ∂Cell.donor.spacetime) = ∫ t in (0 : ℝ)..1, density p t := by
  obtain ⟨ir, er⟩ := Cell.receiver.integrated_kinetic shape
  obtain ⟨id, ed⟩ := Cell.donor.integrated_kinetic shape
  refine ⟨ir, id, ?_⟩
  rw [er, ed, ← add_div, ← integral_add (Cell.receiver.timeFactor_integrable shape)
    (Cell.donor.timeFactor_integrable shape), ← integral_div]
  calc
    _ = ∫ t, density p t ∂FiniteAction.slabTime :=
      integral_congr_ae (.of_forall fun t => Cell.timeFactor_sum p t)
    _ = _ := ((intervalIntegral.integral_of_le zero_le_one).trans integral_Ioc_eq_integral_Ioo).symm

/-- The exact rational price bounds the sum of kinetic actions of the two constructed
density and velocity fields on their physical space-time products. -/
theorem physical_action_le_upper {p : ℚ[X]} (shape : Shape p) {numerator scale : ℚ}
    (hnum : 0 ≤ numerator) (hscale : 0 < scale) :
    (∫ tz, Cell.receiver.kinetic p tz ∂Cell.receiver.spacetime) +
      (∫ tz, Cell.donor.kinetic p tz ∂Cell.donor.spacetime) ≤ (upper p numerator scale : ℝ) :=
  (physical_action shape).2.2.trans_le (action_le_upper shape hnum hscale)

theorem linear_shape : Shape (X : ℚ[X]) := by
  refine ⟨by simp, by simp, by simp, ⟨0, 0, by simp, ?_⟩⟩
  simp [tailUpper]

/-- The linear witness with ratio proposal zero has the report's exact coarse price. -/
theorem linear_upper : upper (X : ℚ[X]) 0 1 = 64 / 3 := by
  have hw : wronskian (X : ℚ[X]) = 1 := by simp [wronskian, reflected]
  have oneSupport : (1 : ℚ[X]).support = {0} := by
    simpa only [map_one] using (Polynomial.support_C (one_ne_zero : (1 : ℚ) ≠ 0))
  norm_num [upper, speedBound, residual, coefficientNorm, hw, oneSupport]


end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ReflectedProfile
