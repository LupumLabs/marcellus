import Navier.Channel3.Certificate.TrajectoryJump

/-! Fixed-degree coefficient identities for the actual source operators. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryPolynomial

open FaceTable PressureGraph WallOperators TrajectoryPath TrajectoryAlgebra
noncomputable section

def weights2 (s : ℝ) : Fin 3 → ℝ := ![(1-s)^2, 2*s*(1-s), s^2]
def weights4 (s : ℝ) : Fin 5 → ℝ := ![(1-s)^4, 4*s*(1-s)^3, 6*s^2*(1-s)^2, 4*s^3*(1-s), s^4]

def eval2 {ι : Type*} (v : Fin 3 → ι → ℝ) (s : ℝ) : ι → ℝ := ∑ i, weights2 s i • v i
def eval4 {ι : Type*} (v : Fin 5 → ι → ℝ) (s : ℝ) : ι → ℝ := ∑ i, weights4 s i • v i

def lerp {ι : Type*} (v0 v1 : ι → ℝ) (s : ℝ) : ι → ℝ := (1-s) • v0 + s • v1

theorem eval2_expand {ι : Type*} (v : Fin 3 → ι → ℝ) (s : ℝ) :
    eval2 v s = (1-s)^2 • v 0 + (2*s*(1-s)) • v 1 + s^2 • v 2 := by
  simp [eval2, weights2, Fin.sum_univ_three]

theorem eval4_expand {ι : Type*} (v : Fin 5 → ι → ℝ) (s : ℝ) :
    eval4 v s = (1-s)^4 • v 0 + (4*s*(1-s)^3) • v 1 + (6*s^2*(1-s)^2) • v 2 +
      (4*s^3*(1-s)) • v 3 + s^4 • v 4 := by
  simp [eval4, weights4, Fin.sum_univ_succ, add_assoc]

theorem weights2_sum (s : ℝ) : ∑ i, weights2 s i = 1 := by
  simp [weights2, Fin.sum_univ_three]
  ring

theorem weights4_sum (s : ℝ) : ∑ i, weights4 s i = 1 := by
  simp [weights4, Fin.sum_univ_succ]
  ring

theorem weights2_nonnegative (s : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) : 0 ≤ weights2 s i := by
  have h0 := inside.1
  have h1 := sub_nonneg.mpr inside.2
  fin_cases i <;> norm_num [weights2] <;> positivity

theorem weights4_nonnegative (s : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin 5) : 0 ≤ weights4 s i := by
  have h0 := inside.1
  have h1 := sub_nonneg.mpr inside.2
  fin_cases i <;> norm_num [weights4] <;> positivity

def controls {ι : Type*} (t0 t1 t2 : ℝ) (u0 u1 u2 : ι → ℝ) : Fin 3 → ι → ℝ :=
  let a := t1-t0
  let b := t2-t1
  let h := t2-t0
  ![(2*a*b) • u0, h^2 • u1 - b^2 • u0 - a^2 • u2, (2*a*b) • u2]

def denominator (t0 t1 t2 : ℝ) : ℝ := 2*(t1-t0)*(t2-t1)
def residualDenominator (t0 t1 t2 : ℝ) : ℝ := 12*(t2-t0)*denominator t0 t1 t2^2

theorem denominator_positive (t0 t1 t2 : ℝ) (first : t0<t1) (second : t1<t2) :
    0 < denominator t0 t1 t2 := by unfold denominator; positivity

theorem residualDenominator_positive (t0 t1 t2 : ℝ) (first : t0<t1) (second : t1<t2) :
    0 < residualDenominator t0 t1 t2 := by
  have := denominator_positive t0 t1 t2 first second
  have := sub_pos.mpr (first.trans second)
  unfold residualDenominator
  positivity

theorem quadratic_controls (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid)
    (first : t0<t1) (second : t1<t2) (t : ℝ) :
    denominator t0 t1 t2 • TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2 t =
      eval2 (controls t0 t1 t2 u0 u1 u2) ((t-t0)/(t2-t0)) := by
  have a : t1-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt first)
  have b : t2-t1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt second)
  have h : t2-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (first.trans second))
  have ab : t1-t2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt second)
  rw [eval2_expand]
  funext face
  simp [controls, denominator, TrajectoryPath.quadratic, lagrange1, lagrange2,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [a, b, h, ab]
  ring

theorem quadratic_derivative_controls (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid)
    (first : t0<t1) (second : t1<t2) (t : ℝ) :
    ((t2-t0)*denominator t0 t1 t2) • quadraticDot grid t0 t1 t2 u0 u1 u2 t =
      2 • lerp (controls t0 t1 t2 u0 u1 u2 1 - controls t0 t1 t2 u0 u1 u2 0)
        (controls t0 t1 t2 u0 u1 u2 2 - controls t0 t1 t2 u0 u1 u2 1) ((t-t0)/(t2-t0)) := by
  have a : t1-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt first)
  have b : t2-t1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt second)
  have h : t2-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (first.trans second))
  have ab : t1-t2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt second)
  funext face
  simp [controls, denominator, quadraticDot, lerp, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [a, b, h, ab]
  ring

def elevation {ι : Type*} (v : Fin 3 → ι → ℝ) : Fin 5 → ι → ℝ :=
  ![12 • v 0, 6 • (v 0+v 1), 2 • (v 0+4 • v 1+v 2), 6 • (v 1+v 2), 12 • v 2]

def derivativeControls (q : ℝ) {ι : Type*} (v : Fin 3 → ι → ℝ) : Fin 5 → ι → ℝ :=
  let a := v 1-v 0
  let b := v 2-v 1
  ![(24*q) • a, (18*q) • a+(6*q) • b, (12*q) • a+(12*q) • b,
    (6*q) • a+(18*q) • b, (24*q) • b]

def convectionControls (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v : Fin 3 → Field grid) : Fin 5 → Field grid :=
  let b := B grid admitted c
  ![12 • b (v 0) (v 0), 6 • (b (v 0) (v 1)+b (v 1) (v 0)),
    2 • (b (v 0) (v 2)+4 • b (v 1) (v 1)+b (v 2) (v 0)),
    6 • (b (v 1) (v 2)+b (v 2) (v 1)), 12 • b (v 2) (v 2)]

theorem elevation_value {ι : Type*} (v : Fin 3 → ι → ℝ) (s : ℝ) :
    eval4 (elevation v) s = 12 • eval2 v s := by
  rw [eval4_expand, eval2_expand]
  funext face
  simp [elevation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem derivativeControls_value {ι : Type*} (q : ℝ) (v : Fin 3 → ι → ℝ) (s : ℝ) :
    eval4 (derivativeControls q v) s = (24*q) • lerp (v 1-v 0) (v 2-v 1) s := by
  rw [eval4_expand]
  funext face
  simp [derivativeControls, lerp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem convectionControls_value (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v : Fin 3 → Field grid) (s : ℝ) :
    eval4 (convectionControls grid admitted c v) s = 12 • CenteredTransport.convection grid admitted c (eval2 v s) := by
  rw [eval4_expand, eval2_expand, ← self_eq]
  simp only [add_left, add_right, smul_left, smul_right]
  funext face
  simp [convectionControls, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def linearControls (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (v : Fin 3 → Field grid) (p : Fin 3 → Cells grid → ℝ) : Fin 3 → Field grid :=
  fun i => viscousMap grid admitted rate (v i)+gradientMap grid admitted c (p i)

def residualControls (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (h q : ℝ) (v : Fin 3 → Field grid) (p : Fin 3 → Cells grid → ℝ) : Fin 5 → Field grid :=
  fun i => derivativeControls q v i + (h*q) • elevation (linearControls grid admitted c rate v p) i +
    h • convectionControls grid admitted c v i

theorem eval2_linear (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (v : Fin 3 → Field grid) (p : Fin 3 → Cells grid → ℝ) (s : ℝ) :
    eval2 (linearControls grid admitted c rate v p) s =
      viscousMap grid admitted rate (eval2 v s)+gradientMap grid admitted c (eval2 p s) := by
  simp only [eval2, linearControls, map_sum, map_smul, smul_add, sum_add_distrib]

theorem residualControls_value (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (h q : ℝ) (v : Fin 3 → Field grid) (p : Fin 3 → Cells grid → ℝ) (s : ℝ) :
    eval4 (residualControls grid admitted c rate h q v p) s =
      (24*q) • lerp (v 1-v 0) (v 2-v 1) s +
      (12*h*q) • (viscousMap grid admitted rate (eval2 v s)+gradientMap grid admitted c (eval2 p s)) +
      (12*h) • CenteredTransport.convection grid admitted c (eval2 v s) := by
  have split : eval4 (residualControls grid admitted c rate h q v p) s =
      eval4 (derivativeControls q v) s + (h*q) • eval4 (elevation (linearControls grid admitted c rate v p)) s +
        h • eval4 (convectionControls grid admitted c v) s := by
    rw [eval4_expand, eval4_expand, eval4_expand, eval4_expand]
    funext face
    simp [residualControls, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [split, derivativeControls_value, elevation_value, eval2_linear, convectionControls_value]
  funext face
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def pressureCurve (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (p0 p1 p2 : Cells grid → ℝ) (t : ℝ) : Cells grid → ℝ :=
  p0+lagrange1 t0 t1 t2 t • (p1-p0)+lagrange2 t0 t1 t2 t • (p2-p0)

theorem pressure_controls (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (p0 p1 p2 : Cells grid → ℝ)
    (first : t0<t1) (second : t1<t2) (t : ℝ) :
    denominator t0 t1 t2 • pressureCurve grid t0 t1 t2 p0 p1 p2 t =
      eval2 (controls t0 t1 t2 p0 p1 p2) ((t-t0)/(t2-t0)) := by
  have a : t1-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt first)
  have b : t2-t1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt second)
  have h : t2-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (first.trans second))
  have ab : t1-t2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt second)
  rw [eval2_expand]
  funext cell
  simp [controls, denominator, pressureCurve, lagrange1, lagrange2,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [a, b, h, ab]
  ring

theorem convection_scale (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : ℝ) (w : Field grid) :
    CenteredTransport.convection grid admitted c (q • w) = q^2 • CenteredTransport.convection grid admitted c w := by
  rw [← self_eq, smul_left, smul_right, self_eq, smul_smul, pow_two]

theorem scaled_raw (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (h q : ℝ) (w dot : Field grid) (p : Cells grid → ℝ) :
    (12*h*q^2) • rawResidual grid admitted c rate w dot (-gradientMap grid admitted c p) =
      (12*q) • ((h*q) • dot) +
      (12*h*q) • (viscousMap grid admitted rate (q • w)+gradientMap grid admitted c (q • p)) +
      (12*h) • CenteredTransport.convection grid admitted c (q • w) := by
  rw [convection_scale]
  simp only [rawResidual, map_smul]
  funext face
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem quadratic_raw_numerator (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid) (p0 p1 p2 : Cells grid → ℝ)
    (first : t0<t1) (second : t1<t2) (t : ℝ) :
    residualDenominator t0 t1 t2 • rawResidual grid admitted c rate
      (TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2 t) (quadraticDot grid t0 t1 t2 u0 u1 u2 t)
      (-gradientMap grid admitted c (pressureCurve grid t0 t1 t2 p0 p1 p2 t)) =
      eval4 (residualControls grid admitted c rate (t2-t0) (denominator t0 t1 t2)
        (controls t0 t1 t2 u0 u1 u2) (controls t0 t1 t2 p0 p1 p2)) ((t-t0)/(t2-t0)) := by
  rw [residualDenominator, scaled_raw, quadratic_derivative_controls grid t0 t1 t2 u0 u1 u2 first second t,
    quadratic_controls grid t0 t1 t2 u0 u1 u2 first second t,
    pressure_controls grid t0 t1 t2 p0 p1 p2 first second t, residualControls_value]
  funext face
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem gradient_force_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (p : Cells grid → ℝ) :
    Projection.P grid admitted c positive (0-(-gradientMap grid admitted c p)) = 0 := by
  simpa only [sub_neg_eq_add, zero_add] using StageResidual.P_gradient grid admitted c positive p

def affineResidualControls (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (h : ℝ) (u0 u1 : Field grid) (p0 p1 : Cells grid → ℝ) : Fin 3 → Field grid :=
  let a0 := viscousMap grid admitted rate u0+gradientMap grid admitted c p0
  let a1 := viscousMap grid admitted rate u1+gradientMap grid admitted c p1
  let b := B grid admitted c
  ![2 • (u1-u0)+(2*h) • (a0+b u0 u0),
    2 • (u1-u0)+h • (a0+a1+b u0 u1+b u1 u0),
    2 • (u1-u0)+(2*h) • (a1+b u1 u1)]

theorem affine_as_lerp (grid : ChannelLayout3) (t0 t1 : ℝ) (u0 u1 : Field grid) (t : ℝ) :
    affine grid t0 t1 u0 u1 t = lerp u0 u1 ((t-t0)/(t1-t0)) := by
  funext face
  simp only [affine, lerp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem affine_raw_numerator (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (t0 t1 : ℝ) (u0 u1 : Field grid) (p0 p1 : Cells grid → ℝ)
    (order : t0<t1) (t : ℝ) :
    (2*(t1-t0)) • rawResidual grid admitted c rate (affine grid t0 t1 u0 u1 t)
      (affineDot grid t0 t1 u0 u1) (-gradientMap grid admitted c (lerp p0 p1 ((t-t0)/(t1-t0)))) =
      eval2 (affineResidualControls grid admitted c rate (t1-t0) u0 u1 p0 p1) ((t-t0)/(t1-t0)) := by
  have h : t1-t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt order)
  rw [affine_as_lerp, eval2_expand]
  simp only [rawResidual, lerp, map_add, map_smul, ← self_eq, add_left, add_right, smul_left, smul_right]
  funext face
  simp [affineResidualControls, affineDot, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [h]
  ring

def left2 {ι : Type*} (v : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  ![v 0, (1/2 : ℝ) • (v 0+v 1), (1/4 : ℝ) • (v 0+2 • v 1+v 2)]
def right2 {ι : Type*} (v : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  ![(1/4 : ℝ) • (v 0+2 • v 1+v 2), (1/2 : ℝ) • (v 1+v 2), v 2]

def left4 {ι : Type*} (v : Fin 5 → ι → ℝ) : Fin 5 → ι → ℝ :=
  ![v 0, (1/2 : ℝ) • (v 0+v 1), (1/4 : ℝ) • (v 0+2 • v 1+v 2),
    (1/8 : ℝ) • (v 0+3 • v 1+3 • v 2+v 3),
    (1/16 : ℝ) • (v 0+4 • v 1+6 • v 2+4 • v 3+v 4)]
def right4 {ι : Type*} (v : Fin 5 → ι → ℝ) : Fin 5 → ι → ℝ :=
  ![(1/16 : ℝ) • (v 0+4 • v 1+6 • v 2+4 • v 3+v 4),
    (1/8 : ℝ) • (v 1+3 • v 2+3 • v 3+v 4),
    (1/4 : ℝ) • (v 2+2 • v 3+v 4), (1/2 : ℝ) • (v 3+v 4), v 4]

theorem left2_value {ι : Type*} (v : Fin 3 → ι → ℝ) (s : ℝ) : eval2 (left2 v) s = eval2 v (s/2) := by
  rw [eval2_expand, eval2_expand]
  funext face
  simp [left2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem right2_value {ι : Type*} (v : Fin 3 → ι → ℝ) (s : ℝ) : eval2 (right2 v) s = eval2 v ((1+s)/2) := by
  rw [eval2_expand, eval2_expand]
  funext face
  simp [right2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem left4_value {ι : Type*} (v : Fin 5 → ι → ℝ) (s : ℝ) : eval4 (left4 v) s = eval4 v (s/2) := by
  rw [eval4_expand, eval4_expand]
  funext face
  simp [left4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem right4_value {ι : Type*} (v : Fin 5 → ι → ℝ) (s : ℝ) : eval4 (right4 v) s = eval4 v ((1+s)/2) := by
  rw [eval4_expand, eval4_expand]
  funext face
  simp [right4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem split_coordinate (s : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1) :
    (∃ z ∈ Set.Icc (0 : ℝ) 1, s=z/2) ∨ (∃ z ∈ Set.Icc (0 : ℝ) 1, s=(1+z)/2) := by
  by_cases left : s≤1/2
  · exact Or.inl ⟨2*s, ⟨by linarith [inside.1], by linarith⟩, by ring⟩
  · exact Or.inr ⟨2*s-1, ⟨by linarith, by linarith [inside.2]⟩, by ring⟩

end
end Navier.Channel3.Certificate.TrajectoryPolynomial
