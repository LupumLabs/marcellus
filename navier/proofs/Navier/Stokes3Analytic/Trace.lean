import Navier.Stokes3Analytic.Pressure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The Fourier observation bridge for terminal patch traction.

A field `u(x) = ∑_l z l e^{i kappa l · x}` with pressure `p(x) = ∑_l p l e^{i kappa l · x}`
(mean-integral normalization, ordinary convolution) has the kinematic Cauchy traction
`sigma n = nu (grad u + grad u^T) n - p n` on a sharp axis-aligned rectangle with unit normal
`n = s e_a`, `s = ±1`. Mode `l` contributes `s (i nu (kappa_a z + z_a kappa) - p e_a)` times
the patch integral of `e^{i kappa · x}`, the plane phase times two interval integrals. Density is
not applied; reversing the normal negates the vector (`SharpSurface3`). The patch integral has
modulus at most the area, the viscous mode at most `nu |kappa| |z|` by solenoidality, and
`|kappa| <= e^{rho |kappa|} / (e rho)`, so the traction difference is at most
`area (nu / (e rho) R + P A0(v) R + q R^2)` with `(P, q)` from `Pressure.lean`. -/

namespace Navier.Stokes3Analytic.Trace

open Bilinear Pressure

/-! ### The patch -/

/-- An axis-aligned rectangle on the plane `x_axis = plane` with unit normal `± e_axis`
(`positive` selects `+`). Tangents are cyclic: `axis + 1`, `axis + 2`. `start` and `span` are
physical coordinates, not turns; spans are unwrapped, so each point counts once. -/
structure Patch where
  axis : Fin 3
  positive : Bool
  plane : ℝ
  start : Fin 2 → ℝ
  span : Fin 2 → ℝ
  span_nonneg : ∀ j, 0 ≤ span j

/-- The cyclic tangent axes. -/
def tangent (a : Fin 3) (j : Fin 2) : Fin 3 := ![a + 1, a + 2] j

/-- Physical area `h_b h_c`. -/
def Patch.area (P : Patch) : ℝ := P.span 0 * P.span 1

theorem Patch.area_nonneg (P : Patch) : 0 ≤ P.area := mul_nonneg (P.span_nonneg 0) (P.span_nonneg 1)

/-- The patch of Rust's `SharpSurface3`: plane, starts and spans in turns of the respective
periods, scaled to physical coordinates. -/
def Patch.ofTurns (L : Lengths) (axis : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (span_nonneg : ∀ j, 0 ≤ span j) : Patch where
  axis := axis
  positive := positive
  plane := L.L axis * plane
  start j := L.L (tangent axis j) * start j
  span j := L.L (tangent axis j) * span j
  span_nonneg j := mul_nonneg (L.positive _).le (span_nonneg j)

/-- `area = L_b L_c h_b h_c`, as in `SharpSurface3::new`. -/
theorem Patch.area_ofTurns (L : Lengths) (axis : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (span_nonneg : ∀ j, 0 ≤ span j) :
    (Patch.ofTurns L axis positive plane start span span_nonneg).area =
      L.L (tangent axis 0) * L.L (tangent axis 1) * span 0 * span 1 := by
  simp only [Patch.area, Patch.ofTurns]
  ring

/-- Orientation sign `s` of the normal `s e_axis`. -/
def Patch.sign (P : Patch) : ℂ := if P.positive then 1 else -1

theorem Patch.norm_sign (P : Patch) : ‖P.sign‖ = 1 := by
  unfold Patch.sign
  split_ifs <;> simp

/-- The phase `e^{i θ}`. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- `∫_s^{s + h} e^{i k x} dx`, the sinc-type factor of one tangent. -/
noncomputable def segment (k s h : ℝ) : ℂ := ∫ x in s..s + h, phase (k * x)

theorem norm_segment_le (k s : ℝ) {h : ℝ} (span : 0 ≤ h) : ‖segment k s h‖ ≤ h := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h) (C := 1)
    (f := fun x => phase (k * x)) fun x _ => (norm_phase _).le
  rwa [add_sub_cancel_left, abs_of_nonneg span, one_mul] at this

/-- The patch integral of the mode `e^{i kappa l · x}`: the plane phase times the tangent
segments. By Fubini it is the Bochner integral over the rectangle
(`Physical.patchIntegral_eq`); that identity is not used here. -/
noncomputable def patchIntegral (L : Lengths) (P : Patch) (l : Mode) : ℂ :=
  phase (kappa L l P.axis * P.plane) *
    segment (kappa L l (tangent P.axis 0)) (P.start 0) (P.span 0) *
    segment (kappa L l (tangent P.axis 1)) (P.start 1) (P.span 1)

/-- The patch integral has modulus at most the area. -/
theorem patch_integral_norm_le (L : Lengths) (P : Patch) (l : Mode) :
    ‖patchIntegral L P l‖ ≤ P.area := by
  rw [patchIntegral, norm_mul, norm_mul, norm_phase, one_mul, Patch.area]
  exact mul_le_mul (norm_segment_le _ _ (P.span_nonneg 0)) (norm_segment_le _ _ (P.span_nonneg 1))
    (norm_nonneg _) (P.span_nonneg 0)

/-! ### Viscous stress of one mode -/

/-- `(kappa_a z + z_a kappa)`: the symmetric gradient `(grad u + grad u^T) e_a` of the mode
`z e^{i kappa · x}` divided by `i`. -/
noncomputable def shear (L : Lengths) (a : Fin 3) (l : Mode) (z : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  ((kappa L l a : ℝ) : ℂ) • z + z a • kappaC L l

theorem shear_sub (L : Lengths) (a : Fin 3) (l : Mode) (z w : EuclideanSpace ℂ (Fin 3)) :
    shear L a l (z - w) = shear L a l z - shear L a l w := by
  simp only [shear, smul_sub, PiLp.sub_apply, sub_smul]
  abel

/-- The algebra of `norm_shear_le` at axis `0`: for `k · x = k · y = 0`,
`∑_i |k_0 z_i + z_0 k_i|^2 = |k|^2 |z|^2 - |k_1 z_2 - k_2 z_1|^2`. -/
theorem shear_algebra {k0 k1 k2 x0 x1 x2 y0 y1 y2 : ℝ} (hx : k0 * x0 + k1 * x1 + k2 * x2 = 0)
    (hy : k0 * y0 + k1 * y1 + k2 * y2 = 0) :
    (k0 * x0 + x0 * k0) ^ 2 + (k0 * y0 + y0 * k0) ^ 2 + ((k0 * x1 + x0 * k1) ^ 2 +
      (k0 * y1 + y0 * k1) ^ 2) + ((k0 * x2 + x0 * k2) ^ 2 + (k0 * y2 + y0 * k2) ^ 2) ≤
      (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) *
        (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)) := by
  have key : (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) *
        (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)) -
      ((k0 * x0 + x0 * k0) ^ 2 + (k0 * y0 + y0 * k0) ^ 2 + ((k0 * x1 + x0 * k1) ^ 2 +
        (k0 * y1 + y0 * k1) ^ 2) + ((k0 * x2 + x0 * k2) ^ 2 + (k0 * y2 + y0 * k2) ^ 2)) =
      (k1 * x2 - k2 * x1) ^ 2 + (k1 * y2 - k2 * y1) ^ 2 := by
    linear_combination (2 * (k1 * x1 + k2 * x2) - (k0 * x0 + k1 * x1 + k2 * x2) - 2 * k0 * x0) *
      hx + (2 * (k1 * y1 + k2 * y2) - (k0 * y0 + k1 * y1 + k2 * y2) - 2 * k0 * y0) * hy
  nlinarith [sq_nonneg (k1 * x2 - k2 * x1), sq_nonneg (k1 * y2 - k2 * y1)]

/-- If `kappa l · z = 0`, the bound `|kappa_a z + z_a kappa| <= |kappa| |z|` gives coefficient `nu`. -/
theorem norm_shear_le (L : Lengths) (a : Fin 3) (l : Mode) {z : EuclideanSpace ℂ (Fin 3)}
    (solenoidal : ∑ i, ((kappa L l i : ℝ) : ℂ) * z i = 0) :
    ‖shear L a l z‖ ≤ ‖kappa L l‖ * ‖z‖ := by
  have hx := congrArg Complex.re solenoidal
  have hy := congrArg Complex.im solenoidal
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at hx hy
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply,
    shear, kappaC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, mul_zero, ← sq]
  set k := kappa L l
  fin_cases a
  · have := shear_algebra hx hy
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · have := shear_algebra (k0 := k 1) (k1 := k 2) (k2 := k 0) (x0 := (z 1).re) (x1 := (z 2).re)
      (x2 := (z 0).re) (y0 := (z 1).im) (y1 := (z 2).im) (y2 := (z 0).im) (by linarith)
      (by linarith)
    simp only [Fin.mk_one, Fin.isValue]
    linarith
  · have := shear_algebra (k0 := k 2) (k1 := k 0) (k2 := k 1) (x0 := (z 2).re) (x1 := (z 0).re)
      (x2 := (z 1).re) (y0 := (z 2).im) (y1 := (z 0).im) (y2 := (z 1).im) (by linarith)
      (by linarith)
    simp only [Fin.reduceFinMk, Fin.isValue]
    linarith

/-! ### The traction functional -/

/-- Viscous traction `∫_patch nu (grad u + grad u^T) n`, `n = s e_axis`, of the field with
coefficients `z`. -/
noncomputable def viscous (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) :
    EuclideanSpace ℂ (Fin 3) :=
  P.sign • ∑' l, (patchIntegral L P l * (Complex.I * nu)) • shear L P.axis l (z l)

/-- Pressure traction `-∫_patch p n` of the scalar coefficients `p`. -/
noncomputable def pressureTraction (L : Lengths) (P : Patch) (p : Scalar) :
    EuclideanSpace ℂ (Fin 3) :=
  -(P.sign * ∑' l, patchIntegral L P l * p l) • EuclideanSpace.single P.axis 1

/-- The kinematic traction `∫_patch (-p I + nu (grad u + grad u^T)) n` as a complex vector. For
real fields it is real with Euclidean norm the physical one: `Reality.traction_real` and
`Reality.norm_traction_eq`. -/
noncomputable def traction (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) (p : Scalar) :
    EuclideanSpace ℂ (Fin 3) :=
  viscous nu L P z + pressureTraction L P p

/-- `x <= e^{rho x} / (e rho)` for `rho > 0`: `e^{t - 1} >= t`, so `sup x e^{-rho x} = 1/(e rho)`. -/
theorem le_exp_div {ρ : ℝ} (radius : 0 < ρ) (x : ℝ) :
    x ≤ Real.exp (ρ * x) / (Real.exp 1 * ρ) := by
  have := Real.add_one_le_exp (ρ * x - 1)
  rw [sub_add_cancel, Real.exp_sub] at this
  rw [le_div_iff₀ (by positivity)]
  have := (le_div_iff₀ (Real.exp_pos 1)).mp this
  nlinarith

/-- Termwise viscous bound: `|patch| |i nu shear| <= area nu/(e rho) w_rho |z|`. -/
theorem viscous_term_le {nu ρ : ℝ} {L : Lengths} (P : Patch) {z : Coeff} (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (solenoidal : Solenoidal L z) (l : Mode) :
    ‖(patchIntegral L P l * (Complex.I * nu)) • shear L P.axis l (z l)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ)) * (weight ρ L l * ‖z l‖) := by
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg viscosity]
  have trace : ‖kappa L l‖ ≤ weight ρ L l / (Real.exp 1 * ρ) := le_exp_div radius _
  calc ‖patchIntegral L P l‖ * nu * ‖shear L P.axis l (z l)‖
      ≤ P.area * nu * (weight ρ L l / (Real.exp 1 * ρ) * ‖z l‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (patch_integral_norm_le L P l) viscosity)
          ((norm_shear_le L P.axis l (solenoidal l)).trans
            (mul_le_mul_of_nonneg_right trace (norm_nonneg _)))
          (norm_nonneg _) (mul_nonneg P.area_nonneg viscosity)
    _ = P.area * (nu / (Real.exp 1 * ρ)) * (weight ρ L l * ‖z l‖) := by ring

theorem viscous_summable {nu ρ : ℝ} {L : Lengths} (P : Patch) {z : Coeff} (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (finite : InX ρ L z) (solenoidal : Solenoidal L z) :
    Summable fun l => (patchIntegral L P l * (Complex.I * nu)) • shear L P.axis l (z l) :=
  Summable.of_norm_bounded (finite.mul_left _) (viscous_term_le P viscosity radius solenoidal)

/-- The viscous trace: `‖viscous z‖ <= area (nu / (e rho)) ‖z‖_rho` for solenoidal `z` with
`‖z‖_rho` finite and `rho > 0`. No first moment is needed: `|kappa| <= w_rho / (e rho)`. -/
theorem viscous_trace_le {nu ρ : ℝ} {L : Lengths} (P : Patch) {z : Coeff} (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (finite : InX ρ L z) (solenoidal : Solenoidal L z) :
    ‖viscous nu L P z‖ ≤ P.area * (nu / (Real.exp 1 * ρ)) * normRho ρ L z := by
  rw [viscous, norm_smul, P.norm_sign, one_mul, normRho, ← tsum_mul_left]
  exact tsum_of_norm_bounded (finite.mul_left _).hasSum
    (viscous_term_le P viscosity radius solenoidal)

theorem weight_zero (L : Lengths) (l : Mode) : weight 0 L l = 1 := by simp [weight]

theorem pressure_term_le (L : Lengths) (P : Patch) (p : Scalar) (l : Mode) :
    ‖patchIntegral L P l * p l‖ ≤ P.area * (weight 0 L l * ‖p l‖) := by
  rw [norm_mul, weight_zero, one_mul]
  exact mul_le_mul_of_nonneg_right (patch_integral_norm_le L P l) (norm_nonneg _)

/-- The pressure trace: `‖pressureTraction p‖ <= area A0(p)` for `A0(p) = normS 0 p` finite. -/
theorem pressure_trace_le_normS {L : Lengths} (P : Patch) {p : Scalar} (finite : InS 0 L p) :
    ‖pressureTraction L P p‖ ≤ P.area * normS 0 L p := by
  rw [pressureTraction, norm_smul, norm_neg, norm_mul, P.norm_sign, one_mul, PiLp.norm_single,
    norm_one, mul_one, normS, ← tsum_mul_left]
  exact tsum_of_norm_bounded (finite.mul_left _).hasSum (pressure_term_le L P p)

/-! ### Linearity -/

theorem viscous_sub {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) :
    viscous nu L P u - viscous nu L P v = viscous nu L P (u - v) := by
  rw [viscous, viscous, viscous, ← smul_sub, ← (viscous_summable P viscosity radius finite_u
    solenoidal_u).tsum_sub (viscous_summable P viscosity radius finite_v solenoidal_v)]
  congr 1
  exact tsum_congr fun l => by rw [Pi.sub_apply, shear_sub, smul_sub]

theorem pressureTraction_sub {L : Lengths} (P : Patch) {p q : Scalar} (finite_p : InS 0 L p)
    (finite_q : InS 0 L q) :
    pressureTraction L P p - pressureTraction L P q = pressureTraction L P (p - q) := by
  have summable := fun {r : Scalar} (finite : InS 0 L r) =>
    Summable.of_norm_bounded (finite.mul_left P.area) (pressure_term_le L P r)
  have split : ∑' l, patchIntegral L P l * (p - q) l =
      ∑' l, patchIntegral L P l * p l - ∑' l, patchIntegral L P l * q l := by
    rw [← (summable finite_p).tsum_sub (summable finite_q)]
    exact tsum_congr fun l => by rw [Pi.sub_apply, mul_sub]
  rw [pressureTraction, pressureTraction, pressureTraction, ← sub_smul, split]
  congr 1
  ring

theorem inX_zero {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L z) :
    InX 0 L z :=
  finite.of_nonneg_of_le (term_nonneg 0 L z) fun l => by
    rw [weight_zero, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L l)

/-- `A0 <= A_rho` for `rho >= 0`: the weights are at least `1`. -/
theorem normRho_zero_le {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L z) :
    normRho 0 L z ≤ normRho ρ L z :=
  (inX_zero radius finite).tsum_le_tsum (fun l => by
    rw [weight_zero, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L l)) finite

/-- The pressure part of the bridge: with the convection pressures plus a common forcing
pressure `f`, `‖pressure traction difference‖ <= area A0(pressure u u - pressure v v)`. -/
theorem pressure_trace_le {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (finite_u : InX 0 L u) (finite_v : InX 0 L v) (forcing : InS 0 L f) :
    ‖pressureTraction L P (pressure L u u + f) - pressureTraction L P (pressure L v v + f)‖ ≤
      P.area * normS 0 L (pressure L u u - pressure L v v) := by
  have member := fun {a : Coeff} (finite : InX 0 L a) =>
    (pressure_estimate le_rfl finite finite).2.1
  rw [pressureTraction_sub P ((member finite_u).add forcing) ((member finite_v).add forcing),
    add_sub_add_right_eq_sub]
  have difference : InS 0 L (pressure L u u - pressure L v v) := by
    refine (Summable.add (member finite_u) (member finite_v)).of_nonneg_of_le (termS_nonneg 0 L _) fun l => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos 0 L l).le
  exact pressure_trace_le_normS P difference

/-! ### The bridge -/

/-- The bridge from pressure multipliers `(Pm, q)`: if
`A0(pressure u u - pressure v v) <= Pm A0(v) A0(u - v) + q A0(u - v)^2`, then the traction
difference is at most `area (nu/(e rho) R + Pm V0 R + q R^2)`, `R = ‖u - v‖_rho`, `V0 = A0(v)`. -/
theorem bridge_of {nu ρ Pm q : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (hP : 0 ≤ Pm) (hq : 0 ≤ q)
    (multiplier : normS 0 L (pressure L u u - pressure L v v) ≤
      Pm * normRho 0 L v * normRho 0 L (u - v) + q * normRho 0 L (u - v) ^ 2) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        Pm * normRho 0 L v * normRho ρ L (u - v) + q * normRho ρ L (u - v) ^ 2) := by
  have finite_e := finite_u.sub finite_v
  have split : traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f) =
      viscous nu L P (u - v) + (pressureTraction L P (pressure L u u + f) -
        pressureTraction L P (pressure L v v + f)) := by
    rw [traction, traction, ← viscous_sub P viscosity radius finite_u finite_v solenoidal_u
      solenoidal_v]
    abel
  have vis := viscous_trace_le P viscosity radius finite_e
    (solenoidal_sub solenoidal_u solenoidal_v)
  have pre := pressure_trace_le P (inX_zero radius.le finite_u) (inX_zero radius.le finite_v)
    forcing
  have A0 := normRho_zero_le radius.le finite_e
  have A0_nonneg := normRho_nonneg 0 L (u - v)
  have V0_nonneg := normRho_nonneg 0 L v
  have shrink : Pm * normRho 0 L v * normRho 0 L (u - v) + q * normRho 0 L (u - v) ^ 2 ≤
      Pm * normRho 0 L v * normRho ρ L (u - v) + q * normRho ρ L (u - v) ^ 2 := by
    gcongr
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have area := P.area_nonneg
  have := mul_le_mul_of_nonneg_left (multiplier.trans shrink) area
  nlinarith

/-- The observation bridge, `(P, q) = (2, 1)`: for solenoidal `u`, `v` with finite
`‖·‖_rho`, `rho > 0`, `nu >= 0` and a common forcing pressure `f` with finite `A0`,
`‖traction u - traction v‖ <= area (nu/(e rho) R + 2 V0 R + R^2)`. -/
theorem bridge {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        2 * normRho 0 L v * normRho ρ L (u - v) + 1 * normRho ρ L (u - v) ^ 2) :=
  bridge_of P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    zero_le_two zero_le_one
    (pressure_sub_le le_rfl (inX_zero radius.le finite_u) (inX_zero radius.le finite_v))

/-- The real observation bridge, `(P, q) = (1, 1/2)`, for real, solenoidal, mean-zero `u`, `v`. -/
theorem bridge_real {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (real_u : IsReal u) (real_v : IsReal v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        1 * normRho 0 L v * normRho ρ L (u - v) + 1 / 2 * normRho ρ L (u - v) ^ 2) :=
  bridge_of P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    zero_le_one (by norm_num)
    (pressure_sub_le_real le_rfl (inX_zero radius.le finite_u) (inX_zero radius.le finite_v)
      real_u real_v solenoidal_u solenoidal_v mean_u mean_v)

/-- The Rust ball: with `cv = nu/(e rho) <= c`, `A0(v) <= V`, `R <= r` and nonnegative `Pm, q`,
the bridge bound is at most `B = area (c + Pm V + q r) r`. -/
theorem bridge_le_ball {area cv c V0 V R r Pm q : ℝ} (area_nonneg : 0 ≤ area) (hc : cv ≤ c)
    (hV : V0 ≤ V) (hR : R ≤ r) (V0_nonneg : 0 ≤ V0) (R_nonneg : 0 ≤ R) (hP : 0 ≤ Pm)
    (hq : 0 ≤ q) (cv_nonneg : 0 ≤ cv) :
    area * (cv * R + Pm * V0 * R + q * R ^ 2) ≤ area * (c + Pm * V + q * r) * r := by
  have r_nonneg := R_nonneg.trans hR
  have c_nonneg := cv_nonneg.trans hc
  have V_nonneg := V0_nonneg.trans hV
  rw [mul_assoc area (c + Pm * V + q * r) r]
  refine mul_le_mul_of_nonneg_left ?_ area_nonneg
  calc cv * R + Pm * V0 * R + q * R ^ 2 ≤ c * r + Pm * V * r + q * r ^ 2 := by gcongr
    _ = (c + Pm * V + q * r) * r := by ring

/-! ### The viscous constant -/

/-- The Rust check `c e_lo rho >= nu` with `c >= 0` and `e_lo <= e` gives `nu / (e rho) <= c`. -/
theorem viscous_constant_le {nu ρ c eLo : ℝ} (radius : 0 < ρ) (c_nonneg : 0 ≤ c)
    (below : eLo ≤ Real.exp 1) (check : nu ≤ c * eLo * ρ) : nu / (Real.exp 1 * ρ) ≤ c := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left below (mul_nonneg c_nonneg radius.le)]

/-- Fixture: `nu = 1/20`, `rho = 1/50` give `nu / (e rho) = 5/(2e) <= 9196986030/10^10`, the
Rust `c_nu`, from Mathlib's `e > 27182818283/10^10`. -/
theorem fixture_viscous_constant :
    (1 / 20 : ℝ) / (Real.exp 1 * (1 / 50)) ≤ 9196986030 / 10 ^ 10 :=
  viscous_constant_le (by norm_num) (by norm_num) Real.exp_one_gt_d9.le (by norm_num)

/-- The bridge from the Rust-side checks of `ObservationBridge::new`: `0 < e_lo <=
27182818283/10^10`, `nu <= c e_lo rho`, `0 <= c`, `A0(v) <= V_0T`, `R <= r_m` and the multiplier
bound give `‖traction u - traction v‖ <= area (c + Pm V_0T + q r_m) r_m`. -/
theorem bridge_of_checks {nu ρ Pm q c eLo V r : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (hP : 0 ≤ Pm) (hq : 0 ≤ q)
    (multiplier : normS 0 L (pressure L u u - pressure L v v) ≤
      Pm * normRho 0 L v * normRho 0 L (u - v) + q * normRho 0 L (u - v) ^ 2)
    (_positive : 0 < eLo) (pinned : eLo ≤ 27182818283 / 10 ^ 10) (check : nu ≤ c * eLo * ρ)
    (c_nonneg : 0 ≤ c) (hV : normRho 0 L v ≤ V) (hR : normRho ρ L (u - v) ≤ r) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (c + Pm * V + q * r) * r := by
  have below : eLo ≤ Real.exp 1 := pinned.trans (le_of_lt (by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    exact this))
  exact (bridge_of P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v hP hq
    multiplier).trans (bridge_le_ball P.area_nonneg
      (viscous_constant_le radius c_nonneg below check) hV hR (normRho_nonneg 0 L v)
      (normRho_nonneg ρ L _) hP hq (by positivity))

/-- `bridge_of_checks` for real, solenoidal, mean-zero `u`, `v` with `(Pm, q) = (1, 1/2)`. -/
theorem bridge_of_checks_real {nu ρ c eLo V r : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (real_u : IsReal u) (real_v : IsReal v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) (positive : 0 < eLo) (pinned : eLo ≤ 27182818283 / 10 ^ 10)
    (check : nu ≤ c * eLo * ρ) (c_nonneg : 0 ≤ c) (hV : normRho 0 L v ≤ V)
    (hR : normRho ρ L (u - v) ≤ r) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤
      P.area * (c + 1 * V + 1 / 2 * r) * r :=
  bridge_of_checks P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    zero_le_one (by norm_num)
    (pressure_sub_le_real le_rfl (inX_zero radius.le finite_u) (inX_zero radius.le finite_v)
      real_u real_v solenoidal_u solenoidal_v mean_u mean_v)
    positive pinned check c_nonneg hV hR

end Navier.Stokes3Analytic.Trace

/-- info: 'Navier.Stokes3Analytic.Trace.Patch.area_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.Patch.area_nonneg

/-- info: 'Navier.Stokes3Analytic.Trace.Patch.norm_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.Patch.norm_sign

/-- info: 'Navier.Stokes3Analytic.Trace.norm_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.norm_phase

/-- info: 'Navier.Stokes3Analytic.Trace.norm_segment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.norm_segment_le

/-- info: 'Navier.Stokes3Analytic.Trace.patch_integral_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.patch_integral_norm_le

/-- info: 'Navier.Stokes3Analytic.Trace.shear_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.shear_sub

/-- info: 'Navier.Stokes3Analytic.Trace.shear_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.shear_algebra

/-- info: 'Navier.Stokes3Analytic.Trace.norm_shear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.norm_shear_le

/-- info: 'Navier.Stokes3Analytic.Trace.le_exp_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.le_exp_div

/-- info: 'Navier.Stokes3Analytic.Trace.viscous_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.viscous_term_le

/-- info: 'Navier.Stokes3Analytic.Trace.viscous_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.viscous_summable

/-- info: 'Navier.Stokes3Analytic.Trace.viscous_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.viscous_trace_le

/-- info: 'Navier.Stokes3Analytic.Trace.weight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.weight_zero

/-- info: 'Navier.Stokes3Analytic.Trace.pressure_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.pressure_term_le

/-- info: 'Navier.Stokes3Analytic.Trace.pressure_trace_le_normS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.pressure_trace_le_normS

/-- info: 'Navier.Stokes3Analytic.Trace.viscous_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.viscous_sub

/-- info: 'Navier.Stokes3Analytic.Trace.pressureTraction_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.pressureTraction_sub

/-- info: 'Navier.Stokes3Analytic.Trace.inX_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.inX_zero

/-- info: 'Navier.Stokes3Analytic.Trace.normRho_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.normRho_zero_le

/-- info: 'Navier.Stokes3Analytic.Trace.pressure_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.pressure_trace_le

/-- info: 'Navier.Stokes3Analytic.Trace.bridge_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.bridge_of

/-- info: 'Navier.Stokes3Analytic.Trace.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.bridge

/-- info: 'Navier.Stokes3Analytic.Trace.bridge_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.bridge_real

/-- info: 'Navier.Stokes3Analytic.Trace.bridge_le_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.bridge_le_ball

/-- info: 'Navier.Stokes3Analytic.Trace.viscous_constant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.viscous_constant_le

/-- info: 'Navier.Stokes3Analytic.Trace.fixture_viscous_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.fixture_viscous_constant

/-- info: 'Navier.Stokes3Analytic.Trace.Patch.area_ofTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.Patch.area_ofTurns

/-- info: 'Navier.Stokes3Analytic.Trace.bridge_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.bridge_of_checks

/-- info: 'Navier.Stokes3Analytic.Trace.bridge_of_checks_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Trace.bridge_of_checks_real
