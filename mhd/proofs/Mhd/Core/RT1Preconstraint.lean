import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Exact cell preconstraint for the rectangular RT1 trim

The coordinates are centered on `[-1/2, 1/2]`. The diagonal spacings are nonzero,
so the algebra applies in particular to positive rectangular cells over `ℝ`.
Every face stores the raw physical component coefficients in the positive
coordinate orientation. The transverse axes are in increasing order.
-/

namespace Mhd.RT1Preconstraint

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

inductive Axis
  | x | y | z
  deriving DecidableEq

def Axis.transverse : Axis → Axis × Axis
  | .x => (.y, .z)
  | .y => (.x, .z)
  | .z => (.x, .y)

structure Spacing (K : Type*) [Zero K] where
  x : K
  y : K
  z : K
  x_ne : x ≠ 0
  y_ne : y ≠ 0
  z_ne : z ≠ 0

/-- The coefficients of `1, s, t, s * t` on the face. -/
@[ext] structure Bilinear (K : Type*) where
  constant : K
  first : K
  second : K
  mixed : K

@[ext] structure FacePair (K : Type*) where
  minus : Bilinear K
  plus : Bilinear K

@[ext] structure Traces (K : Type*) where
  x : FacePair K
  y : FacePair K
  z : FacePair K

def Traces.face (f : Traces K) : Axis → FacePair K
  | .x => f.x
  | .y => f.y
  | .z => f.z

/-- A single index denotes the constant transverse coefficient. In a two-index
coefficient the first index is the normal component and the second is transverse. -/
@[ext] structure Bubbles (K : Type*) where
  x : K
  y : K
  z : K
  xy : K
  xz : K
  yx : K
  yz : K
  zx : K
  zy : K

@[ext] structure Trimmed (K : Type*) where
  traces : Traces K
  bubbles : Bubbles K

abbrev CellPolynomial (K : Type*) [CommSemiring K] := MvPolynomial Axis K

def Bilinear.polynomial (f : Bilinear K) (i : Axis) : CellPolynomial K :=
  let (j, l) := i.transverse
  C f.constant + C f.first * X j + C f.second * X l + C f.mixed * X j * X l

def Bubbles.transverse (b : Bubbles K) : Axis → Bilinear K
  | .x => ⟨b.x, b.xy, b.xz, 0⟩
  | .y => ⟨b.y, b.yx, b.yz, 0⟩
  | .z => ⟨b.z, b.zx, b.zy, 0⟩

def normalBubble (i : Axis) : CellPolynomial K := (X i) ^ 2 - C (1 / 4)

def Trimmed.field (w : Trimmed K) (i : Axis) : CellPolynomial K :=
  (C (1 / 2) - X i) * (w.traces.face i).minus.polynomial i +
    (C (1 / 2) + X i) * (w.traces.face i).plus.polynomial i +
    normalBubble i * (w.bubbles.transverse i).polynomial i

/-- Substitute a normal coordinate while preserving both transverse coordinates. -/
def normalSlice (i : Axis) (s : K) : CellPolynomial K →+* CellPolynomial K :=
  eval₂Hom C (fun j => if j = i then C s else X j)

omit [CharZero K] in
private theorem normalSlice_bilinear (f : Bilinear K) (i : Axis) (s : K) :
    normalSlice i s (f.polynomial i) = f.polynomial i := by
  cases i <;> simp [normalSlice, Bilinear.polynomial, Axis.transverse]

omit [CharZero K] in
private theorem normalSlice_C (i : Axis) (s a : K) :
    normalSlice i s (C a) = C a := by simp [normalSlice]

omit [CharZero K] in
private theorem normalSlice_X (i : Axis) (s : K) :
    normalSlice i s (X i) = C s := by simp [normalSlice]

omit [CharZero K] in
private theorem normalSlice_field (w : Trimmed K) (i : Axis) (s : K) :
    normalSlice i s (w.field i) = C (1 / 2 - s) * (w.traces.face i).minus.polynomial i +
      C (1 / 2 + s) * (w.traces.face i).plus.polynomial i +
      C (s ^ 2 - 1 / 4) * (w.bubbles.transverse i).polynomial i := by
  simp only [Trimmed.field, normalBubble, map_add, map_sub, map_mul, map_pow,
    normalSlice_bilinear, normalSlice_C, normalSlice_X]

theorem normal_trace_minus (w : Trimmed K) (i : Axis) :
    normalSlice i (-1 / 2) (w.field i) = (w.traces.face i).minus.polynomial i := by
  rw [normalSlice_field]
  norm_num

theorem normal_trace_plus (w : Trimmed K) (i : Axis) :
    normalSlice i (1 / 2) (w.field i) = (w.traces.face i).plus.polynomial i := by
  rw [normalSlice_field]
  norm_num

omit [CharZero K] in
private theorem bilinear_polynomial_injective (i : Axis) :
    Function.Injective (fun f : Bilinear K => f.polynomial i) := by
  intro f g equal
  have sample (s t : K) : f.constant + f.first * s + f.second * t + f.mixed * s * t =
      g.constant + g.first * s + g.second * t + g.mixed * s * t := by
    let p : Axis → K := fun j => if j = i.transverse.1 then s else t
    have values := congrArg (eval p) equal
    cases i <;> simpa [Bilinear.polynomial, Axis.transverse, p] using values
  have origin := sample 0 0
  have first := sample 1 0
  have second := sample 0 1
  have mixed := sample 1 1
  simp only [mul_zero, mul_one, add_zero] at origin first second mixed
  apply Bilinear.ext
  · exact origin
  · linear_combination first - origin
  · linear_combination second - origin
  · linear_combination mixed - first - second + origin

private theorem normalBubble_ne_zero (i : Axis) : normalBubble (K := K) i ≠ 0 := by
  intro zero
  have atOrigin := congrArg (eval (fun _ => (0 : K))) zero
  norm_num [normalBubble] at atOrigin

/-- The raw trace and bubble coefficients distinguish the polynomial fields. -/
theorem field_injective : Function.Injective (Trimmed.field (K := K)) := by
  intro w w' equal
  have faces (i : Axis) : w.traces.face i = w'.traces.face i := by
    have sameComponent := congrFun equal i
    apply FacePair.ext
    · have sliced := congrArg (normalSlice i (-1 / 2)) sameComponent
      exact bilinear_polynomial_injective i
        ((normal_trace_minus w i).symm.trans (sliced.trans (normal_trace_minus w' i)))
    · have sliced := congrArg (normalSlice i (1 / 2)) sameComponent
      exact bilinear_polynomial_injective i
        ((normal_trace_plus w i).symm.trans (sliced.trans (normal_trace_plus w' i)))
  have sameTraces : w.traces = w'.traces := Traces.ext (faces .x) (faces .y) (faces .z)
  have bubbles (i : Axis) : w.bubbles.transverse i = w'.bubbles.transverse i := by
    have sameComponent := congrFun equal i
    simp only [Trimmed.field, sameTraces] at sameComponent
    exact bilinear_polynomial_injective i
      (mul_right_injective₀ (normalBubble_ne_zero i) (add_left_cancel sameComponent))
  refine Trimmed.ext sameTraces (Bubbles.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact congrArg Bilinear.constant (bubbles .x)
  · exact congrArg Bilinear.constant (bubbles .y)
  · exact congrArg Bilinear.constant (bubbles .z)
  · exact congrArg Bilinear.first (bubbles .x)
  · exact congrArg Bilinear.second (bubbles .x)
  · exact congrArg Bilinear.first (bubbles .y)
  · exact congrArg Bilinear.second (bubbles .y)
  · exact congrArg Bilinear.first (bubbles .z)
  · exact congrArg Bilinear.second (bubbles .z)

omit [CharZero K] in
private theorem pderiv_bilinear (f : Bilinear K) (i : Axis) : pderiv i (f.polynomial i) = 0 := by
  cases i <;> simp [Bilinear.polynomial, Axis.transverse]

omit [CharZero K] in
theorem normal_derivative (w : Trimmed K) (i : Axis) :
    pderiv i (w.field i) =
      (w.traces.face i).plus.polynomial i - (w.traces.face i).minus.polynomial i +
        2 * X i * (w.bubbles.transverse i).polynomial i := by
  simp [Trimmed.field, normalBubble, pderiv_bilinear]
  ring

/-- Physical divergence in the centered coordinates. -/
def physicalDivergence (h : Spacing K) (u : Axis → CellPolynomial K) : CellPolynomial K :=
  C (1 / h.x) * pderiv Axis.x (u .x) + C (1 / h.y) * pderiv Axis.y (u .y) +
    C (1 / h.z) * pderiv Axis.z (u .z)

def divergence (h : Spacing K) (w : Trimmed K) : CellPolynomial K := physicalDivergence h w.field

@[ext] structure DivergenceCoefficients (K : Type*) where
  constant : K
  x : K
  y : K
  z : K
  xy : K
  xz : K
  yz : K

def DivergenceCoefficients.polynomial (d : DivergenceCoefficients K) : CellPolynomial K :=
  C d.constant + C d.x * X Axis.x + C d.y * X Axis.y + C d.z * X Axis.z +
    C d.xy * X Axis.x * X Axis.y + C d.xz * X Axis.x * X Axis.z + C d.yz * X Axis.y * X Axis.z

private def point (x y z : K) : Axis → K
  | .x => x
  | .y => y
  | .z => z

omit [CharZero K] in
private theorem divergence_polynomial_eval (d : DivergenceCoefficients K) (x y z : K) :
    eval (point x y z) d.polynomial =
      d.constant + d.x * x + d.y * y + d.z * z + d.xy * x * y + d.xz * x * z + d.yz * y * z := by
  simp [DivergenceCoefficients.polynomial, point]

omit [CharZero K] in
theorem divergence_polynomial_injective :
    Function.Injective (DivergenceCoefficients.polynomial (K := K)) := by
  intro d e equal
  have atOrigin := congrArg (eval (point 0 0 0)) equal
  have atX := congrArg (eval (point 1 0 0)) equal
  have atY := congrArg (eval (point 0 1 0)) equal
  have atZ := congrArg (eval (point 0 0 1)) equal
  have atXY := congrArg (eval (point 1 1 0)) equal
  have atXZ := congrArg (eval (point 1 0 1)) equal
  have atYZ := congrArg (eval (point 0 1 1)) equal
  simp only [divergence_polynomial_eval, mul_zero, mul_one, add_zero] at atOrigin atX atY atZ atXY atXZ atYZ
  apply DivergenceCoefficients.ext
  · exact atOrigin
  · linear_combination atX - atOrigin
  · linear_combination atY - atOrigin
  · linear_combination atZ - atOrigin
  · linear_combination atXY - atX - atY + atOrigin
  · linear_combination atXZ - atX - atZ + atOrigin
  · linear_combination atYZ - atY - atZ + atOrigin

def FacePair.delta (f : FacePair K) (h : K) : Bilinear K :=
  ⟨(f.plus.constant - f.minus.constant) / h, (f.plus.first - f.minus.first) / h,
    (f.plus.second - f.minus.second) / h, (f.plus.mixed - f.minus.mixed) / h⟩

/-- Divergence of the endpoint-linear part before the bubble corrections. -/
def traceDivergence (h : Spacing K) (f : Traces K) : DivergenceCoefficients K :=
  let x := f.x.delta h.x
  let y := f.y.delta h.y
  let z := f.z.delta h.z
  ⟨x.constant + y.constant + z.constant, y.first + z.first, x.first + z.second,
    x.second + y.second, z.mixed, y.mixed, x.mixed⟩

/-- Signed mean flux through the six faces per unit cell volume. -/
def meanFlux (h : Spacing K) (f : Traces K) : K := (traceDivergence h f).constant

omit [CharZero K] in
theorem volume_mul_meanFlux (h : Spacing K) (f : Traces K) :
    h.x * h.y * h.z * meanFlux h f =
      h.y * h.z * (f.x.plus.constant - f.x.minus.constant) +
      h.x * h.z * (f.y.plus.constant - f.y.minus.constant) +
      h.x * h.y * (f.z.plus.constant - f.z.minus.constant) := by
  unfold meanFlux traceDivergence FacePair.delta
  field_simp [h.x_ne, h.y_ne, h.z_ne]

def divergenceCoefficients (h : Spacing K) (w : Trimmed K) : DivergenceCoefficients K :=
  let d := traceDivergence h w.traces
  let b := w.bubbles
  ⟨d.constant, d.x + 2 * b.x / h.x, d.y + 2 * b.y / h.y, d.z + 2 * b.z / h.z,
    d.xy + 2 * b.xy / h.x + 2 * b.yx / h.y, d.xz + 2 * b.xz / h.x + 2 * b.zx / h.z,
    d.yz + 2 * b.yz / h.y + 2 * b.zy / h.z⟩

omit [CharZero K] in
/-- These are the full physical divergence coefficients. In particular the
trilinear and all higher-degree coefficients vanish. -/
theorem divergence_eq_polynomial (h : Spacing K) (w : Trimmed K) :
    divergence h w = (divergenceCoefficients h w).polynomial := by
  simp only [divergence, physicalDivergence, normal_derivative, Bilinear.polynomial, Bubbles.transverse,
    Traces.face, Axis.transverse, divergenceCoefficients, DivergenceCoefficients.polynomial,
    traceDivergence, FacePair.delta, div_eq_mul_inv, map_add, map_sub, map_mul, map_ofNat, one_mul,
    map_zero, zero_mul, add_zero]
  ring

omit [CharZero K] in
theorem divergence_eq_constant_iff (h : Spacing K) (w : Trimmed K) (m : K) :
    divergence h w = C m ↔ divergenceCoefficients h w = ⟨m, 0, 0, 0, 0, 0, 0⟩ := by
  rw [divergence_eq_polynomial]
  have constant : (DivergenceCoefficients.mk m 0 0 0 0 0 0).polynomial = C m := by
    simp [DivergenceCoefficients.polynomial]
  rw [← constant]
  exact divergence_polynomial_injective.eq_iff

def IsPreconstrained (h : Spacing K) (w : Trimmed K) : Prop :=
  divergence h w = C (meanFlux h w.traces)

omit [CharZero K] in
theorem isPreconstrained_iff_exists_constant (h : Spacing K) (w : Trimmed K) :
    IsPreconstrained h w ↔ ∃ m : K, divergence h w = C m := by
  constructor
  · exact fun hw => ⟨meanFlux h w.traces, hw⟩
  · rintro ⟨m, constant⟩
    have coeffs := (divergence_eq_constant_iff h w m).mp constant
    have mean : meanFlux h w.traces = m := congrArg DivergenceCoefficients.constant coeffs
    simpa only [IsPreconstrained, mean] using constant

omit [CharZero K] in
theorem divergence_eq_zero_iff (h : Spacing K) (w : Trimmed K) :
    divergence h w = 0 ↔ IsPreconstrained h w ∧ meanFlux h w.traces = 0 := by
  constructor
  · intro zero
    have coeffs := (divergence_eq_constant_iff h w 0).mp (by simpa using zero)
    have balanced : meanFlux h w.traces = 0 := congrArg DivergenceCoefficients.constant coeffs
    exact ⟨by simpa [IsPreconstrained, balanced] using zero, balanced⟩
  · rintro ⟨constrained, balanced⟩
    simpa [IsPreconstrained, balanced] using constrained

@[ext] structure CurlCoordinates (K : Type*) where
  xy : K
  xz : K
  yz : K

def canonicalBubbles (h : Spacing K) (f : Traces K) : Bubbles K :=
  let d := traceDivergence h f
  ⟨-(h.x / 2) * d.x, -(h.y / 2) * d.y, -(h.z / 2) * d.z,
    -(h.x / 4) * d.xy, -(h.x / 4) * d.xz, -(h.y / 4) * d.xy,
    -(h.y / 4) * d.yz, -(h.z / 4) * d.xz, -(h.z / 4) * d.yz⟩

def canonicalLift (h : Spacing K) (f : Traces K) : Trimmed K := ⟨f, canonicalBubbles h f⟩

def addCurls (h : Spacing K) (b : Bubbles K) (z : CurlCoordinates K) : Bubbles K :=
  { b with
    xy := b.xy + h.x * z.xy
    xz := b.xz + h.x * z.xz
    yx := b.yx - h.y * z.xy
    yz := b.yz + h.y * z.yz
    zx := b.zx - h.z * z.xz
    zy := b.zy - h.z * z.yz }

def liftWithCurls (h : Spacing K) (f : Traces K) (z : CurlCoordinates K) : Trimmed K :=
  ⟨f, addCurls h (canonicalBubbles h f) z⟩

/-- The sum of the oriented plane curls. In plane `rs`, `r < s`, the `r`
component has the positive sign and the `s` component has the negative sign. -/
def curlField (h : Spacing K) (z : CurlCoordinates K) : Axis → CellPolynomial K
  | .x => C h.x * normalBubble .x * (C z.xy * X Axis.y + C z.xz * X Axis.z)
  | .y => C h.y * normalBubble .y * (C z.yz * X Axis.z - C z.xy * X Axis.x)
  | .z => -(C h.z * normalBubble .z) * (C z.xz * X Axis.x + C z.yz * X Axis.y)

omit [CharZero K] in
theorem liftWithCurls_field (h : Spacing K) (f : Traces K) (z : CurlCoordinates K) (i : Axis) :
    (liftWithCurls h f z).field i = (canonicalLift h f).field i + curlField h z i := by
  cases i <;> simp [liftWithCurls, canonicalLift, addCurls, Trimmed.field, Bilinear.polynomial,
    Bubbles.transverse, Axis.transverse, curlField] <;> ring

def readCurls (h : Spacing K) (w : Trimmed K) : CurlCoordinates K :=
  let b := canonicalBubbles h w.traces
  ⟨(w.bubbles.xy - b.xy) / h.x, (w.bubbles.xz - b.xz) / h.x,
    (w.bubbles.yz - b.yz) / h.y⟩

private theorem lift_linear (d s : K) (hs : s ≠ 0) : d + 2 * (-(s / 2) * d) / s = 0 := by
  field_simp [hs]
  ring

private theorem lift_mixed (d r s z : K) (hr : r ≠ 0) (hs : s ≠ 0) :
    d + 2 * (-(r / 4) * d + r * z) / r + 2 * (-(s / 4) * d - s * z) / s = 0 := by
  field_simp [hr, hs]
  ring

theorem liftWithCurls_preconstrained (h : Spacing K) (f : Traces K) (z : CurlCoordinates K) :
    IsPreconstrained h (liftWithCurls h f z) := by
  apply (divergence_eq_constant_iff _ _ _).mpr
  apply DivergenceCoefficients.ext
  · rfl
  · exact lift_linear _ _ h.x_ne
  · exact lift_linear _ _ h.y_ne
  · exact lift_linear _ _ h.z_ne
  · exact lift_mixed _ _ _ _ h.x_ne h.y_ne
  · exact lift_mixed _ _ _ _ h.x_ne h.z_ne
  · exact lift_mixed _ _ _ _ h.y_ne h.z_ne

omit [CharZero K] in
@[simp] theorem liftWithCurls_zero (h : Spacing K) (f : Traces K) :
    liftWithCurls h f ⟨0, 0, 0⟩ = canonicalLift h f := by
  refine Trimmed.ext rfl ?_
  apply Bubbles.ext <;> simp [liftWithCurls, canonicalLift, addCurls]

theorem divergence_canonicalLift (h : Spacing K) (f : Traces K) :
    divergence h (canonicalLift h f) = C (meanFlux h f) := by
  rw [← liftWithCurls_zero h f]
  exact liftWithCurls_preconstrained h f ⟨0, 0, 0⟩

private theorem recover_linear (d c s : K) (hs : s ≠ 0) (constraint : d + 2 * c / s = 0) :
    -(s / 2) * d = c := by
  field_simp [hs] at constraint ⊢
  linear_combination -constraint

omit [CharZero K] in
private theorem recover_forward (a c s : K) (hs : s ≠ 0) :
    a + s * ((c - a) / s) = c := by
  field_simp [hs]
  ring

private theorem recover_reverse (d c e r s : K) (hr : r ≠ 0) (hs : s ≠ 0)
    (constraint : d + 2 * c / r + 2 * e / s = 0) :
    -(s / 4) * d - s * ((c - (-(r / 4) * d)) / r) = e := by
  have candidate := lift_mixed d r s ((c - (-(r / 4) * d)) / r) hr hs
  rw [recover_forward (-(r / 4) * d) c r hr] at candidate
  have equal := add_left_cancel (candidate.trans constraint.symm)
  exact mul_right_injective₀ two_ne_zero ((div_left_inj' hs).mp equal)

omit [CharZero K] in
@[simp] theorem readCurls_liftWithCurls (h : Spacing K) (f : Traces K) (z : CurlCoordinates K) :
    readCurls h (liftWithCurls h f z) = z := by
  apply CurlCoordinates.ext <;>
    simp [readCurls, liftWithCurls, addCurls, h.x_ne, h.y_ne]

theorem liftWithCurls_readCurls (h : Spacing K) (w : Trimmed K) (hw : IsPreconstrained h w) :
    liftWithCurls h w.traces (readCurls h w) = w := by
  have coeffs := (divergence_eq_constant_iff h w (meanFlux h w.traces)).mp hw
  refine Trimmed.ext rfl ?_
  apply Bubbles.ext
  · exact recover_linear _ _ _ h.x_ne (congrArg DivergenceCoefficients.x coeffs)
  · exact recover_linear _ _ _ h.y_ne (congrArg DivergenceCoefficients.y coeffs)
  · exact recover_linear _ _ _ h.z_ne (congrArg DivergenceCoefficients.z coeffs)
  · exact recover_forward _ _ _ h.x_ne
  · exact recover_forward _ _ _ h.x_ne
  · exact recover_reverse _ _ _ _ _ h.x_ne h.y_ne (congrArg DivergenceCoefficients.xy coeffs)
  · exact recover_forward _ _ _ h.y_ne
  · exact recover_reverse _ _ _ _ _ h.x_ne h.z_ne (congrArg DivergenceCoefficients.xz coeffs)
  · exact recover_reverse _ _ _ _ _ h.y_ne h.z_ne (congrArg DivergenceCoefficients.yz coeffs)

/-- For any choice of traces, the currents with constant divergence are
parametrized by exactly three free curl coordinates. -/
def preconstraintEquiv (h : Spacing K) :
    Traces K × CurlCoordinates K ≃ {w : Trimmed K // IsPreconstrained h w} where
  toFun p := ⟨liftWithCurls h p.1 p.2, liftWithCurls_preconstrained h p.1 p.2⟩
  invFun w := (w.val.traces, readCurls h w.val)
  left_inv p := Prod.ext rfl (readCurls_liftWithCurls h p.1 p.2)
  right_inv w := Subtype.ext (liftWithCurls_readCurls h w.val w.property)

/-- Charge-free currents have the same curl coordinates and precisely the
balanced traces. -/
def solenoidalEquiv (h : Spacing K) :
    {f : Traces K // meanFlux h f = 0} × CurlCoordinates K ≃
      {w : Trimmed K // divergence h w = 0} where
  toFun p := ⟨liftWithCurls h p.1 p.2,
    (divergence_eq_zero_iff _ _).mpr ⟨liftWithCurls_preconstrained h p.1 p.2, p.1.property⟩⟩
  invFun w := (⟨w.val.traces, ((divergence_eq_zero_iff _ _).mp w.property).2⟩, readCurls h w.val)
  left_inv p := Prod.ext (Subtype.ext rfl) (readCurls_liftWithCurls h p.1 p.2)
  right_inv w := Subtype.ext
    (liftWithCurls_readCurls h w.val ((divergence_eq_zero_iff _ _).mp w.property).1)

private def zeroTraces (K : Type*) [Zero K] : Traces K :=
  let p : Bilinear K := ⟨0, 0, 0, 0⟩
  let f : FacePair K := ⟨p, p⟩
  ⟨f, f, f⟩

omit [CharZero K] in
private theorem canonicalLift_zeroTraces_field (h : Spacing K) (i : Axis) :
    (canonicalLift h (zeroTraces K)).field i = 0 := by
  cases i <;> simp [canonicalLift, canonicalBubbles, traceDivergence, FacePair.delta, zeroTraces,
    Trimmed.field, Bilinear.polynomial, Bubbles.transverse, Traces.face, Axis.transverse]

omit [CharZero K] in
private theorem zero_trace_lift_eq_curlField (h : Spacing K) (z : CurlCoordinates K) :
    (liftWithCurls h (zeroTraces K) z).field = curlField h z := by
  funext i
  rw [liftWithCurls_field, canonicalLift_zeroTraces_field, zero_add]

theorem curlField_zero_normal (h : Spacing K) (z : CurlCoordinates K) (i : Axis) :
    normalSlice i (-1 / 2) (curlField h z i) = 0 ∧
      normalSlice i (1 / 2) (curlField h z i) = 0 := by
  rw [← zero_trace_lift_eq_curlField]
  simp only [normal_trace_minus, normal_trace_plus]
  cases i <;> simp [liftWithCurls, Traces.face, zeroTraces, Bilinear.polynomial, Axis.transverse]

theorem curlField_divergence (h : Spacing K) (z : CurlCoordinates K) :
    physicalDivergence h (curlField h z) = 0 := by
  rw [← zero_trace_lift_eq_curlField]
  simpa [IsPreconstrained, divergence, meanFlux, traceDivergence, FacePair.delta,
    zeroTraces, liftWithCurls] using liftWithCurls_preconstrained h (zeroTraces K) z

theorem curlField_injective (h : Spacing K) : Function.Injective (curlField h) := by
  intro z z' equal
  have lifted : liftWithCurls h (zeroTraces K) z = liftWithCurls h (zeroTraces K) z' := by
    apply field_injective
    simpa only [zero_trace_lift_eq_curlField] using equal
  simpa only [readCurls_liftWithCurls] using congrArg (readCurls h) lifted

/-- The only nonzero face coefficient is `h_y * t_x` on the positive `y` face. -/
def xCorrectionTraces (h : Spacing K) : Traces K :=
  { zeroTraces K with y := ⟨(zeroTraces K).y.minus, ⟨0, h.y, 0, 0⟩⟩ }

omit [CharZero K] in
/-- Omitting the constant transverse `x` bubble leaves a `t_x`
coefficient of one for these balanced traces, regardless of the other bubbles. -/
theorem x_correction_needed (h : Spacing K) (b : Bubbles K) (omitted : b.x = 0) :
    meanFlux h (xCorrectionTraces h) = 0 ∧ ¬ IsPreconstrained h ⟨xCorrectionTraces h, b⟩ := by
  constructor
  · simp [meanFlux, traceDivergence, FacePair.delta, xCorrectionTraces, zeroTraces]
  · intro constrained
    have coeffs := (divergence_eq_constant_iff h ⟨xCorrectionTraces h, b⟩
      (meanFlux h (xCorrectionTraces h))).mp constrained
    have coefficient := congrArg DivergenceCoefficients.x coeffs
    simp [divergenceCoefficients, traceDivergence, FacePair.delta, xCorrectionTraces,
      zeroTraces, omitted, h.y_ne] at coefficient

/--
info: 'Mhd.RT1Preconstraint.field_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms field_injective

/--
info: 'Mhd.RT1Preconstraint.divergence_eq_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divergence_eq_polynomial

/--
info: 'Mhd.RT1Preconstraint.divergence_canonicalLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divergence_canonicalLift

/--
info: 'Mhd.RT1Preconstraint.preconstraintEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preconstraintEquiv

/--
info: 'Mhd.RT1Preconstraint.solenoidalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solenoidalEquiv

/--
info: 'Mhd.RT1Preconstraint.curlField_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curlField_injective

/--
info: 'Mhd.RT1Preconstraint.x_correction_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms x_correction_needed

end

end Mhd.RT1Preconstraint
