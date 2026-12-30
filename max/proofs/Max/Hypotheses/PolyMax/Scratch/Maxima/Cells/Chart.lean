import Max.Hypotheses.PolyMax.Challenge.Statement
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.TwoSided
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The upper section in inverse distances to the marks

The sites lie in the plane X₂ = 0. We use coordinates numbered from zero, with the marks
at (−1,0,0) and (1,0,0). Each upper sphere or plane in the family is parametrized by an
open subset of ℝ². Both directions of the chart are C² and the parametrization is regular.
For the osculating data the upper section is empty. Its planar continuation is a separate
object.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Chart

open Filter Set Topology TwoSided

set_option autoImplicit false
noncomputable section

abbrev Param := ℝ × ℝ

/-- The upper part of a sphere or plane orthogonal to the site plane. -/
def upper (A B C : ℝ) : Set Space :=
  {X | 0 < X 2 ∧ A * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) + B * X 0 + C - X 1 = 0}

/-- The inverse distances to the two marks. -/
def coord (X : Space) : Param := (vA (X 0) (X 1) (X 2), vB (X 0) (X 1) (X 2))

/-- The first coordinate reconstructed from the two distances. -/
def sx (z : Param) : ℝ := ((z.1⁻¹) ^ 2 - (z.2⁻¹) ^ 2) / 4

/-- The reconstructed squared distance from the origin. -/
def sw (z : Param) : ℝ := ((z.1⁻¹) ^ 2 + (z.2⁻¹) ^ 2) / 2 - 1

/-- The remaining in-plane coordinate, prescribed by the section. -/
def sy (A B C : ℝ) (z : Param) : ℝ := A * sw z + B * sx z + C

/-- The reconstructed squared height above the plane of the sites. -/
def arg (A B C : ℝ) (z : Param) : ℝ := sw z - sx z ^ 2 - sy A B C z ^ 2

def domain (A B C : ℝ) : Set Param :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ 0 < arg A B C z}

/-- The parametrization with positive height. Only its germ in the open domain matters. -/
def lift (A B C : ℝ) (z : Param) : Space :=
  !₂[sx z, sy A B C z, Real.sqrt (arg A B C z)]

variable {A B C : ℝ} {X Y : Space} {z : Param}

theorem coord_pos (hX : 0 < X 2) : 0 < (coord X).1 ∧ 0 < (coord X).2 := by
  simp only [coord, vA, vB]
  constructor <;> positivity

theorem sx_coord (X : Space) : sx (coord X) = X 0 := by
  simp only [sx, coord, vA, vB, inv_inv, Real.sq_sqrt (by positivity :
    0 ≤ (X 0 + 1) ^ 2 + X 1 ^ 2 + X 2 ^ 2), Real.sq_sqrt (by positivity :
    0 ≤ (X 0 - 1) ^ 2 + X 1 ^ 2 + X 2 ^ 2)]
  ring

theorem sw_coord (X : Space) : sw (coord X) = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
  simp only [sw, coord, vA, vB, inv_inv, Real.sq_sqrt (by positivity :
    0 ≤ (X 0 + 1) ^ 2 + X 1 ^ 2 + X 2 ^ 2), Real.sq_sqrt (by positivity :
    0 ≤ (X 0 - 1) ^ 2 + X 1 ^ 2 + X 2 ^ 2)]
  ring

theorem sy_coord (hX : X ∈ upper A B C) : sy A B C (coord X) = X 1 := by
  rw [sy, sw_coord, sx_coord]
  exact sub_eq_zero.mp hX.2

theorem arg_coord (hX : X ∈ upper A B C) : arg A B C (coord X) = X 2 ^ 2 := by
  rw [arg, sw_coord, sx_coord, sy_coord hX]
  ring

theorem coord_mem (hX : X ∈ upper A B C) : coord X ∈ domain A B C :=
  ⟨(coord_pos hX.1).1, (coord_pos hX.1).2,
    by rw [arg_coord hX]; exact pow_pos hX.1 2⟩

theorem lift_coord (hX : X ∈ upper A B C) : lift A B C (coord X) = X := by
  unfold lift
  rw [sx_coord, sy_coord hX, arg_coord hX, Real.sqrt_sq hX.1.le]
  ext i
  fin_cases i <;> rfl

theorem coord_inj : InjOn coord (upper A B C) := by
  intro X hX Y hY e
  exact (lift_coord hX).symm.trans ((congrArg (lift A B C) e).trans (lift_coord hY))

theorem lift_mem (hz : z ∈ domain A B C) : lift A B C z ∈ upper A B C := by
  refine ⟨Real.sqrt_pos.mpr hz.2.2, ?_⟩
  change A * (sx z ^ 2 + sy A B C z ^ 2 + Real.sqrt (arg A B C z) ^ 2) +
    B * sx z + C - sy A B C z = 0
  rw [Real.sq_sqrt hz.2.2.le]
  unfold arg sy
  ring

theorem coord_lift (hz : z ∈ domain A B C) : coord (lift A B C z) = z := by
  have ra : (sx z + 1) ^ 2 + sy A B C z ^ 2 + arg A B C z = (z.1⁻¹) ^ 2 := by
    unfold arg sy sw sx
    ring
  have rb : (sx z - 1) ^ 2 + sy A B C z ^ 2 + arg A B C z = (z.2⁻¹) ^ 2 := by
    unfold arg sy sw sx
    ring
  apply Prod.ext
  · change (Real.sqrt ((sx z + 1) ^ 2 + sy A B C z ^ 2 + Real.sqrt (arg A B C z) ^ 2))⁻¹ = _
    rw [Real.sq_sqrt hz.2.2.le, ra, Real.sqrt_sq (inv_pos.mpr hz.1).le, inv_inv]
  · change (Real.sqrt ((sx z - 1) ^ 2 + sy A B C z ^ 2 + Real.sqrt (arg A B C z) ^ 2))⁻¹ = _
    rw [Real.sq_sqrt hz.2.2.le, rb, Real.sqrt_sq (inv_pos.mpr hz.2.1).le, inv_inv]

theorem smooth_sx (ha : 0 < z.1) (hb : 0 < z.2) : ContDiffAt ℝ 2 sx z :=
  (((contDiffAt_fst.inv ha.ne').pow 2).sub
    ((contDiffAt_snd.inv hb.ne').pow 2)).div contDiffAt_const (by norm_num)

theorem smooth_sw (ha : 0 < z.1) (hb : 0 < z.2) : ContDiffAt ℝ 2 sw z :=
  ((((contDiffAt_fst.inv ha.ne').pow 2).add ((contDiffAt_snd.inv hb.ne').pow 2)).div
    contDiffAt_const (by norm_num)).sub contDiffAt_const

theorem smooth_sy (A B C : ℝ) (ha : 0 < z.1) (hb : 0 < z.2) :
    ContDiffAt ℝ 2 (sy A B C) z :=
  ((contDiffAt_const.mul (smooth_sw ha hb)).add
    (contDiffAt_const.mul (smooth_sx ha hb))).add contDiffAt_const

theorem smooth_arg (A B C : ℝ) (ha : 0 < z.1) (hb : 0 < z.2) :
    ContDiffAt ℝ 2 (arg A B C) z :=
  ((smooth_sw ha hb).sub ((smooth_sx ha hb).pow 2)).sub ((smooth_sy A B C ha hb).pow 2)

theorem domain_open (A B C : ℝ) : IsOpen (domain A B C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have ha := continuous_fst.continuousAt.eventually (lt_mem_nhds hz.1)
  have hb := continuous_snd.continuousAt.eventually (lt_mem_nhds hz.2.1)
  have hc := (smooth_arg A B C hz.1 hz.2.1).continuousAt.eventually (lt_mem_nhds hz.2.2)
  filter_upwards [ha, hb, hc] with u a b c using ⟨a, b, c⟩

theorem smooth_lift (hz : z ∈ domain A B C) : ContDiffAt ℝ 2 (lift A B C) z := by
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact smooth_sx hz.1 hz.2.1
  · exact smooth_sy A B C hz.1 hz.2.1
  · exact (smooth_arg A B C hz.1 hz.2.1).sqrt hz.2.2.ne'

theorem smooth_coord (hX : 0 < X 2) : ContDiffAt ℝ 2 coord X := by
  have p (i : Fin 3) : ContDiffAt ℝ 2 (fun Y : Space => Y i) X := contDiffAt_piLp_apply 2
  apply ContDiffAt.prodMk
  · exact (((((p 0).add contDiffAt_const).pow 2).add ((p 1).pow 2)).add
      ((p 2).pow 2)).sqrt (by dsimp; positivity) |>.inv (by dsimp; positivity)
  · exact (((((p 0).sub contDiffAt_const).pow 2).add ((p 1).pow 2)).add
      ((p 2).pow 2)).sqrt (by dsimp; positivity) |>.inv (by dsimp; positivity)

/-- The section parametrization is an immersion. -/
theorem deriv_leftInverse (hz : z ∈ domain A B C) :
    Function.LeftInverse (fderiv ℝ coord (lift A B C z)) (fderiv ℝ (lift A B C) z) := by
  have e : (coord ∘ lift A B C) =ᶠ[𝓝 z] id := by
    filter_upwards [(domain_open A B C).mem_nhds hz] with u hu using coord_lift hu
  have d := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((smooth_coord (lift_mem hz).1).differentiableAt (by decide))
    ((smooth_lift hz).differentiableAt (by decide)), fderiv_id] at d
  intro v
  exact congrArg (fun L : Param →L[ℝ] Param => L v) d

/-- A genuine local maximum on the upper section is precisely a local maximum of
the pullback on the open chart. No conclusion at the rim X₂ = 0 is intended. -/
theorem localMax_iff {V : Space → ℝ} (hX : X ∈ upper A B C) :
    IsLocalMaxOn V (upper A B C) X ↔ IsLocalMax (V ∘ lift A B C) (coord X) := by
  constructor
  · intro h
    have h' : IsLocalMaxOn V (upper A B C) (lift A B C (coord X)) := by rwa [lift_coord hX]
    exact (h'.comp_continuousOn (s := domain A B C) (fun _ hu => lift_mem hu)
      (fun _ hu => (smooth_lift hu).continuousAt.continuousWithinAt)
      (coord_mem hX)).isLocalMax ((domain_open A B C).mem_nhds (coord_mem hX))
  · intro h
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [h.comp_continuous (smooth_coord hX.1).continuousAt] with Y hY hY'
    simpa only [Function.comp_apply, lift_coord hX, lift_coord hY'] using hY

/-- Osculation collapses the sphere to the contact point on the rim. -/
theorem osc_empty (x y : ℝ) (hy : 0 < y) :
    upper (Circle.oscA y) (Circle.oscB x y) (Circle.oscC x y) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro X h
  have h0 := h.2
  unfold Circle.oscA Circle.oscB Circle.oscC at h0
  field_simp at h0
  nlinarith [sq_nonneg (X 0 - x), sq_nonneg (X 1 - y), pow_pos h.1 2]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Chart
