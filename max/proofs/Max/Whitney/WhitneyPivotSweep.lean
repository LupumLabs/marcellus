import Max.Remeshing.RemeshingMovingInterface

/-! # Physical projection gaps when the center of a Whitney fan moves

The four boundary vertices form a diamond in orthonormal coordinates. Only the
interior vertex moves, from `(0, 1/2)` to `(d, 1/2)`. On the bottom half the
old interface is `x = 0` and the new interface is `x = 2*d*y`. A single target
Whitney polynomial sees both the anchored and the swept side of that wedge.
-/

namespace Max.WhitneyPivotSweep

open Max.RemeshingMovingInterface
open scoped Interval

noncomputable section

abbrev Point := ℝ × ℝ

def bottom : Point := (0, 0)
def right : Point := (1/2, 1/2)
def top : Point := (0, 1)
def left : Point := (-1/2, 1/2)
def center (d : ℝ) : Point := (d, 1/2)

/-- Displacements for which the left target triangle sweeps into the old right
triangle and all four target triangles satisfy the uniform shape bound. -/
abbrev Displacement : Type := Set.Icc (0 : ℝ) (1/8)

inductive Face | lowerLeft | lowerRight | upperLeft | upperRight

def Face.start : Face → Point
  | .lowerLeft => left
  | .lowerRight => bottom
  | .upperLeft => top
  | .upperRight => right

def Face.finish : Face → Point
  | .lowerLeft => bottom
  | .lowerRight => right
  | .upperLeft => left
  | .upperRight => top

/-- The first two vertices are the oriented boundary edge of each triangle. -/
def vertices (d : ℝ) (f : Face) : Fin 3 → Point := ![f.start, f.finish, center d]

theorem fixed_boundary (d e : ℝ) (f : Face) :
    vertices d f 0 = vertices e f 0 ∧ vertices d f 1 = vertices e f 1 := ⟨rfl, rfl⟩

theorem smooth_center : ContDiff ℝ ⊤ center := by unfold center; fun_prop

def orient (a b p : Point) : ℝ := (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)

/-- Closed counterclockwise triangle, tested against all three directed edges. -/
def InFace (d : ℝ) (f : Face) (p : Point) : Prop :=
  0 ≤ orient f.start f.finish p ∧ 0 ≤ orient f.finish (center d) p ∧
    0 ≤ orient (center d) f.start p

def lengthSq (a b : Point) : ℝ := (b.1-a.1)^2 + (b.2-a.2)^2

/-- Twice the area stays at least 3/16 and the squared diameter at most 1/2. -/
theorem uniform_shape {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/8) (f : Face) :
    3/16 ≤ orient f.start f.finish (center d) ∧
    lengthSq f.start f.finish ≤ 1/2 ∧ lengthSq f.finish (center d) ≤ 1/2 ∧
    lengthSq (center d) f.start ≤ 1/2 := by
  have hsq := mul_nonneg hd (sub_nonneg.mpr hD)
  cases f <;> dsimp [Face.start, Face.finish, orient, lengthSq, bottom, left, right, top, center] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Exact physical sections at heights h and 1-h. The common endpoint is the
moving radial edge. The two exterior endpoints do not depend on d. -/
theorem horizontal_sections {d h : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/8)
    (_h₀ : 0 ≤ h) (h₁ : h ≤ 1/2) (x : ℝ) :
    (InFace d .lowerLeft (x, h) ↔ -h ≤ x ∧ x ≤ 2*d*h) ∧
    (InFace d .lowerRight (x, h) ↔ 2*d*h ≤ x ∧ x ≤ h) ∧
    (InFace d .upperLeft (x, 1-h) ↔ -h ≤ x ∧ x ≤ 2*d*h) ∧
    (InFace d .upperRight (x, 1-h) ↔ 2*d*h ≤ x ∧ x ≤ h) := by
  have hl := mul_nonneg (show 0 ≤ 1/2+d by linarith) (sub_nonneg.mpr h₁)
  have hr := mul_nonneg (show 0 ≤ 1/2-d by linarith) (sub_nonneg.mpr h₁)
  dsimp [InFace, orient, Face.start, Face.finish, bottom, left, right, top, center]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor
  all_goals first
    | rintro ⟨h₁, h₂, h₃⟩; constructor <;> linarith only [h₁, h₂, h₃]
    | rintro ⟨ha, hb⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hb, hl, hr]

/-- On the old and new meshes the three successive x intervals have four
specific owners. This holds independently on both halves of the diamond. -/
theorem overlay_registration {d h x : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/8)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1/2) :
    (-h ≤ x ∧ x ≤ 0 →
      (InFace 0 .lowerLeft (x,h) ∧ InFace d .lowerLeft (x,h)) ∧
      (InFace 0 .upperLeft (x,1-h) ∧ InFace d .upperLeft (x,1-h))) ∧
    (0 ≤ x ∧ x ≤ 2*d*h →
      (InFace 0 .lowerRight (x,h) ∧ InFace d .lowerLeft (x,h)) ∧
      (InFace 0 .upperRight (x,1-h) ∧ InFace d .upperLeft (x,1-h))) ∧
    (2*d*h ≤ x ∧ x ≤ h →
      (InFace 0 .lowerRight (x,h) ∧ InFace d .lowerRight (x,h)) ∧
      (InFace 0 .upperRight (x,1-h) ∧ InFace d .upperRight (x,1-h))) := by
  obtain ⟨o₁,o₂,o₃,o₄⟩ := horizontal_sections (d:=0) (by norm_num) (by norm_num) h₀ h₁ x
  obtain ⟨n₁,n₂,n₃,n₄⟩ := horizontal_sections hd hD h₀ h₁ x
  simp only [o₁, o₂, o₃, o₄, n₁, n₂, n₃, n₄, mul_zero, zero_mul]
  have hcut : 0 ≤ 2*d*h := by positivity
  have hcap := mul_nonneg (show 0 ≤ 1-2*d by linarith) h₀
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩ <;> (repeat' apply And.intro) <;>
    linarith only [ha, hb, h₀, hcut, hcap]

abbrev Field := Face → Whitney

/-- Tangential trace against the directed (unnormalized) edge vector. -/
def trace (w : Whitney) (a b : Point) : ℝ :=
  w.normal a.2 * (b.1-a.1) + w.tangent a.1 * (b.2-a.2)

theorem trace_on_segment (w : Whitney) (a b : Point) (s : ℝ) :
    w.normal (a.2+s*(b.2-a.2)) * (b.1-a.1) +
    w.tangent (a.1+s*(b.1-a.1)) * (b.2-a.2) = trace w a b := by
  unfold trace Whitney.normal Whitney.tangent
  ring

/-- Traces agree on all four interior radial edges. -/
def Conforming (d : ℝ) (F : Field) : Prop :=
  trace (F .lowerLeft) bottom (center d) = trace (F .lowerRight) bottom (center d) ∧
  trace (F .upperLeft) top (center d) = trace (F .upperRight) top (center d) ∧
  trace (F .lowerLeft) left (center d) = trace (F .upperLeft) left (center d) ∧
  trace (F .lowerRight) right (center d) = trace (F .upperRight) right (center d)

def ZeroBoundaryTrace (F : Field) : Prop := ∀ f, trace (F f) f.start f.finish = 0

structure AffineScalar where
  constant : ℝ
  dx : ℝ
  dy : ℝ

def AffineScalar.eval (a : AffineScalar) (p : Point) : ℝ := a.constant + a.dx*p.1 + a.dy*p.2
def AffineScalar.gradient (a : AffineScalar) : Whitney := ⟨a.dx, a.dy, 0⟩

def hat : Face → AffineScalar
  | .lowerLeft => ⟨0, 2, 2⟩
  | .lowerRight => ⟨0, -2, 2⟩
  | .upperLeft => ⟨2, 2, -2⟩
  | .upperRight => ⟨2, -2, -2⟩

def hatGradient (f : Face) : Whitney := (hat f).gradient

theorem hat_nodes (f : Face) : (hat f).eval (center 0) = 1 ∧
    (hat f).eval f.start = 0 ∧ (hat f).eval f.finish = 0 := by
  cases f <;> norm_num [hat, AffineScalar.eval, Face.start, Face.finish, bottom, left, right, top, center]

theorem hat_traces : Conforming 0 hatGradient ∧ ZeroBoundaryTrace hatGradient := by
  constructor
  · norm_num [Conforming, hatGradient, hat, AffineScalar.gradient, trace, Whitney.normal,
      Whitney.tangent, bottom, left, right, top, center]
  · intro f
    cases f <;> norm_num [hatGradient, hat, AffineScalar.gradient, trace, Whitney.normal,
      Whitney.tangent, Face.start, Face.finish, bottom, left, right, top]

/-- A second conforming source, with affine normal jump y - 1/4 on the lower
radial edge. Its exterior tangential trace also vanishes. -/
def centeredJump : Field
  | .lowerLeft => ⟨-1/8, -1/8, -1/2⟩
  | .lowerRight => ⟨1/8, -1/8, 1/2⟩
  | .upperLeft => ⟨3/8, 1/8, 1/2⟩
  | .upperRight => ⟨-3/8, 1/8, -1/2⟩

theorem centered_traces : Conforming 0 centeredJump ∧ ZeroBoundaryTrace centeredJump := by
  constructor
  · norm_num [Conforming, centeredJump, trace, Whitney.normal, Whitney.tangent, bottom,
      left, right, top, center]
  · intro f
    cases f <;> norm_num [centeredJump, trace, Whitney.normal, Whitney.tangent, Face.start,
      Face.finish, bottom, left, right, top]

/-! ## Physical energy on the common subdivision -/

def density (W T : Whitney) (x y : ℝ) : ℝ :=
  normalCost W T y + (W.tangent x - T.tangent x)^2

/-- Oriented integral of the squared vector error on a horizontal segment. -/
def fiberCost (W T : Whitney) (y a b : ℝ) : ℝ := ∫ x in a..b, density W T x y

private def sectionField (L R : Whitney) (cut x : ℝ) : Whitney := if x ≤ cut then L else R

/-- Evaluate a field at a physical point using the two radial edges. On a
shared edge this specifies a representative for the area integral. -/
def fieldAt (d : ℝ) (F : Field) (x y : ℝ) : Whitney :=
  if y ≤ 1/2 then sectionField (F .lowerLeft) (F .lowerRight) (2*d*y) x
  else sectionField (F .upperLeft) (F .upperRight) (2*d*(1-y)) x

/-- Sum of three oriented fiber integrals. For an admitted displacement and a
height in [0, 1/2], `overlay_registration` identifies the physical overlaps.
The left target T serves on both of the first pieces. -/
def overlayCost (L R T U : Whitney) (d y h : ℝ) : ℝ :=
  fiberCost L T y (-h) 0 + fiberCost R T y 0 (2*d*h) + fiberCost R U y (2*d*h) h

private theorem section_integral (L R T U : Whitney) {d h : ℝ} (hd : 0 ≤ d)
    (hD : d ≤ 1/8) (hh : 0 ≤ h) (y : ℝ) :
    (∫ x in (-h)..h,
      density (sectionField L R 0 x) (sectionField T U (2*d*h) x) x y) =
      overlayCost L R T U d y h := by
  let F := fun x => density (sectionField L R 0 x) (sectionField T U (2*d*h) x) x y
  have piece (a b : ℝ) (W V : Whitney) (hab : a ≤ b)
      (he : ∀ x ∈ Set.Ioc a b, F x = density W V x y) :
      IntervalIntegrable F MeasureTheory.volume a b ∧
        (∫ x in a..b, F x) = fiberCost W V y a b := by
    constructor
    · apply (intervalIntegrable_congr (g:=fun x => density W V x y)
        (Set.uIoc_of_le hab ▸ he)).mpr
      apply Continuous.intervalIntegrable
      unfold density Whitney.tangent
      fun_prop
    · exact intervalIntegral.integral_congr_Ioo_of_le hab fun x hx => he x ⟨hx.1,hx.2.le⟩
  have hc : 0 ≤ 2*d*h := by positivity
  have he : 2*d*h ≤ h := by linarith only [mul_nonneg (show 0 ≤ 1-2*d by linarith) hh]
  obtain ⟨ia, ea⟩ := piece (-h) 0 L T (by linarith) fun x hx => by
    simp [F, sectionField, hx.2, hx.2.trans hc]
  obtain ⟨ib, eb⟩ := piece 0 (2*d*h) R T hc fun x hx => by
    simp [F, sectionField, hx.1.not_ge, hx.2]
  obtain ⟨ic, ec⟩ := piece (2*d*h) h R U he fun x hx => by
    simp [F, sectionField, hx.1.not_ge, (hc.trans_lt hx.1).not_ge]
  change (∫ x in (-h)..h, F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (ia.trans ib) ic,
    ← intervalIntegral.integral_add_adjacent_intervals ia ib, ea, eb, ec]
  rfl

/-- Squared physical L² error on the full diamond. The upper half has the
coordinate h = 1-y and Jacobian one. The horizontal sections partition each
half into three actual old/new overlap triangles. -/
def physicalError (d : Displacement) (S T : Field) : ℝ :=
  ∫ h in (0:ℝ)..1/2,
    overlayCost (S .lowerLeft) (S .lowerRight) (T .lowerLeft) (T .lowerRight) d h h +
    overlayCost (S .upperLeft) (S .upperRight) (T .upperLeft) (T .upperRight) d (1-h) h

private theorem integral_cubic (a b p q r s : ℝ) :
    (∫ x in a..b, p+q*x+r*x^2+s*x^3) =
      (b-a)*p + q*(b^2-a^2)/2 + r*(b^3-a^3)/3 + s*(b^4-a^4)/4 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow, integral_pow]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem fiberCost_formula (W T : Whitney) (y a b : ℝ) :
    fiberCost W T y a b =
      (b-a)*(normalCost W T y + (W.ay-T.ay)^2) +
      (W.ay-T.ay)*(W.spin-T.spin)*(b^2-a^2) + (W.spin-T.spin)^2*(b^3-a^3)/3 := by
  have expansion (x : ℝ) : normalCost W T y + (W.tangent x - T.tangent x)^2 =
      (normalCost W T y + (W.ay-T.ay)^2) + (2*(W.ay-T.ay)*(W.spin-T.spin))*x +
        (W.spin-T.spin)^2*x^2 + 0*x^3 := by unfold Whitney.tangent; ring
  unfold fiberCost density
  simp_rw [expansion]
  rw [integral_cubic]
  ring

private theorem continuous_overlay (L R T U : Whitney) (d : ℝ) (y : ℝ → ℝ) (hy : Continuous y) :
    Continuous (fun h => overlayCost L R T U d (y h) h) := by
  unfold overlayCost
  simp_rw [fiberCost_formula]
  unfold normalCost Whitney.normal
  fun_prop

/-- Integrating the two independently evaluated mesh fields in the original
Cartesian coordinates gives exactly the overlay energy. -/
theorem physicalError_cartesian (S T : Field) (d : Displacement) :
    physicalError d S T =
      (∫ y in (0:ℝ)..1/2, ∫ x in (-y)..y, density (fieldAt 0 S x y) (fieldAt d T x y) x y) +
      (∫ y in (1/2:ℝ)..1, ∫ x in (-(1-y))..(1-y),
        density (fieldAt 0 S x y) (fieldAt d T x y) x y) := by
  let B := fun h => overlayCost (S .lowerLeft) (S .lowerRight) (T .lowerLeft) (T .lowerRight) d h h
  let A := fun h => overlayCost (S .upperLeft) (S .upperRight) (T .upperLeft) (T .upperRight) d (1-h) h
  have hB : Continuous B := continuous_overlay _ _ _ _ d id continuous_id
  have hA : Continuous A := continuous_overlay _ _ _ _ d (fun h => 1-h) (by fun_prop)
  change (∫ h in (0:ℝ)..1/2, B h + A h) = _
  rw [intervalIntegral.integral_add (hB.intervalIntegrable _ _) (hA.intervalIntegrable _ _)]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro y hy
    simpa only [B, fieldAt, if_pos hy.2.le, mul_zero, zero_mul] using (section_integral
      (S .lowerLeft) (S .lowerRight) (T .lowerLeft) (T .lowerRight)
      d.property.1 d.property.2 hy.1.le y).symm
  · have reflect := intervalIntegral.integral_comp_sub_left (a:=(1/2:ℝ)) (b:=1) A 1
    rw [show (1:ℝ)-1 = 0 by norm_num, show (1:ℝ)-1/2 = 1/2 by norm_num] at reflect
    rw [← reflect]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro y hy
    simpa only [A, fieldAt, if_neg hy.1.not_ge, mul_zero, zero_mul,
      show 1-(1-y) = y by ring] using (section_integral
      (S .upperLeft) (S .upperRight) (T .upperLeft) (T .upperRight) d.property.1 d.property.2
      (sub_nonneg.mpr hy.2.le) y).symm

private theorem fiberCost_nonneg (W T : Whitney) (y : ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ fiberCost W T y a b :=
  intervalIntegral.integral_nonneg_of_forall hab fun _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem overlay_nonneg (L R T U : Whitney) {d h : ℝ} (hd : 0 ≤ d)
    (hD : d ≤ 1/8) (hh : 0 ≤ h) (y : ℝ) : 0 ≤ overlayCost L R T U d y h := by
  have hcut : 2*d*h ≤ h := by linarith only [mul_nonneg (show 0 ≤ 1-2*d by linarith) hh]
  exact add_nonneg (add_nonneg (fiberCost_nonneg _ _ _ (by linarith))
    (fiberCost_nonneg _ _ _ (by positivity))) (fiberCost_nonneg _ _ _ hcut)

theorem physicalError_nonneg (d : Displacement) (S T : Field) : 0 ≤ physicalError d S T :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hh =>
    add_nonneg (overlay_nonneg _ _ _ _ d.property.1 d.property.2 hh.1 _)
      (overlay_nonneg _ _ _ _ d.property.1 d.property.2 hh.1 _)

/-- The common target value on a fiber yields the exact variance factor
`2*d/(1+2*d) * h`, also at the zero-width endpoint. -/
theorem wedge_fiber_gap (L R T U : Whitney) {d h : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/8)
    (hh : 0 ≤ h) (y : ℝ) :
    2*d/(1+2*d) * (h*(L.normal y-R.normal y)^2) ≤ overlayCost L R T U d y h := by
  rcases hh.eq_or_lt with rfl | hpos
  · simpa only [zero_mul, mul_zero] using overlay_nonneg L R T U hd hD le_rfl y
  have hcut : 2*d*h ≤ h := by linarith only [mul_nonneg (show 0 ≤ 1-2*d by linarith) hpos.le]
  have hv : 0 ≤ 2*d*h := by positivity
  have ratio : h*(2*d*h)/(h+2*d*h) = 2*d/(1+2*d)*h := by
    field_simp [show 0 < h+2*d*h by linarith, show 0 < 1+2*d by linarith]
  have v := vector_fiber_gap L R T 0 y hpos hv
  rw [ratio, zero_sub, zero_add] at v
  unfold overlayCost
  rw [← mul_assoc]
  exact v.trans (le_add_of_nonneg_right (fiberCost_nonneg _ _ _ hcut))

def normalJump (S : Field) (y : ℝ) : ℝ := (S .lowerLeft).normal y - (S .lowerRight).normal y

/-- Every choice of the four target polynomials pays the weighted normal-jump
cost. This includes every conforming target and its mass projection. -/
theorem weighted_gap (S T : Field) (d : Displacement) :
    2*(d:ℝ)/(1+2*(d:ℝ)) * (∫ y in (0:ℝ)..1/2, y*(normalJump S y)^2) ≤ physicalError d S T := by
  unfold physicalError
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply Continuous.intervalIntegrable
    unfold normalJump Whitney.normal
    fun_prop
  · exact ((continuous_overlay _ _ _ _ d id continuous_id).add
      (continuous_overlay _ _ _ _ d (fun h => 1-h) (by fun_prop))).intervalIntegrable _ _
  · intro h hh
    exact (wedge_fiber_gap _ _ _ _ d.property.1 d.property.2 hh.1 h).trans
      (le_add_of_nonneg_right (overlay_nonneg _ _ _ _ d.property.1 d.property.2 hh.1 _))

/-- Exact first two moments of the affine jump squared on the old lower edge. -/
theorem affine_jump_moments (a b : ℝ) :
    (∫ y in (0:ℝ)..1/2, (a+b*y)^2) = a^2/2+a*b/4+b^2/24 ∧
    (∫ y in (0:ℝ)..1/2, y*(a+b*y)^2) = a^2/8+a*b/12+b^2/64 := by
  constructor
  · have expansion (y : ℝ) : (a+b*y)^2 = a^2+(2*a*b)*y+b^2*y^2+0*y^3 := by ring
    simp_rw [expansion]
    rw [integral_cubic]
    ring
  · have expansion (y : ℝ) : y*(a+b*y)^2 = 0+a^2*y+(2*a*b)*y^2+b^2*y^3 := by ring
    simp_rw [expansion]
    rw [integral_cubic]
    ring

/-- The endpoint weight retains at least a tenth of the complete squared edge
jump on [0,1/2]. After rescaling the edge to [0,1] the factor is a fifth. -/
theorem affine_weight_floor (a b : ℝ) :
    (∫ y in (0:ℝ)..1/2, (a+b*y)^2)/10 ≤ ∫ y in (0:ℝ)..1/2, y*(a+b*y)^2 := by
  rw [(affine_jump_moments a b).1, (affine_jump_moments a b).2]
  nlinarith only [sq_nonneg (18*a+7*b), sq_nonneg b]

private theorem ratio_floor {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/8) :
    8/5*d ≤ 2*d/(1+2*d) := by
  apply (le_div_iff₀ (by linarith)).2
  nlinarith only [mul_nonneg hd (sub_nonneg.mpr hD)]

/-- A uniform physical bound in terms of the full L² normal jump on the old
edge. No pointwise lower bound on the jump is required. -/
theorem integrated_jump_gap (S T : Field) (d : Displacement) :
    4/25*(d:ℝ) * (∫ y in (0:ℝ)..1/2, (normalJump S y)^2) ≤ physicalError d S T := by
  have hd : 0 ≤ (d:ℝ) := d.property.1
  let a := (S .lowerLeft).ax - (S .lowerRight).ax
  let b := (S .lowerRight).spin - (S .lowerLeft).spin
  have hj (y : ℝ) : normalJump S y = a+b*y := by
    unfold normalJump Whitney.normal
    dsimp [a, b]
    ring
  have hu : 0 ≤ ∫ y in (0:ℝ)..1/2, (a+b*y)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ => sq_nonneg _
  have hw := mul_le_mul (ratio_floor hd d.property.2) (affine_weight_floor a b)
    (show 0 ≤ (∫ y in (0:ℝ)..1/2, (a+b*y)^2)/10 by positivity)
    (show 0 ≤ 2*(d:ℝ)/(1+2*(d:ℝ)) by positivity)
  have hg := weighted_gap S T d
  simp_rw [hj] at hg ⊢
  calc
    _ = 8/5*(d:ℝ)*((∫ y in (0:ℝ)..1/2, (a+b*y)^2)/10) := by ring
    _ ≤ _ := hw.trans hg

theorem hat_weighted_moment : (∫ y in (0:ℝ)..1/2, y*(normalJump hatGradient y)^2) = 2 := by
  have hj (y : ℝ) : normalJump hatGradient y = 4+0*y := by
    norm_num [normalJump, hatGradient, hat, AffineScalar.gradient, Whitney.normal]
  simp_rw [hj]
  rw [(affine_jump_moments 4 0).2]
  norm_num

theorem hat_linear_gap (T : Field) (d : Displacement) :
    16/5*(d:ℝ) ≤ physicalError d hatGradient T := by
  have hg := weighted_gap hatGradient T d
  rw [hat_weighted_moment] at hg
  linarith only [hg, ratio_floor d.property.1 d.property.2]

/-- Infimum of the full physical squared error over all four conforming target
pieces, with unrestricted boundary coefficients. -/
def best (d : Displacement) (S : Field) : ℝ :=
  sInf {e | ∃ T : Field, Conforming d T ∧ physicalError d S T = e}

private theorem lower_best (S : Field) (d : Displacement) (c : ℝ) (lower : ∀ T, c ≤ physicalError d S T) :
    c ≤ best d S := by
  let Z : Field := fun _ => ⟨0,0,0⟩
  have hz : Conforming d Z := by simp [Z, Conforming, trace, Whitney.normal, Whitney.tangent]
  unfold best
  apply le_csInf
  · exact ⟨physicalError d S Z, Z, hz, rfl⟩
  · rintro e ⟨T, _, rfl⟩
    exact lower T

theorem best_nonneg (d : Displacement) (S : Field) : 0 ≤ best d S :=
  lower_best S d 0 (physicalError_nonneg d S)

/-- Arbitrarily small, smooth fixed-boundary pivots violate any proposed
quadratic estimate, even for the best full target-space approximation. -/
theorem no_quadratic_gap {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ d : Displacement, 0 < (d:ℝ) ∧ (d:ℝ) < ε ∧ (d:ℝ) < 1/8 ∧ C*(d:ℝ)^2 < best d hatGradient := by
  have hc : 0 < 1+C := by linarith
  obtain ⟨d, hd, hsmall⟩ := exists_between (lt_min hε
    (lt_min (by norm_num : (0:ℝ) < 1/8) (one_div_pos.mpr hc)))
  obtain ⟨he, hD, hscale⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
  let p : Displacement := ⟨d, hd.le, hD.le⟩
  have hbest : 16/5*d ≤ best p hatGradient := lower_best hatGradient p _ (fun T => hat_linear_gap T p)
  have hscale' := (lt_div_iff₀ hc).mp hscale
  refine ⟨p, hd, he, hD, ?_⟩
  change C*d^2 < best p hatGradient
  nlinarith only [hbest, hd, mul_lt_mul_of_pos_right hscale' hd, sq_nonneg d]

theorem centered_normal_jump (y : ℝ) : normalJump centeredJump y = y-1/4 := by
  unfold normalJump centeredJump Whitney.normal
  ring

/-- Signed integral, signed mean, and midpoint value all vanish, yet every
target has a strictly positive physical squared error at each positive pivot.
The weighted squared moment of the old normal jump is exactly 1/384. -/
theorem centered_jump_obstruction (d : Displacement) (hd : 0 < (d:ℝ)) :
    (∫ y in (0:ℝ)..1/2, normalJump centeredJump y) = 0 ∧
    normalJump centeredJump (1/4) = 0 ∧
    (∫ y in (0:ℝ)..1/2, y*(normalJump centeredJump y)^2) = 1/384 ∧
    0 < best d centeredJump := by
  have hm : (∫ y in (0:ℝ)..1/2, normalJump centeredJump y) = 0 := by
    simp_rw [centered_normal_jump]
    rw [intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hw : (∫ y in (0:ℝ)..1/2, y*(normalJump centeredJump y)^2) = 1/384 := by
    have eqn (y : ℝ) : normalJump centeredJump y = -1/4+1*y := by rw [centered_normal_jump]; ring
    simp_rw [eqn]
    rw [(affine_jump_moments (-1/4) 1).2]
    norm_num
  refine ⟨hm, by rw [centered_normal_jump, sub_self], hw, ?_⟩
  have gap := lower_best centeredJump d _ (fun T => weighted_gap centeredJump T d)
  rw [hw] at gap
  exact lt_of_lt_of_le (by positivity) gap

end
end Max.WhitneyPivotSweep
