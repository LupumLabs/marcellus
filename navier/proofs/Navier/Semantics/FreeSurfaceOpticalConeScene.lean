import Navier.Semantics.FreeSurfacePerspectiveCamera

/-! A closed physical scene containing exactly the graph and one finite
horizontal rectangular emitter. Support, incoming exclusion and orientation
are proved from explicit scalar inequalities, not from an assumed branch.
Closed edges and every touching physical surface count as events. Incoming
exclusion includes the camera start; height separation precludes graph/emitter
ties. No response or radiance interval follows from geometry alone.
-/

namespace Navier.Semantics.FreeSurfaceOpticalConeScene

open Set TractionCapBoundary FreeSurfacePerspectiveCamera
open scoped NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

inductive Orientation where
  | downward
  | upward
  deriving DecidableEq

structure Emitter where
  lower : Horizontal
  upper : Horizontal
  height : ℝ
  orientation : Orientation

def inRectangle (e : Emitter) (X : Horizontal) : Prop := ∀ i, e.lower i ≤ X i ∧ X i ≤ e.upper i

def onEmitter (e : Emitter) (Y : Cartesian) : Prop := Y 2 = e.height ∧ inRectangle e (horizontal Y)

/-- This disjunction is the entire closed scene; there are no hidden primitives. -/
def sceneEvent (η : Horizontal → ℝ) (e : Emitter) (Y : Cartesian) : Prop :=
  onGraph η Y ∨ onEmitter e Y

def frontFacing (e : Emitter) (r : Cartesian) : Prop :=
  match e.orientation with
  | .downward => 0 < r 2
  | .upward => r 2 < 0

def outgoing (Y r : Cartesian) (ell : ℝ) : Cartesian := Y+ell • r

def carrierParameter (Y r : Cartesian) (e : Emitter) : ℝ := (e.height-Y 2)/r 2

def horizon (lower : ℝ) (P : ℝ≥0) (a0 : ℝ) (e : Emitter) : ℝ :=
  (e.height-lower)/verticalLower P a0

def directionLower (c : Camera) (P : ℝ≥0) (a0 : ℝ) (i : Fin 2) : ℝ :=
  (jacobian (raySlope c))⁻¹ * raySlope c i - coneCorrection P a0

def directionUpper (c : Camera) (P : ℝ≥0) (a0 : ℝ) (i : Fin 2) : ℝ :=
  (jacobian (raySlope c))⁻¹ * raySlope c i + coneCorrection P a0

structure SceneBounds (c : Camera) (P : ℝ≥0) (lower upper a0 : ℝ) (e : Emitter) : Prop where
  above_graph : upper < e.height
  downward : e.orientation = .downward
  strict_margin : 0 < verticalLower P a0 - (P:ℝ)*horizontalUpper P a0
  incoming_clear : c.height < e.height ∨ ∃ i, rayHorizontal c e.height i < e.lower i ∨
    e.upper i < rayHorizontal c e.height i
  support : ∀ i,
    e.lower i ≤ min (rayHorizontal c lower i) (rayHorizontal c upper i) +
      horizon lower P a0 e * min 0 (directionLower c P a0 i) ∧
    max (rayHorizontal c lower i) (rayHorizontal c upper i) +
      horizon lower P a0 e * max 0 (directionUpper c P a0 i) ≤ e.upper i

@[simp] theorem outgoing_zero (Y r : Cartesian) : outgoing Y r 0 = Y := by simp [outgoing]

theorem outgoing_horizontal (Y r : Cartesian) (ell : ℝ) :
    horizontal (outgoing Y r ell) = horizontal Y+ell • horizontal r := by
  ext i
  fin_cases i <;> simp [outgoing,horizontal]

theorem outgoing_vertical (Y r : Cartesian) (ell : ℝ) : outgoing Y r ell 2 = Y 2+ell*r 2 := by
  simp [outgoing]

theorem graph_clearance {η : Horizontal → ℝ} {P : ℝ≥0} (lip : LipschitzWith P η)
    {Y r : Cartesian} (launch : onGraph η Y) {ell : ℝ} (hell : 0 ≤ ell) :
    ell*(r 2-(P:ℝ)*‖horizontal r‖) ≤ outgoing Y r ell 2-η (horizontal (outgoing Y r ell)) := by
  have bound := lip.dist_le_mul (horizontal (outgoing Y r ell)) (horizontal Y)
  rw [Real.dist_eq,dist_eq_norm,outgoing_horizontal,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hell] at bound
  rw [← outgoing_horizontal] at bound
  have signed := le_abs_self (η (horizontal (outgoing Y r ell))-η (horizontal Y))
  rw [outgoing_vertical]
  unfold onGraph at launch
  nlinarith

variable {c : Camera} {η : Horizontal → ℝ} {P : ℝ≥0} {lower upper a0 : ℝ} {e : Emitter}

theorem cone_positive (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) : 0 < verticalLower P a0 := by
  have hH : 0 ≤ horizontalUpper P a0 := by
    have ha0 := g.a0_nonneg
    unfold horizontalUpper coneCorrection
    positivity
  have := mul_nonneg P.coe_nonneg hH
  linarith [s.strict_margin]

theorem reflection_margin (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ)) :
    0 < reflected c p 2-(P:ℝ)*‖horizontal (reflected c p)‖ := by
  have box := reflection_enclosure g p hp
  have mult := mul_le_mul_of_nonneg_left box.2.1 P.coe_nonneg
  linarith [s.strict_margin,box.1]

theorem reflected_vertical_pos (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ)) :
    0 < reflected c p 2 := (cone_positive g s).trans_le (reflection_enclosure g p hp).1

/-- Exact launch root and every positive physical distance are covered. -/
theorem reflected_graph_clearance (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ))
    {ell : ℝ} (hell : 0 < ell) :
    η (horizontal (outgoing (primaryPoint g) (reflected c p) ell)) <
      outgoing (primaryPoint g) (reflected c p) ell 2 := by
  have positive := mul_pos hell (reflection_margin g s p hp)
  have bound := graph_clearance (r := reflected c p) g.lipschitz (primary_onGraph g) hell.le
  linarith

theorem carrier_root {Y r : Cartesian} (hr : r 2 ≠ 0) (e : Emitter) :
    outgoing Y r (carrierParameter Y r e) 2 = e.height := by
  rw [outgoing_vertical,carrierParameter]
  field_simp
  ring

theorem carrier_unique {Y r : Cartesian} (hr : r 2 ≠ 0) (e : Emitter) {ell : ℝ}
    (root : outgoing Y r ell 2 = e.height) : ell = carrierParameter Y r e := by
  rw [outgoing_vertical] at root
  unfold carrierParameter
  apply (eq_div_iff hr).mpr
  linarith

theorem carrier_conditioning {Y r : Cartesian} (hr : 0 ≤ r 2) (ell μ : ℝ) :
    |outgoing Y r ell 2-outgoing Y r μ 2| = |ell-μ| *r 2 := by
  rw [outgoing_vertical,outgoing_vertical]
  have h : Y 2+ell*r 2-(Y 2+μ*r 2) = (ell-μ)*r 2 := by ring
  rw [h,abs_mul,abs_of_nonneg hr]

theorem reflected_carrier_positive (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ)) :
    0 < carrierParameter (primaryPoint g) (reflected c p) e := by
  apply div_pos _ (reflected_vertical_pos g s p hp)
  simp only [primaryPoint,lift_vertical]
  linarith [(primaryHeight_spec g).1.2,s.above_graph]

theorem reflected_carrier_horizon (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ)) :
    carrierParameter (primaryPoint g) (reflected c p) e ≤ horizon lower P a0 e := by
  have positive := cone_positive g s
  have rpositive := reflected_vertical_pos g s p hp
  have rb := (reflection_enclosure g p hp).1
  have numerator : 0 ≤ e.height-primaryPoint g 2 := by
    simp only [primaryPoint,lift_vertical]
    linarith [(primaryHeight_spec g).1.2,s.above_graph]
  unfold carrierParameter horizon
  apply (div_le_div_of_nonneg_left numerator positive rb).trans
  apply div_le_div_of_nonneg_right _ positive.le
  simp only [primaryPoint,lift_vertical]
  linarith [(primaryHeight_spec g).1.1]

/-- Incoming emitter exclusion uses the complete camera-to-graph segment. -/
theorem incoming_emitter_excluded (_g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) {t : ℝ} (ht : 0 ≤ t) : ¬ onEmitter e (incoming c t) := by
  intro hit
  rw [incoming_eq_lift] at hit
  rcases hit with ⟨height_eq,patch⟩
  simp only [lift_vertical,horizontal_lift] at height_eq patch
  rcases s.incoming_clear with above | outside
  · nlinarith [c.height_pos]
  · obtain ⟨i,side⟩ := outside
    rw [height_eq] at patch
    rcases side with side | side
    · exact (not_le_of_gt side) (patch i).1
    · exact (not_le_of_gt side) (patch i).2

theorem reflected_emitter_support (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ)) :
    inRectangle e (horizontal (outgoing (primaryPoint g) (reflected c p)
      (carrierParameter (primaryPoint g) (reflected c p) e))) := by
  let ell := carrierParameter (primaryPoint g) (reflected c p) e
  have hell : 0 ≤ ell := (reflected_carrier_positive g s p hp).le
  have hS : ell ≤ horizon lower P a0 e := reflected_carrier_horizon g s p hp
  intro i
  have launch := primary_horizontal_box g i
  have direction := reflection_component_enclosure g p hp i
  have low : min 0 (directionLower c P a0 i) ≤ horizontal (reflected c p) i :=
    (min_le_right _ _).trans direction.1
  have high : horizontal (reflected c p) i ≤ max 0 (directionUpper c P a0 i) :=
    direction.2.trans (le_max_right _ _)
  have dlow := mul_le_mul_of_nonneg_left low hell
  have slow := mul_le_mul_of_nonpos_right hS (min_le_left 0 (directionLower c P a0 i))
  have dhigh := mul_le_mul_of_nonneg_left high hell
  have shigh := mul_le_mul_of_nonneg_right hS (le_max_left 0 (directionUpper c P a0 i))
  rw [outgoing_horizontal]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor <;> linarith [(s.support i).1,(s.support i).2,launch.1,launch.2]

/-- All geometry conclusions concern the actual perspective primary hit and
actual normalized reflection. Differentiability identifies its physical normal.
The scene definition contains exactly two kinds of physical surface. -/
structure CompleteBranch (g : GraphAdmission c η P lower upper a0) (e : Emitter)
    (p : Horizontal) : Prop where
  normal_meaning : HasGradientAt η p (horizontal (primaryPoint g))
  primary_positive : 0 < primaryParameter g
  primary_first : ∀ t ∈ Ioo 0 (primaryParameter g), ¬ sceneEvent η e (incoming c t)
  primary_graph : onGraph η (primaryPoint g)
  view_unit : ‖view c‖ = 1
  normal_unit : ‖unitNormal p‖ = 1
  reflection_unit : ‖reflected c p‖ = 1
  departure : ∀ ell, 0 < ell → η (horizontal (outgoing (primaryPoint g) (reflected c p) ell)) <
    outgoing (primaryPoint g) (reflected c p) ell 2
  carrier_positive : 0 < carrierParameter (primaryPoint g) (reflected c p) e
  carrier_unique : ∀ ell, outgoing (primaryPoint g) (reflected c p) ell 2 = e.height →
    ell = carrierParameter (primaryPoint g) (reflected c p) e
  finite_horizon : carrierParameter (primaryPoint g) (reflected c p) e ≤ horizon lower P a0 e
  physical_emitter : onEmitter e (outgoing (primaryPoint g) (reflected c p)
    (carrierParameter (primaryPoint g) (reflected c p) e))
  emitter_orientation : frontFacing e (reflected c p)
  outgoing_first : ∀ ell ∈ Ioo 0 (carrierParameter (primaryPoint g) (reflected c p) e),
    ¬ sceneEvent η e (outgoing (primaryPoint g) (reflected c p) ell)

theorem complete_branch_of_boxes (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal) (hp : ‖p‖ ≤ (P:ℝ))
    (gradient : HasGradientAt η p (horizontal (primaryPoint g))) : CompleteBranch g e p := by
  have rp := reflected_vertical_pos g s p hp
  refine ⟨gradient,primaryParameter_pos g,?_,primary_onGraph g,view_norm c,unitNormal_norm p,
    reflected_norm c p,?_,reflected_carrier_positive g s p hp,?_,reflected_carrier_horizon g s p hp,
    ?_,?_,?_⟩
  · intro t ht hit
    rcases hit with graph | emitter
    · exact FreeSurfacePerspectiveCamera.primary_first g ht.1 ht.2 graph
    · exact incoming_emitter_excluded g s ht.1.le emitter
  · intro ell hell
    exact reflected_graph_clearance g s p hp hell
  · intro ell root
    exact carrier_unique rp.ne' e root
  · exact ⟨carrier_root rp.ne' e,reflected_emitter_support g s p hp⟩
  · simp only [frontFacing,s.downward]
    exact rp
  · intro ell hell hit
    rcases hit with graph | emitter
    · have strict := reflected_graph_clearance g s p hp hell.1
      exact (ne_of_lt strict) graph.symm
    · exact (ne_of_lt hell.2) (carrier_unique rp.ne' e emitter.1)

/-- Global graph admission and gradient meaning supply the slope bound used
by the actual reflection; no independent direction certificate is required. -/
theorem complete_branch_of_admissions (g : GraphAdmission c η P lower upper a0)
    (s : SceneBounds c P lower upper a0 e) (p : Horizontal)
    (gradient : HasGradientAt η p (horizontal (primaryPoint g))) : CompleteBranch g e p :=
  complete_branch_of_boxes g s p (slope_norm_of_gradient g p gradient) gradient

end
end Navier.Semantics.FreeSurfaceOpticalConeScene

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.sceneEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.sceneEvent
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrierParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrierParameter
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.horizon
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.directionLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.directionLower
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.directionUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.directionUpper
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_zero
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_horizontal
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_vertical
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.graph_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.graph_clearance
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.cone_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.cone_positive
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflection_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflection_margin
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_vertical_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_vertical_pos
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_graph_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_graph_clearance
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_root
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_unique
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_conditioning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_conditioning
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_positive
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_horizon
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.incoming_emitter_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.incoming_emitter_excluded
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_emitter_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_emitter_support
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_boxes
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_admissions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_admissions
