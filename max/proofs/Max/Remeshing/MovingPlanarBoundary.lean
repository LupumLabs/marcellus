import Max.Remeshing.MovingPlanarCoverage
import Max.Remeshing.MovingPlanarQuadratic
import Max.Remeshing.MovingPlanarSegments
import Mathlib.Data.Fintype.Basic

/-! Exact closed-slab face, edge, and boundary-pair evidence. -/

namespace Max.MovingPlanar

set_option autoImplicit false

def dotPoly (s u v : Trajectory) : Quadratic :=
  let ux := u.initial.1 - s.initial.1
  let uy := u.initial.2 - s.initial.2
  let vx := v.initial.1 - s.initial.1
  let vy := v.initial.2 - s.initial.2
  let udx := u.velocity.1 - s.velocity.1
  let udy := u.velocity.2 - s.velocity.2
  let vdx := v.velocity.1 - s.velocity.1
  let vdy := v.velocity.2 - s.velocity.2
  ⟨ux * vx + uy * vy, udx * vx + ux * vdx + udy * vy + uy * vdy,
    udx * vdx + udy * vdy⟩

theorem dotPoly_eval {F : Type*} [Field F] [CharZero F] (s u v : Trajectory) (t : F) :
    (dotPoly s u v).eval t = outwardDot (s.position t) (u.position t) (v.position t) := by
  simp [dotPoly, Quadratic.eval, outwardDot, Trajectory.velocity, Trajectory.position, segmentPoint]
  ring

def checkFaceOn (a b c : Trajectory) (lo hi : ℚ) : Bool :=
  (orientPoly a b c).checkPositiveOn lo hi

theorem checkFaceOn_eq_true_iff (a b c : Trajectory) (lo hi : ℚ) :
    checkFaceOn a b c lo hi = true ↔ lo ≤ hi ∧
      ∀ t : ℝ, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) →
        0 < orientation (a.position t) (b.position t) (c.position t) := by
  simpa only [checkFaceOn, orientPoly_eval] using
    (orientPoly a b c).checkPositiveOn_eq_true_iff lo hi

private theorem outwardDot_positive_iff (a b : Point ℝ) : 0 < outwardDot a b b ↔ a ≠ b := by
  constructor
  · rintro positive rfl
    simp [outwardDot] at positive
  · intro distinct
    simp only [outwardDot, ← pow_two]
    by_cases eqX : a.1 = b.1
    · have neY : b.2 ≠ a.2 := fun h => distinct (Prod.ext eqX h.symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr neY))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm eqX))) (sq_nonneg _)

def checkEdgeOn (a b : Trajectory) (lo hi : ℚ) : Bool :=
  (dotPoly a b b).checkPositiveOn lo hi

theorem checkEdgeOn_eq_true_iff (a b : Trajectory) (lo hi : ℚ) :
    checkEdgeOn a b lo hi = true ↔ lo ≤ hi ∧
      ∀ t : ℝ, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) → a.position t ≠ b.position t := by
  simpa only [checkEdgeOn, dotPoly_eval, outwardDot_positive_iff] using
    (dotPoly a b b).checkPositiveOn_eq_true_iff lo hi

/-- A positive pair certificate can check turn direction or strict opposite rays. -/
inductive IncidentEvidence where
  | turning (positive : Bool)
  | opposite

inductive Axis where
  | x
  | y

private def Axis.coord {F : Type*} : Axis → Point F → F
  | .x, p => p.1
  | .y, p => p.2

private def gapPoly (axis : Axis) (a b : Trajectory) : Quadratic :=
  ⟨axis.coord b.initial - axis.coord a.initial, axis.coord b.velocity - axis.coord a.velocity, 0⟩

private theorem gapPoly_eval (axis : Axis) (a b : Trajectory) (t : ℝ) :
    (gapPoly axis a b).eval t = axis.coord (b.position t) - axis.coord (a.position t) := by
  cases axis <;> simp [gapPoly, Axis.coord, Quadratic.eval, Trajectory.velocity, Trajectory.position, segmentPoint] <;>
    ring

inductive PairEvidence where
  | sameSide (referenceFirst positive : Bool)
  /-- All endpoints of one edge are strictly below both endpoints of the other on this axis. -/
  | axisGap (axis : Axis) (firstBelow : Bool)
  | incident (reverseFirst reverseSecond : Bool) (record : IncidentEvidence)

def onEdge {V : Type*} (motion : V → Trajectory) (edge : V × V) (t : ℝ) (p : Point ℝ) : Prop :=
  OnSegment ((motion edge.1).position t) ((motion edge.2).position t) p

/-- Every common point comes from a common registered vertex identity. -/
def PairGood {V : Type*} (motion : V → Trajectory) (a b : V × V) (t : ℝ) : Prop :=
  ∀ p, onEdge motion a t p → onEdge motion b t p →
    ∃ v, (v = a.1 ∨ v = a.2) ∧ (v = b.1 ∨ v = b.2) ∧ p = (motion v).position t

def Nonincident {V : Type*} (a b : V × V) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

instance {V : Type*} [DecidableEq V] (a b : V × V) : Decidable (Nonincident a b) := by
  unfold Nonincident
  infer_instance

theorem Nonincident.pairGood_iff {V : Type*} {a b : V × V} (separate : Nonincident a b)
    (motion : V → Trajectory) (t : ℝ) : PairGood motion a b t ↔
      ¬ Intersect ((motion a.1).position t) ((motion a.2).position t)
        ((motion b.1).position t) ((motion b.2).position t) := by
  constructor
  · rintro good ⟨p, onA, onB⟩
    obtain ⟨_, inA, inB, _⟩ := good p onA onB
    obtain ⟨ne₁₁, ne₁₂, ne₂₁, ne₂₂⟩ := separate
    rcases inA with rfl | rfl <;> rcases inB with h | h
    · exact ne₁₁ h
    · exact ne₁₂ h
    · exact ne₂₁ h
    · exact ne₂₂ h
  · exact fun noContact p onA onB => (noContact ⟨p, onA, onB⟩).elim

private theorem pairGood_swap {V : Type*} {motion : V → Trajectory} {a b : V × V} {t : ℝ}
    (good : PairGood motion a b t) : PairGood motion b a t := by
  intro p onB onA
  obtain ⟨v, inA, inB, same⟩ := good p onA onB
  exact ⟨v, inB, inA, same⟩

private def oriented {V : Type*} (reverse : Bool) (edge : V × V) : V × V :=
  if reverse then (edge.2, edge.1) else edge

private theorem onSegment_reverse {a b p : Point ℝ} (on : OnSegment a b p) : OnSegment b a p := by
  obtain ⟨t, low, high, rfl⟩ := on
  refine ⟨1 - t, sub_nonneg.mpr high, sub_le_self _ low, ?_⟩
  apply Prod.ext <;> simp only [segmentPoint] <;> ring

private theorem on_oriented_edge {V : Type*} (motion : V → Trajectory) (reverse : Bool)
    (edge : V × V) (t : ℝ) (p : Point ℝ) (on : onEdge motion edge t p) :
    onEdge motion (oriented reverse edge) t p := by
  cases reverse
  · exact on
  · exact onSegment_reverse on

private theorem oriented_first {V : Type*} (reverse : Bool) (edge : V × V) :
    (oriented reverse edge).1 = edge.1 ∨ (oriented reverse edge).1 = edge.2 := by
  cases reverse <;> simp [oriented]

private def checkSign (positive : Bool) (q : Quadratic) (lo hi : ℚ) : Bool :=
  if positive then q.checkPositiveOn lo hi else q.checkNegativeOn lo hi

private theorem checkSign_product (positive : Bool) (q r : Quadratic) (lo hi : ℚ)
    (hq : checkSign positive q lo hi = true) (hr : checkSign positive r lo hi = true)
    (t : ℝ) (low : (lo : ℝ) ≤ t) (high : t ≤ (hi : ℝ)) : 0 < q.eval t * r.eval t := by
  cases positive
  · exact mul_pos_of_neg_of_neg ((q.checkNegativeOn_eq_true_iff lo hi).mp hq |>.2 t low high)
      ((r.checkNegativeOn_eq_true_iff lo hi).mp hr |>.2 t low high)
  · exact mul_pos ((q.checkPositiveOn_eq_true_iff lo hi).mp hq |>.2 t low high)
      ((r.checkPositiveOn_eq_true_iff lo hi).mp hr |>.2 t low high)

private def checkSameSide {V : Type*} (motion : V → Trajectory) (a b : V × V)
    (positive : Bool) (lo hi : ℚ) : Bool :=
  checkSign positive (orientPoly (motion a.1) (motion a.2) (motion b.1)) lo hi &&
    checkSign positive (orientPoly (motion a.1) (motion a.2) (motion b.2)) lo hi

private theorem checkSameSide_sound {V : Type*} (motion : V → Trajectory) (a b : V × V)
    (positive : Bool) (lo hi : ℚ) (passes : checkSameSide motion a b positive lo hi = true)
    (t : ℝ) (low : (lo : ℝ) ≤ t) (high : t ≤ (hi : ℝ)) : PairGood motion a b t := by
  simp only [checkSameSide, Bool.and_eq_true] at passes
  have side := checkSign_product positive _ _ lo hi passes.1 passes.2 t low high
  simp only [orientPoly_eval] at side
  intro p onA onB
  exact ((disjoint_of_sameSide side) ⟨p, onA, onB⟩).elim

private def checkAxisGap {V : Type*} (motion : V → Trajectory) (a b : V × V)
    (axis : Axis) (lo hi : ℚ) : Bool :=
  let below (i j : V) := (gapPoly axis (motion i) (motion j)).checkPositiveOn lo hi
  (below a.1 b.1 && below a.1 b.2) && (below a.2 b.1 && below a.2 b.2)

private theorem coord_bounds (axis : Axis) {a b p : Point ℝ} (on : OnSegment a b p) :
    min (axis.coord a) (axis.coord b) ≤ axis.coord p ∧ axis.coord p ≤ max (axis.coord a) (axis.coord b) := by
  have box := ((onSegment_iff_endpointContact a b p).mp on).2
  have product : (axis.coord p - axis.coord a) * (axis.coord p - axis.coord b) ≤ 0 := by
    cases axis with
    | x => exact box.1
    | y => exact box.2
  simp only [mul_nonpos_iff, sub_nonneg, sub_nonpos] at product
  rcases product with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨(min_le_left _ _).trans ha, hb.trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans hb, ha.trans (le_max_left _ _)⟩

private theorem checkAxisGap_sound {V : Type*} (motion : V → Trajectory) (a b : V × V)
    (axis : Axis) (lo hi : ℚ) (passes : checkAxisGap motion a b axis lo hi = true)
    (t : ℝ) (low : (lo : ℝ) ≤ t) (high : t ≤ (hi : ℝ)) : PairGood motion a b t := by
  simp only [checkAxisGap, Bool.and_eq_true] at passes
  have below (i j : V) (ok : (gapPoly axis (motion i) (motion j)).checkPositiveOn lo hi = true) :
      axis.coord ((motion i).position t) < axis.coord ((motion j).position t) := by
    have strict := ((gapPoly axis (motion i) (motion j)).checkPositiveOn_eq_true_iff lo hi).mp ok |>.2 t low high
    rwa [gapPoly_eval, sub_pos] at strict
  have separated := max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨below _ _ passes.1.1, below _ _ passes.1.2⟩,
    lt_min_iff.mpr ⟨below _ _ passes.2.1, below _ _ passes.2.2⟩⟩
  intro p onA onB
  have upper := (coord_bounds axis onA).2
  have lower := (coord_bounds axis onB).1
  exact (not_le_of_gt separated (lower.trans upper)).elim

def checkPair {V : Type*} [DecidableEq V] (motion : V → Trajectory) (a b : V × V)
    (lo hi : ℚ) : PairEvidence → Bool
  | .sameSide referenceFirst positive =>
    if referenceFirst then checkSameSide motion a b positive lo hi
    else checkSameSide motion b a positive lo hi
  | .axisGap axis firstBelow =>
    if firstBelow then checkAxisGap motion a b axis lo hi
    else checkAxisGap motion b a axis lo hi
  | .incident reverseFirst reverseSecond record =>
    let first := oriented reverseFirst a
    let second := oriented reverseSecond b
    if first.1 = second.1 then
      match record with
      | .turning positive =>
        checkSign positive (orientPoly (motion first.1) (motion first.2) (motion second.2)) lo hi
      | .opposite => (dotPoly (motion first.1) (motion first.2) (motion second.2)).checkNegativeOn lo hi
    else false

theorem checkPair_sound {V : Type*} [DecidableEq V] (motion : V → Trajectory) (a b : V × V)
    (lo hi : ℚ) (record : PairEvidence) (passes : checkPair motion a b lo hi record = true)
    (t : ℝ) (low : (lo : ℝ) ≤ t) (high : t ≤ (hi : ℝ)) : PairGood motion a b t := by
  cases record with
  | sameSide first positive =>
    cases first
    · exact pairGood_swap (checkSameSide_sound motion b a positive lo hi passes t low high)
    · exact checkSameSide_sound motion a b positive lo hi passes t low high
  | axisGap axis firstBelow =>
    cases firstBelow
    · exact pairGood_swap (checkAxisGap_sound motion b a axis lo hi passes t low high)
    · exact checkAxisGap_sound motion a b axis lo hi passes t low high
  | incident reverseFirst reverseSecond record =>
    let first := oriented reverseFirst a
    let second := oriented reverseSecond b
    change (if first.1 = second.1 then _ else false) = true at passes
    by_cases shared : first.1 = second.1
    · rw [if_pos shared] at passes
      have only : MeetOnlyAt ((motion first.1).position t) ((motion first.2).position t)
          ((motion second.2).position t) := by
        cases record with
        | turning positive =>
          let pol := orientPoly (motion first.1) (motion first.2) (motion second.2)
          have strict : checkSign positive pol lo hi = true := passes
          have sign := checkSign_product positive pol pol lo hi strict strict t low high
          change 0 < (orientPoly (motion first.1) (motion first.2) (motion second.2)).eval t *
            (orientPoly (motion first.1) (motion first.2) (motion second.2)).eval t at sign
          simp only [orientPoly_eval] at sign
          apply meetOnly_of_orientation_ne
          intro zero
          rw [zero, zero_mul] at sign
          exact (lt_irrefl _ sign)
        | opposite =>
          have dot := ((dotPoly (motion first.1) (motion first.2) (motion second.2)).checkNegativeOn_eq_true_iff
            lo hi).mp passes |>.2 t low high
          rw [dotPoly_eval] at dot
          exact meetOnly_of_outwardDot_neg dot
      intro p onA onB
      have firstOn := on_oriented_edge motion reverseFirst a t p onA
      have secondOn := on_oriented_edge motion reverseSecond b t p onB
      change OnSegment ((motion second.1).position t) ((motion second.2).position t) p at secondOn
      rw [← shared] at secondOn
      exact ⟨first.1, oriented_first _ _, shared.symm ▸ oriented_first reverseSecond b,
        only p firstOn secondOn⟩
    · simp [shared] at passes

def checkBoundaryLeaf {V E : Type*} [DecidableEq V] (ends : E → V × V) (motion : V → Trajectory) :
    PairScope E → ℚ → ℚ → PairEvidence → Bool
  | .cross (.single a) (.single b), lo, hi, evidence => checkPair motion (ends a) (ends b) lo hi evidence
  | _, _, _, _ => false

theorem checkBoundaryLeaf_sound {V E : Type*} [DecidableEq V] (ends : E → V × V)
    (motion : V → Trajectory) (scope : PairScope E) (lo hi : ℚ) (record : PairEvidence)
    (passes : checkBoundaryLeaf ends motion scope lo hi record = true) :
    scope.SlabClaim lo hi (fun a b t => PairGood motion (ends a) (ends b) t) := by
  cases scope with
  | within group => simp [checkBoundaryLeaf] at passes
  | cross left right =>
    cases left <;> cases right <;> try simp [checkBoundaryLeaf] at passes
    intro a b contained t low high
    rcases contained with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact checkPair_sound _ _ _ lo hi record passes t low high
    · exact pairGood_swap (checkPair_sound _ _ _ lo hi record passes t low high)

/-- Bind the group to every registered edge and check both edge and pair obligations. -/
def checkBoundary {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (ends : E → V × V) (motion : V → Trajectory) (group : EdgeGroup E)
    (proof : Coverage PairEvidence) : Bool :=
  (decide (∀ e, group.containsEdge e = true) &&
    decide (∀ e, checkEdgeOn (motion (ends e).1) (motion (ends e).2) 0 1 = true)) &&
    Coverage.check (checkBoundaryLeaf ends motion) (.within group) 0 1 proof

theorem checkBoundary_sound {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (ends : E → V × V) (motion : V → Trajectory) (group : EdgeGroup E)
    (proof : Coverage PairEvidence) (passes : checkBoundary ends motion group proof = true) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∀ e, (motion (ends e).1).position t ≠ (motion (ends e).2).position t) ∧
      ∀ a b, a ≠ b → PairGood motion (ends a) (ends b) t := by
  simp only [checkBoundary, Bool.and_eq_true, decide_eq_true_eq] at passes
  intro t low high
  refine ⟨fun e => ((checkEdgeOn_eq_true_iff _ _ 0 1).mp (passes.1.2 e)).2 t
    (by simpa using low) (by simpa using high), ?_⟩
  intro a b distinct
  exact Coverage.check_sound (checkBoundaryLeaf ends motion) (fun i j u => PairGood motion (ends i) (ends j) u)
    (checkBoundaryLeaf_sound ends motion) (.within group) 0 1 proof passes.2 a b
    ⟨distinct, (group.containsEdge_eq_true_iff a).mp (passes.1.1 a),
      (group.containsEdge_eq_true_iff b).mp (passes.1.1 b)⟩
    t (by simpa using low) (by simpa using high)

end Max.MovingPlanar
