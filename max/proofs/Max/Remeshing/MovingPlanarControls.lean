import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Max.Remeshing.MovingPlanarContactReplay

/-! Exact controls for inherited pair coverage and transient mesh contact. -/

namespace Max.MovingPlanar.Controls

set_option autoImplicit false

private def fixed (p : Point ℚ) : Trajectory := ⟨p, p⟩

private def shear : Fin 4 → Trajectory :=
  ![fixed (0, 0), fixed (1, 0), ⟨(1, 1), (2, 1)⟩, ⟨(0, 1), (1, 1)⟩]

private def squareEdges : Fin 4 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (3, 0)]

private def squareGroup : EdgeGroup (Fin 4) :=
  .fork (.fork (.single 0) (.single 1)) (.fork (.single 2) (.single 3))

private def clockwise : Coverage PairEvidence := .evidence (.incident true false (.turning false))
private def separated : Coverage PairEvidence := .evidence (.sameSide true true)

private def squareCover : Coverage PairEvidence :=
  .withinSplit (.withinSplit .empty clockwise .empty)
    (.crossLeft
      (.crossRight separated (.evidence (.incident false true (.turning true))))
      (.crossRight clockwise separated))
    (.withinSplit .empty clockwise .empty)

theorem shear_all_pairs_and_time_split :
    checkBoundary squareEdges shear squareGroup squareCover = true ∧
    checkBoundary squareEdges shear squareGroup (.timeSplit (1/2) squareCover squareCover) = true := by
  decide +kernel

theorem omitted_cross_or_registered_edge_refused :
    checkBoundary squareEdges shear squareGroup
      (.withinSplit (.withinSplit .empty clockwise .empty) .empty
        (.withinSplit .empty clockwise .empty)) = false ∧
    checkBoundary squareEdges shear (.single 0) .empty = false := by
  decide +kernel

private def collinear : Fin 4 → Trajectory :=
  ![fixed (-1, 0), fixed (0, 0), fixed (1, 0), fixed (-1/2, 0)]

theorem straight_incidence_and_retracing :
    checkPair collinear (1, 0) (1, 2) 0 1 (.incident false false .opposite) = true ∧
    checkPair collinear (1, 0) (1, 3) 0 1 (.incident false false .opposite) = false := by
  decide +kernel

private def slidingLine (axis : Axis) (start finish : ℚ) : Fin 4 → Trajectory :=
  let point : ℚ → Point ℚ := match axis with
    | .x => fun z => (z, 0)
    | .y => fun z => (0, z)
  ![fixed (point 0), fixed (point 1), ⟨point start, point finish⟩,
    ⟨point (start + 1), point (finish + 1)⟩]

private def checkSlidingGap (axis : Axis) (firstBelow : Bool) (start finish : ℚ) : Bool :=
  let ends : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]
  let group := EdgeGroup.fork (.single 0) (.single 1)
  checkBoundary ends (slidingLine axis start finish) group
    (.withinSplit .empty (.evidence (.axisGap axis firstBelow)) .empty)

theorem disjoint_collinear_axis_gaps :
    checkSlidingGap .x true 2 (3/2) = true ∧
    checkSlidingGap .y false (-3) (-2) = true ∧
    checkPair (slidingLine .x 2 (3/2)) (0, 1) (2, 3) 0 1 (.axisGap .y true) = false := by
  decide +kernel

theorem collinear_axis_gap_touch_and_overlap :
    checkSlidingGap .x true 2 1 = false ∧
    checkNonincidentContactAt (slidingLine .x 2 1) (0, 1) (2, 3) 1 = true ∧
    checkSlidingGap .x true 2 (1/2) = false ∧
    checkNonincidentContactAt (slidingLine .x 2 (1/2)) (0, 1) (2, 3) 1 = true := by
  decide +kernel

private def openingTurn : Fin 3 → Trajectory :=
  ![fixed (0, 0), fixed (1, 0), ⟨(1, 2), (-2, -1)⟩]

private def openingEdges : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (0, 2)]
private def openingGroup : EdgeGroup (Fin 2) := .fork (.single 0) (.single 1)

theorem slab_switches_from_turn_to_opposite :
    let turning : Coverage PairEvidence := .evidence (.incident false false (.turning true))
    let opposite : Coverage PairEvidence := .evidence (.incident false false .opposite)
    checkBoundary openingEdges openingTurn openingGroup (.withinSplit .empty turning .empty) = false ∧
    checkBoundary openingEdges openingTurn openingGroup (.withinSplit .empty opposite .empty) = false ∧
    checkBoundary openingEdges openingTurn openingGroup
      (.withinSplit .empty (.timeSplit (1/2) turning opposite) .empty) = true := by
  decide +kernel

private def grazing : Fin 4 → Trajectory :=
  ![⟨(-1, -1/2), (-1, 1/2)⟩, ⟨(1/2, 1/2), (3/2, -1/2)⟩, fixed (0, 0), fixed (0, -1)]

theorem midpoint_grazing_is_missed_at_endpoints :
    checkNonincidentContactAt grazing (0, 1) (2, 3) 0 = false ∧
    checkNonincidentContactAt grazing (0, 1) (2, 3) 1 = false ∧
    checkNonincidentContactAt grazing (0, 1) (2, 3) (1/2) = true := by
  decide +kernel

private def earMotion : Fin 19 → Trajectory :=
  ![⟨(-1, 0), (-1, 0)⟩,
    ⟨(1, 0), (1, 0)⟩,
    ⟨(-4, 4), (4, 4)⟩,
    ⟨(-1, -1), (-1, -1)⟩,
    ⟨(1, -1), (1, -1)⟩,
    ⟨(5, -1), (5, -1)⟩,
    ⟨(5, 0), (5, 0)⟩,
    ⟨(6, -1), (6, -1)⟩,
    ⟨(6, 0), (6, 0)⟩,
    ⟨(6, 5), (6, 5)⟩,
    ⟨(5, 5), (5, 5)⟩,
    ⟨(6, 6), (6, 6)⟩,
    ⟨(5, 6), (5, 6)⟩,
    ⟨(1/2, 5), (1/2, 5)⟩,
    ⟨(1/2, 6), (1/2, 6)⟩,
    ⟨(-1/2, 5), (-1/2, 5)⟩,
    ⟨(-1/2, 6), (-1/2, 6)⟩,
    ⟨(-1/2, 3), (-1/2, 3)⟩,
    ⟨(1/2, 3), (1/2, 3)⟩]

private def earFaces : Fin 17 → Fin 19 × Fin 19 × Fin 19 :=
  ![(0, 1, 2),
    (3, 4, 1),
    (3, 1, 0),
    (4, 5, 6),
    (4, 6, 1),
    (5, 7, 8),
    (5, 8, 6),
    (6, 8, 9),
    (6, 9, 10),
    (10, 9, 11),
    (10, 11, 12),
    (13, 10, 12),
    (13, 12, 14),
    (15, 13, 14),
    (15, 14, 16),
    (17, 18, 13),
    (17, 13, 15)]

private def earEdges : Fin 19 → Fin 19 × Fin 19 :=
  ![(0, 3),
    (3, 4),
    (4, 5),
    (5, 7),
    (7, 8),
    (8, 9),
    (9, 11),
    (11, 12),
    (12, 14),
    (14, 16),
    (16, 15),
    (15, 17),
    (17, 18),
    (18, 13),
    (13, 10),
    (10, 6),
    (6, 1),
    (1, 2),
    (2, 0)]


private def earPoly (face : Fin 17) : Quadratic :=
  let vertices := earFaces face
  orientPoly (earMotion vertices.1) (earMotion vertices.2.1) (earMotion vertices.2.2)

theorem ear_faces_have_positive_constant_area :
    ∀ face, 0 < (earPoly face).constant ∧
      (earPoly face).linear = 0 ∧ (earPoly face).quadratic = 0 ∧
      (earPoly face).checkPositiveOn 0 1 = true := by
  decide +kernel

theorem ear_simultaneous_contacts :
    checkNonincidentContactAt earMotion (earEdges 11) (earEdges 17) (3/8) = true ∧
    checkNonincidentContactAt earMotion (earEdges 12) (earEdges 17) (3/8) = true := by
  decide +kernel

theorem ear_rejects_every_boundary_cover (group : EdgeGroup (Fin 19)) (proof : Coverage PairEvidence) :
    checkBoundary earEdges earMotion group proof = false := by
  cases passed : checkBoundary earEdges earMotion group proof with
  | false => rfl
  | true =>
    have bad := (checkNonincidentContactAt_sound earMotion _ _ _
      ear_simultaneous_contacts.1).2.2
    have good := checkBoundary_sound earEdges earMotion group proof passed
      ((3/8 : ℚ) : ℝ) (by norm_num) (by norm_num)
    exact (bad (good.2 11 17 (by decide))).elim

theorem ear_singleton_registration_passes :
    checkBoundary (fun _ : Fin 1 => earEdges 0) earMotion (.single 0) .empty = true ∧
      ∀ group proof, checkBoundary earEdges earMotion group proof = false :=
  ⟨by decide +kernel, ear_rejects_every_boundary_cover⟩

end Max.MovingPlanar.Controls
