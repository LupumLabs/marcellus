import Max.Geometry.RotationPolygonCompileArithmetic
import Max.BackwardEuler.AttenuatedGridRowSelection
import Max.Geometry.RotationPolygonWordsAdd

/-! Exact row emission by the captured compiler, including reduction to an edge or vertex. -/

namespace Max.RotationPolygonCompileArithmetic

open Aeneas Aeneas.Std Result WP
open MaxRotationPolygonSource.rotation_polygon (PolygonRotationRow PolygonWeight)
open MaxRotationPolygonSource.rotation_polygon.compiler
open AttenuatedGridRow (Support Weights selectSupport segment triangle delta det)
open RotationPolygonWords (wordValue from_u64_spec)

set_option autoImplicit false

/-- The native vertex identifiers accompanying the selected geometric support. -/
inductive GridSupport where
  | vertex (p : GridVertex)
  | edge (a b : GridVertex)
  | face (a b c : GridVertex)

namespace GridSupport

def geometry : GridSupport → Support
  | .vertex p => .vertex (gridPoint p)
  | .edge a b => .edge (gridPoint a) (gridPoint b)
  | .face a b c => .face (gridPoint a) (gridPoint b) (gridPoint c)

def vertices : GridSupport → List GridVertex
  | .vertex p => [p]
  | .edge a b => [a, b]
  | .face a b c => [a, b, c]

def weights (s : GridSupport) (t : GridTarget) : Weights :=
  s.geometry.weights (targetScale t) (targetPoint t)

def entries (s : GridSupport) (t : GridTarget) : List (Usize × ℤ) :=
  let w := s.weights t
  match s with
  | .vertex p => [(p.vertex, w.n0)]
  | .edge a b => [(a.vertex, w.n0), (b.vertex, w.n1)]
  | .face a b c => [(a.vertex, w.n0), (b.vertex, w.n1), (c.vertex, w.n2)]

theorem entries_bounded (s : GridSupport) (t : GridTarget) (h : (s.weights t).Bounded) :
    ∀ e ∈ s.entries t, 0 ≤ e.2 ∧ e.2 ≤ (s.weights t).den := by
  intro e he
  cases s <;> simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  · subst e
    exact h.n0_bounds
  · rcases he with rfl | rfl
    · exact h.n0_bounds
    · exact h.n1_bounds
  · rcases he with rfl | rfl | rfl
    · exact h.n0_bounds
    · exact h.n1_bounds
    · exact h.n2_bounds

end GridSupport

def weightFields (w : PolygonWeight) : Usize × Bool × ℤ :=
  (w.vertex, w.numerator.negative, wordValue w.numerator.magnitude)

/-- The denominator, active term count, original directory IDs and unsigned weights
of a native row match the exact compiler output. -/
structure EncodesRow (row : PolygonRotationRow) (den : ℤ) (entries : List (Usize × ℤ)) : Prop where
  denominator : (wordValue row.denominator : ℤ) = den
  term_count : row.term_count.val = entries.length
  terms : (row.terms.val.take row.term_count.val).map weightFields =
    entries.map fun (i, n) => (i, false, n)

private theorem point_row_spec (t : GridTarget) (v : GridVertex) :
    ∃ row, point_row v.vertex = ok row ∧
      EncodesRow row ((GridSupport.vertex v).weights t).den ((GridSupport.vertex v).entries t) := by
  obtain ⟨unit, unitRun, unitValue⟩ := from_u64_spec 1#u64
  let term : PolygonWeight := ⟨v.vertex, ⟨false, unit⟩⟩
  let row : PolygonRotationRow := ⟨unit, 1#u8, Array.make 3#usize [term, UNUSED_TERM, UNUSED_TERM]⟩
  refine ⟨row, by simp [point_row, unitRun, weight, row, term], ?_⟩
  have hu : (wordValue unit : ℤ) = 1 := by exact_mod_cast unitValue
  refine ⟨hu, rfl, ?_⟩
  change [(v.vertex, false, (wordValue unit : ℤ))] = [(v.vertex, false, (1 : ℤ))]
  rw [hu]

private theorem small_word (n : I128) (h : 0 ≤ n.val) :
    ∃ w out, GridWide.from_nonnegative n = ok w ∧ w.word = ok out ∧
      (wordValue out : ℤ) = n.val := by
  obtain ⟨w, wRun, wVal⟩ := grid_from_nonnegative_spec n h
  obtain ⟨out, outRun, outVal⟩ := grid_word_spec w (wVal.symm ▸ h)
  exact ⟨w, out, wRun, outRun, outVal.trans wVal⟩

private theorem edge_row_spec (t : GridTarget) (a b : GridVertex) (ht : TargetFits t)
    (ha : VertexFits a) (hb : VertexFits b) (hL : 0 < targetScale t)
    (h : (GridSupport.edge a b).geometry.Valid (targetScale t) (targetPoint t)) :
    ∃ row, segment_row t a b = ok (some row) ∧
      EncodesRow row ((GridSupport.edge a b).weights t).den ((GridSupport.edge a b).entries t) := by
  obtain ⟨den, num, wRun, denVal, numVal⟩ := segment_weights_spec t a b ht ha hb hL
  let s := GridSupport.edge a b
  have denEq : den.val = (s.weights t).den := denVal
  have numEq : num.val = (s.weights t).n1 := numVal
  obtain ⟨_, _, hn, hd⟩ := h
  have numPositive : 0 < num.val := numEq.symm ▸ hn
  have numSmall : num.val < den.val := by rw [numEq, denEq]; exact hd
  have denPositive : 0 < den.val := numPositive.trans numSmall
  have denFit : den.val ≤ I128.max := by scalar_tac
  obtain ⟨diff, diffRun, diffVal⟩ := spec_imp_exists (I128.sub_spec (x := den) (y := num)
    (by rw [I128.min_eq]; omega) (by omega))
  obtain ⟨_, first, firstRun, firstWord, firstValue⟩ := small_word diff (by omega)
  obtain ⟨_, second, secondRun, secondWord, secondValue⟩ := small_word num numPositive.le
  obtain ⟨_, common, commonRun, commonWord, commonValue⟩ := small_word den denPositive.le
  let firstTerm : PolygonWeight := ⟨a.vertex, ⟨false, first⟩⟩
  let secondTerm : PolygonWeight := ⟨b.vertex, ⟨false, second⟩⟩
  let row : PolygonRotationRow := ⟨common, 2#u8,
    Array.make 3#usize [firstTerm, secondTerm, UNUSED_TERM]⟩
  have numBranch : ¬ num.val ≤ 0 := numPositive.not_ge
  have denBranch : ¬ den.val ≤ num.val := numSmall.not_ge
  refine ⟨row, ?_, commonValue.trans denEq, rfl, ?_⟩
  · simp [segment_row, wRun, numBranch, denBranch, diffRun, firstRun, firstWord, secondRun,
      secondWord, commonRun, commonWord, weight, row, firstTerm, secondTerm]
  · change [(a.vertex, false, (wordValue first : ℤ)), (b.vertex, false, (wordValue second : ℤ))] =
      [(a.vertex, false, (s.weights t).den - (s.weights t).n1), (b.vertex, false, (s.weights t).n1)]
    rw [firstValue, diffVal, secondValue, denEq, numEq]

private def nativeSupport (w : Weights) (a b c : GridVertex) : GridSupport :=
  if w.n0 = 0 then
    if w.n1 = 0 then .vertex c else if w.n2 = 0 then .vertex b else .edge b c
  else if w.n1 = 0 then
    if w.n2 = 0 then .vertex a else .edge a c
  else if w.n2 = 0 then .edge a b else .face a b c

private theorem nativeSupport_vertices (w : Weights) (a b c : GridVertex) :
    ∀ v ∈ (nativeSupport w a b c).vertices, v = a ∨ v = b ∨ v = c := by
  intro v
  unfold nativeSupport
  split <;> split <;> (try split) <;> simp [GridSupport.vertices] <;> aesop

private theorem nativeSupport_geometry (t : GridTarget) (a b c : GridVertex) :
    (nativeSupport (triangle (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b) (gridPoint c))
      a b c).geometry = selectSupport (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b) (gridPoint c) := by
  unfold nativeSupport selectSupport
  dsimp only
  split <;> split <;> (try split) <;> simp [GridSupport.geometry, *]

private def assembleTriangle (w : GridWeights) (a b c : GridVertex) : Result (Option PolygonRotationRow) := do
  let den ← w.den.word
  let n0 ← w.n0.word
  let t0 ← weight a.vertex n0
  let n1 ← w.n1.word
  let t1 ← weight b.vertex n1
  let n2 ← w.n2.word
  let t2 ← weight c.vertex n2
  ok (some ⟨den, 3#u8, Array.make 3#usize [t0, t1, t2]⟩)

private def assemble (t : GridTarget) (w : GridWeights) (s : GridSupport) : Result (Option PolygonRotationRow) :=
  match s with
  | .vertex p => do
    let row ← point_row p.vertex
    ok (some row)
  | .edge u v => segment_row t u v
  | .face u v z => assembleTriangle w u v z

private theorem face_row_spec (t : GridTarget) (w : GridWeights) (a b c : GridVertex)
    (decoded : gridWeightsValue w = (GridSupport.face a b c).weights t)
    (h : (gridWeightsValue w).Bounded) :
    ∃ row, assembleTriangle w a b c = ok (some row) ∧
      EncodesRow row ((GridSupport.face a b c).weights t).den ((GridSupport.face a b c).entries t) := by
  obtain ⟨den, denRun, denVal⟩ := grid_word_spec w.den h.den_pos.le
  obtain ⟨n0, n0Run, n0Val⟩ := grid_word_spec w.n0 h.n0_bounds.1
  obtain ⟨n1, n1Run, n1Val⟩ := grid_word_spec w.n1 h.n1_bounds.1
  obtain ⟨n2, n2Run, n2Val⟩ := grid_word_spec w.n2 h.n2_bounds.1
  let t0 : PolygonWeight := ⟨a.vertex, ⟨false, n0⟩⟩
  let t1 : PolygonWeight := ⟨b.vertex, ⟨false, n1⟩⟩
  let t2 : PolygonWeight := ⟨c.vertex, ⟨false, n2⟩⟩
  let row : PolygonRotationRow := ⟨den, 3#u8, Array.make 3#usize [t0, t1, t2]⟩
  let s := GridSupport.face a b c
  refine ⟨row, by simp [assembleTriangle, denRun, n0Run, n1Run, n2Run, weight, row, t0, t1, t2], ?_⟩
  refine ⟨denVal.trans (congrArg Weights.den decoded), rfl, ?_⟩
  change [(a.vertex, false, (wordValue n0 : ℤ)), (b.vertex, false, (wordValue n1 : ℤ)),
      (c.vertex, false, (wordValue n2 : ℤ))] = [(a.vertex, false, (s.weights t).n0),
      (b.vertex, false, (s.weights t).n1), (c.vertex, false, (s.weights t).n2)]
  have hv0 : (wordValue n0 : ℤ) = (s.weights t).n0 := n0Val.trans (congrArg Weights.n0 decoded)
  have hv1 : (wordValue n1 : ℤ) = (s.weights t).n1 := n1Val.trans (congrArg Weights.n1 decoded)
  have hv2 : (wordValue n2 : ℤ) = (s.weights t).n2 := n2Val.trans (congrArg Weights.n2 decoded)
  rw [hv0, hv1, hv2]

private theorem dispatch (t : GridTarget) (a b c : GridVertex) (w : GridWeights)
    (run : triangle_weights t a b c = ok w) (h : (gridWeightsValue w).Bounded) :
    compile_row t a b c = assemble t w (nativeSupport (gridWeightsValue w) a b c) := by
  have hd : 0 < gridWideValue w.den := h.den_pos
  have h0 : ¬ gridWideValue w.n0 < 0 := h.n0_bounds.1.not_gt
  have h1 : ¬ gridWideValue w.n1 < 0 := h.n1_bounds.1.not_gt
  have h2 : ¬ gridWideValue w.n2 < 0 := h.n2_bounds.1.not_gt
  simp only [compile_row, run, bind_tc_ok, grid_positive_spec, hd, if_true,
    grid_negative_spec, h0, h1, h2, if_false,
    grid_zero_spec, decide_eq_true_eq, nativeSupport, gridWeightsValue]
  split <;> split <;> (try split) <;> simp [assemble, assembleTriangle, *]

private theorem strictly_feasible_row (t : GridTarget) (w : GridWeights) (s : GridSupport)
    (ht : TargetFits t) (hL : 0 < targetScale t)
    (bounds : ∀ v ∈ s.vertices, VertexFits v)
    (valid : s.geometry.Valid (targetScale t) (targetPoint t))
    (fromFace : ∀ u v z, s = .face u v z →
      gridWeightsValue w = s.weights t ∧ (gridWeightsValue w).Bounded) :
    ∃ row, assemble t w s = ok (some row) ∧ EncodesRow row (s.weights t).den (s.entries t) := by
  cases s with
  | vertex u =>
    obtain ⟨row, run, value⟩ := point_row_spec t u
    exact ⟨row, by simp [assemble, run], value⟩
  | edge u v =>
    exact edge_row_spec t u v ht (bounds _ (by simp [GridSupport.vertices]))
      (bounds _ (by simp [GridSupport.vertices])) hL valid
  | face u v z =>
    obtain ⟨eq, bw⟩ := fromFace u v z rfl
    exact face_row_spec t w u v z eq bw

private theorem nativeSupport_face (w : Weights) (a b c u v z : GridVertex)
    (h : nativeSupport w a b c = .face u v z) : a = u ∧ b = v ∧ c = z := by
  unfold nativeSupport at h
  split at h <;> split at h <;> (try split at h) <;> simp_all

/-- A feasible counterclockwise fan cell emits a complete exact row. On its boundary,
the actual native identifiers and normalized weights are those of the selected edge or vertex. -/
theorem compile_row_spec (t : GridTarget) (a b c : GridVertex) (ht : TargetFits t)
    (ha : VertexFits a) (hb : VertexFits b) (hc : VertexFits c) (hL : 0 < targetScale t)
    (ccw : 0 < det (delta (gridPoint b) (gridPoint a)) (delta (gridPoint c) (gridPoint a)))
    (feasible : (triangle (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b) (gridPoint c)).Feasible) :
    ∃ (row : PolygonRotationRow) (s : GridSupport), compile_row t a b c = ok (some row) ∧
      s.geometry = selectSupport (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b) (gridPoint c) ∧
      (∀ v ∈ s.vertices, v = a ∨ v = b ∨ v = c) ∧
      EncodesRow row (s.weights t).den (s.entries t) := by
  let w := triangle (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b) (gridPoint c)
  obtain ⟨native, run, decoded⟩ := triangle_weights_spec t a b c ht ha hb hc
  let s := nativeSupport w a b c
  have chosen := nativeSupport_geometry t a b c
  have inputs := nativeSupport_vertices w a b c
  have valid : s.geometry.Valid (targetScale t) (targetPoint t) := by
    rw [show s.geometry = _ from chosen]
    exact AttenuatedGridRow.selectSupport_valid hL ccw feasible
  have bounded : (gridWeightsValue native).Bounded := by
    rw [decoded]
    exact Weights.bounded_of_sum (mul_pos hL ccw) feasible (AttenuatedGridRow.triangle_affine ..).sum_eq
  have supported : ∀ v ∈ s.vertices, VertexFits v := by
    intro v hv
    rcases inputs v hv with rfl | rfl | rfl <;> assumption
  have fromFace : ∀ u v z, s = .face u v z →
      gridWeightsValue native = s.weights t ∧ (gridWeightsValue native).Bounded := by
    intro u v z hs
    obtain ⟨rfl, rfl, rfl⟩ := nativeSupport_face w a b c u v z hs
    rw [hs]
    exact ⟨decoded, bounded⟩
  obtain ⟨row, rowRun, rowValue⟩ := strictly_feasible_row t native s ht hL supported valid fromFace
  refine ⟨row, s, ?_, chosen, inputs, rowValue⟩
  rw [dispatch t a b c native run bounded, decoded]
  exact rowRun

end Max.RotationPolygonCompileArithmetic

/-- info: 'Max.RotationPolygonCompileArithmetic.compile_row_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.compile_row_spec
