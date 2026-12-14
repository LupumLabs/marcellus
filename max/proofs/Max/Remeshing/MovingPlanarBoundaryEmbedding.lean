import Max.Remeshing.MovingPlanarBoundary

/-! Injective evaluation of the registered boundary graph throughout an accepted slab. -/

namespace Max.MovingPlanar

set_option autoImplicit false

/-- Each registered vertex has one location. Other locations have an edge ID and an open parameter. -/
inductive BoundaryLocation {V E : Type*} (ends : E → V × V) where
  | vertex (v : V) (incident : ∃ e, v = (ends e).1 ∨ v = (ends e).2)
  | interior (e : E) (s : ℝ) (low : 0 < s) (high : s < 1)

noncomputable def BoundaryLocation.eval {V E : Type*} {ends : E → V × V}
    (motion : V → Trajectory) (t : ℝ) : BoundaryLocation ends → Point ℝ
  | .vertex v _ => (motion v).position t
  | .interior e s _ _ =>
    segmentPoint ((motion (ends e).1).position t) ((motion (ends e).2).position t) s

private theorem endpoint_onEdge {V : Type*} (motion : V → Trajectory) (t : ℝ)
    {edge : V × V} {v : V} (endpoint : v = edge.1 ∨ v = edge.2) :
    onEdge motion edge t ((motion v).position t) := by
  rcases endpoint with rfl | rfl
  · exact ⟨0, le_rfl, zero_le_one, segmentPoint_zero _ _⟩
  · exact ⟨1, zero_le_one, le_rfl, segmentPoint_one _ _⟩

private theorem endpoint_eq_of_position_eq {V : Type*} (position : V → Point ℝ)
    {edge : V × V} (noncollapsed : position edge.1 ≠ position edge.2)
    {u v : V} (hu : u = edge.1 ∨ u = edge.2) (hv : v = edge.1 ∨ v = edge.2)
    (same : position u = position v) : u = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact (noncollapsed same).elim
  · exact (noncollapsed same.symm).elim
  · rfl

private theorem interior_ne_endpoint {V : Type*} (position : V → Point ℝ)
    {edge : V × V} (noncollapsed : position edge.1 ≠ position edge.2)
    {s : ℝ} (low : 0 < s) (high : s < 1)
    {v : V} (endpoint : v = edge.1 ∨ v = edge.2) :
    segmentPoint (position edge.1) (position edge.2) s ≠ position v := by
  intro same
  rcases endpoint with rfl | rfl
  · exact (ne_of_gt low) (segmentPoint_injective noncollapsed
      (same.trans (segmentPoint_zero _ _).symm))
  · exact (ne_of_lt high) (segmentPoint_injective noncollapsed
      (same.trans (segmentPoint_one _ _).symm))

/-- Noncollapsed edges can meet only at a common registered vertex. These conditions give
injective evaluation on the boundary graph locations. -/
theorem BoundaryLocation.eval_injective {V E : Type*} {ends : E → V × V}
    (motion : V → Trajectory) (t : ℝ)
    (noncollapsed : ∀ e, (motion (ends e).1).position t ≠ (motion (ends e).2).position t)
    (pairs : ∀ a b, a ≠ b → PairGood motion (ends a) (ends b) t) :
    Function.Injective (BoundaryLocation.eval (ends := ends) motion t) := by
  classical
  let position (v : V) := (motion v).position t
  let point (e : E) (s : ℝ) := segmentPoint (position (ends e).1) (position (ends e).2) s
  have onOwnEdge (e : E) {s : ℝ} (low : 0 < s) (high : s < 1) :
      onEdge motion (ends e) t (point e s) :=
    ⟨s, low.le, high.le, rfl⟩
  have interior_edge_unique (a b : E) {s : ℝ} (low : 0 < s) (high : s < 1)
      (onB : onEdge motion (ends b) t (point a s)) : a = b := by
    by_contra distinct
    obtain ⟨v, va, _, same⟩ := pairs a b distinct _ (onOwnEdge a low high) onB
    exact interior_ne_endpoint position (noncollapsed a) low high va same
  have interior_ne_vertex (a : E) {s : ℝ} (low : 0 < s) (high : s < 1)
      (v : V) (incident : ∃ b, v = (ends b).1 ∨ v = (ends b).2) :
      point a s ≠ (motion v).position t := by
    intro same
    obtain ⟨b, vb⟩ := incident
    have onB : onEdge motion (ends b) t (point a s) := by
      rw [same]
      exact endpoint_onEdge motion t vb
    have edgesEqual := interior_edge_unique a b low high onB
    subst b
    exact interior_ne_endpoint position (noncollapsed a) low high vb same
  intro x y same
  cases x with
  | vertex u incidentU =>
    cases y with
    | vertex v incidentV =>
      change (motion u).position t = (motion v).position t at same
      obtain ⟨a, ua⟩ := incidentU
      obtain ⟨b, vb⟩ := incidentV
      have verticesEqual : u = v := by
        by_cases edgesEqual : a = b
        · subst b
          exact endpoint_eq_of_position_eq position (noncollapsed a) ua vb same
        · have onB := endpoint_onEdge motion t vb
          rw [← same] at onB
          obtain ⟨w, wa, wb, uw⟩ := pairs a b edgesEqual _ (endpoint_onEdge motion t ua) onB
          exact (endpoint_eq_of_position_eq position (noncollapsed a) ua wa uw).trans
            (endpoint_eq_of_position_eq position (noncollapsed b) wb vb (uw.symm.trans same))
      subst v
      rfl
    | interior a s low high =>
      exact (interior_ne_vertex a low high u incidentU same.symm).elim
  | interior a s low high =>
    cases y with
    | vertex v incidentV =>
      exact (interior_ne_vertex a low high v incidentV same).elim
    | interior b r lowB highB =>
      change point a s = point b r at same
      have onB : onEdge motion (ends b) t (point a s) := by
        rw [same]
        exact onOwnEdge b lowB highB
      have edgesEqual := interior_edge_unique a b low high onB
      subst b
      have parametersEqual := segmentPoint_injective (noncollapsed a) same
      subst r
      rfl

/-- Acceptance gives injective evaluation of the supplied graph on the closed unit step.
A disk-level claim requires this registration to cover the entire disk boundary. -/
theorem checkBoundary_injective {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (ends : E → V × V) (motion : V → Trajectory) (group : EdgeGroup E)
    (proof : Coverage PairEvidence) (passes : checkBoundary ends motion group proof = true) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Function.Injective (BoundaryLocation.eval (ends := ends) motion t) := by
  intro t low high
  obtain ⟨noncollapsed, pairs⟩ := checkBoundary_sound ends motion group proof passes t low high
  exact BoundaryLocation.eval_injective motion t noncollapsed pairs

end Max.MovingPlanar
