import Max.Remeshing.MovingPlanarStaticTriangles
import Max.Remeshing.MovingPlanarStaticLocalCharts
import Mathlib.Order.Interval.Set.Infinite

/-! At nonvertex points, incident triangles give a local affine chart or two
opposite affine half-plane charts. -/

namespace Max.MovingPlanar.PlanarMesh

open Set Filter Topology

set_option autoImplicit false

variable {V F : Type*} {m : PlanarMesh V F}

private theorem triangle_of_vertices {f : F} {a b c : V}
    (corners : m.vertices f = {a, b, c}) :
    m.triangle f = convexHull ℝ ({m.reference a, m.reference b, m.reference c} : Set (Point ℝ)) := by
  rw [triangle, corners, image_insert_eq, image_insert_eq, image_singleton]

private theorem rotate_vertices {f : F} {a b c : V} (corners : m.vertices f = {a, b, c}) :
    m.vertices f = {b, c, a} := by
  rw [corners]
  ext x
  simp [or_comm, or_left_comm]

/-- A point off the opposite edge forces the missing corner into every
incident triangle by the intersection condition. -/
theorem corner_mem_of_incident (disk : m.IsTriangulatedDisk)
    {f k : F} {a b c : V} {x : Point ℝ} (corners : m.vertices f = {a, b, c})
    (hf : x ∈ m.triangle f) (hk : x ∈ m.triangle k)
    (offSide : orientation (m.reference b) (m.reference c) x ≠ 0) :
    a ∈ m.vertices k := by
  by_contra absent
  have sides : m.reference '' (m.vertices f ∩ m.vertices k) ⊆
      {m.reference b, m.reference c} := by
    rintro _ ⟨v, ⟨hv, hkv⟩, rfl⟩
    rw [corners, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact (absent hkv).elim
    · simp
    · simp
  exact offSide (orientation_eq_zero_on_edge_hull (convexHull_mono sides (disk.glue f k ⟨hf, hk⟩)))

/-- An interior point of a registered edge can belong only to faces that
contain both of its endpoint identities. -/
theorem incident_endpoints_of_open_edge (disk : m.IsTriangulatedDisk)
    {f k : F} {a b c : V} {t : ℝ}
    (corners : m.vertices f = {a, b, c})
    (area : 0 < orientation (m.reference a) (m.reference b) (m.reference c))
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (member : segmentPoint (m.reference a) (m.reference b) t ∈ m.triangle k) :
    a ∈ m.vertices k ∧ b ∈ m.vertices k := by
  have hfa : a ∈ m.vertices f := by simp [corners]
  have hfb : b ∈ m.vertices f := by simp [corners]
  have hf : segmentPoint (m.reference a) (m.reference b) t ∈ m.triangle f := by
    rw [segmentPoint_eq_lineMap]
    exact (convex_convexHull ℝ _).lineMap_mem (m.vertex_mem_triangle hfa)
      (m.vertex_mem_triangle hfb) ⟨ht.1.le, ht.2.le⟩
  have bc : 0 < orientation (m.reference b) (m.reference c)
      (segmentPoint (m.reference a) (m.reference b) t) := by
    rw [orientation_segmentPoint, orientation_first, mul_zero, add_zero,
      ← orientation_cycle (m.reference a) (m.reference b) (m.reference c)]
    exact mul_pos (sub_pos.mpr ht.2) area
  have ca : 0 < orientation (m.reference c) (m.reference a)
      (segmentPoint (m.reference a) (m.reference b) t) := by
    rw [orientation_segmentPoint, orientation_second, mul_zero, zero_add,
      ← orientation_cycle (m.reference b) (m.reference c) (m.reference a),
      ← orientation_cycle (m.reference a) (m.reference b) (m.reference c)]
    exact mul_pos ht.1 area
  exact ⟨corner_mem_of_incident disk corners hf member bc.ne',
    corner_mem_of_incident disk (rotate_vertices corners) hf member ca.ne'⟩

private theorem area_cycle_pos {a b c : V}
    (h : 0 < orientation (m.reference a) (m.reference b) (m.reference c)) :
    0 < orientation (m.reference b) (m.reference c) (m.reference a) :=
  orientation_cycle _ _ _ ▸ h

private theorem vertices_ncard (disk : m.IsTriangulatedDisk) (f : F) :
    (m.vertices f).ncard = 3 := by
  let a := (m.face f).1
  let b := (m.face f).2.1
  let c := (m.face f).2.2
  have area : 0 < orientation (m.reference a) (m.reference b) (m.reference c) := disk.oriented f
  have ab : a ≠ b := fun h => by simp [h, orientation] at area
  have bc : b ≠ c := fun h => by simp [h] at area
  have ac : a ≠ c := fun h => by simp [h] at area
  change ({a, b, c} : Set V).ncard = 3
  rw [ncard_insert_of_notMem (by simp [ab, ac]) (by simp),
    ncard_insert_of_notMem (by simp [bc]) (finite_singleton _), ncard_singleton]

private theorem same_incident_of_strict (disk : m.IsTriangulatedDisk)
    {f k : F} {a b c : V} {x : Point ℝ} (corners : m.vertices f = {a, b, c})
    (hf : x ∈ m.triangle f) (hk : x ∈ m.triangle k)
    (ab : orientation (m.reference a) (m.reference b) x ≠ 0)
    (bc : orientation (m.reference b) (m.reference c) x ≠ 0)
    (ca : orientation (m.reference c) (m.reference a) x ≠ 0) :
    f = k := by
  apply disk.distinctFaces
  have corners' := rotate_vertices corners
  have corners'' := rotate_vertices corners'
  have hsub : m.vertices f ⊆ m.vertices k := by
    rw [corners]
    exact insert_subset (corner_mem_of_incident disk corners hf hk bc)
      (insert_subset (corner_mem_of_incident disk corners' hf hk ca)
        (singleton_subset_iff.mpr (corner_mem_of_incident disk corners'' hf hk ab)))
  exact eq_of_subset_of_ncard_le hsub (by rw [vertices_ncard disk f, vertices_ncard disk k])
    (by simp [vertices])

private theorem off_vertex_location (disk : m.IsTriangulatedDisk) {f : F} {x : Point ℝ}
    (hf : x ∈ m.triangle f) (off : x ∉ range m.reference) :
    (∀ k, x ∈ m.triangle k → k = f) ∨
      ∃ (a b c : V) (t : ℝ), m.vertices f = {a, b, c} ∧
        0 < orientation (m.reference a) (m.reference b) (m.reference c) ∧
        t ∈ Ioo (0 : ℝ) 1 ∧ x = segmentPoint (m.reference a) (m.reference b) t := by
  let a := (m.face f).1
  let b := (m.face f).2.1
  let c := (m.face f).2.2
  have corners : m.vertices f = {a, b, c} := rfl
  have harea : 0 < orientation (m.reference a) (m.reference b) (m.reference c) := disk.oriented f
  have casesEdge {a b c : V} (cs : m.vertices f = {a, b, c})
      (area : 0 < orientation (m.reference a) (m.reference b) (m.reference c))
      (zero : orientation (m.reference a) (m.reference b) x = 0) :
      ∃ (a b c : V) (t : ℝ), m.vertices f = {a, b, c} ∧
        0 < orientation (m.reference a) (m.reference b) (m.reference c) ∧
        t ∈ Ioo (0 : ℝ) 1 ∧ x = segmentPoint (m.reference a) (m.reference b) t := by
    obtain ⟨t, ht, eq⟩ := open_edge_of_zero_orientation area (triangle_of_vertices cs ▸ hf) zero
      (fun eq => off ⟨a, eq.symm⟩) (fun eq => off ⟨b, eq.symm⟩)
    exact ⟨a, b, c, t, cs, area, ht, eq⟩
  by_cases ab : orientation (m.reference a) (m.reference b) x = 0
  · exact .inr (casesEdge corners harea ab)
  let corners' := rotate_vertices corners
  let area' := area_cycle_pos harea
  by_cases bc : orientation (m.reference b) (m.reference c) x = 0
  · exact .inr (casesEdge corners' area' bc)
  by_cases ca : orientation (m.reference c) (m.reference a) x = 0
  · exact .inr (casesEdge (rotate_vertices corners') (area_cycle_pos area') ca)
  exact .inl fun k hk => (same_incident_of_strict disk corners hf hk ab bc ca).symm

private theorem corners_of_endpoints (disk : m.IsTriangulatedDisk) {f : F} {a b : V}
    (ha : a ∈ m.vertices f) (hb : b ∈ m.vertices f) (different : a ≠ b) :
    ∃ c, m.vertices f = {a, b, c} ∧
      orientation (m.reference a) (m.reference b) (m.reference c) ≠ 0 := by
  let u := (m.face f).1
  let v := (m.face f).2.1
  let w := (m.face f).2.2
  have h : 0 < orientation (m.reference u) (m.reference v) (m.reference w) := disk.oriented f
  have h' := area_cycle_pos h
  have h'' := area_cycle_pos h'
  change a ∈ ({u, v, w} : Set V) at ha
  change b ∈ ({u, v, w} : Set V) at hb
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (different rfl).elim
  · exact ⟨w, rfl, h.ne'⟩
  · exact ⟨v, by ext z; simp [vertices, u, v, w, or_comm],
      by rw [orientation_reverse]; exact neg_ne_zero.mpr h''.ne'⟩
  · exact ⟨w, by ext z; simp [vertices, u, v, w, or_left_comm],
      by rw [orientation_reverse]; exact neg_ne_zero.mpr h.ne'⟩
  · exact (different rfl).elim
  · exact ⟨u, rotate_vertices rfl, h'.ne'⟩
  · exact ⟨v, rotate_vertices (rotate_vertices rfl), h''.ne'⟩
  · exact ⟨u, by ext z; simp [vertices, u, v, w, or_left_comm, or_comm],
      by rw [orientation_reverse]; exact neg_ne_zero.mpr h'.ne'⟩
  · exact (different rfl).elim

private theorem common_triangle_orientation_zero (disk : m.IsTriangulatedDisk)
    {a b c d : V} {f k : F} {y : Point ℝ}
    (cf : m.vertices f = {a, b, c}) (ck : m.vertices k = {a, b, d}) (different : f ≠ k)
    (yf : y ∈ m.triangle f) (yk : y ∈ m.triangle k) :
    orientation (m.reference a) (m.reference b) y = 0 := by
  have sub : m.reference '' (m.vertices f ∩ m.vertices k) ⊆ {m.reference a, m.reference b} := by
    rintro _ ⟨v, ⟨vf, vk⟩, rfl⟩
    simp only [cf, ck, mem_insert_iff, mem_singleton_iff] at vf vk
    rcases vf with rfl | rfl | rfl
    · simp
    · simp
    · rcases vk with rfl | rfl | same
      · simp
      · simp
      · exact (different (disk.distinctFaces (by rw [cf, ck, same]))).elim
  exact orientation_eq_zero_on_edge_hull (convexHull_mono sub (disk.glue f k ⟨yf, yk⟩))

private theorem opposite_incident_areas (disk : m.IsTriangulatedDisk)
    {a b c d : V} {f k : F} {t : ℝ}
    (cf : m.vertices f = {a, b, c}) (ck : m.vertices k = {a, b, d}) (different : f ≠ k)
    (af : orientation (m.reference a) (m.reference b) (m.reference c) ≠ 0)
    (ak : orientation (m.reference a) (m.reference b) (m.reference d) ≠ 0)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    orientation (m.reference a) (m.reference b) (m.reference c) *
      orientation (m.reference a) (m.reference b) (m.reference d) < 0 := by
  let a' := m.reference a
  let b' := m.reference b
  let c' := m.reference c
  let x := segmentPoint a' b' t
  let φ := orientation a' b'
  have evF := triangle_hull_eventually_edge af ht
  have evK := triangle_hull_eventually_edge ak ht
  let ray (s : ℝ) := segmentPoint x c' s
  have ray_cont : Continuous ray := by unfold ray segmentPoint; fun_prop
  have ray_tendsto : Tendsto ray (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [ray] using ray_cont.tendsto 0
  have close : ∀ᶠ s in 𝓝 (0 : ℝ),
      (ray s ∈ m.triangle f ↔ 0 ≤ φ c' * φ (ray s)) ∧
        (ray s ∈ m.triangle k ↔ 0 ≤ φ (m.reference d) * φ (ray s)) := by
    filter_upwards [ray_tendsto.eventually evF, ray_tendsto.eventually evK] with s hsf hsk
    exact ⟨triangle_of_vertices cf ▸ hsf, triangle_of_vertices ck ▸ hsk⟩
  obtain ⟨ε, hε, near⟩ := Metric.mem_nhds_iff.mp close
  let s : ℝ := ε / 2
  have hs : 0 < s := half_pos hε
  have hsball : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    exact half_lt_self hε
  obtain ⟨fmodel, kmodel⟩ := near hsball
  have line : φ (ray s) = s * φ c' := by
    dsimp [ray, φ, x]
    rw [orientation_segmentPoint, orientation_segmentPoint, orientation_first, orientation_second]
    ring
  by_contra! product
  have yf : ray s ∈ m.triangle f := fmodel.mpr (by
    rw [line, mul_left_comm]
    exact mul_nonneg hs.le (mul_self_nonneg _))
  have yk : ray s ∈ m.triangle k := kmodel.mpr (by
    rw [line, mul_left_comm, mul_comm (φ (m.reference d)) (φ c')]
    exact mul_nonneg hs.le product)
  have zero := common_triangle_orientation_zero disk cf ck different yf yk
  change φ (ray s) = 0 at zero
  rw [line] at zero
  exact (mul_ne_zero hs.ne' af) zero

variable {g : Point ℝ → Point ℝ}

private theorem locally_injective_across_edge (disk : m.IsTriangulatedDisk)
    (aff : m.AffineOnFaces g) (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {f₀ f k : F} {a b c₀ : V} {t : ℝ}
    (corners : m.vertices f₀ = {a, b, c₀})
    (area : 0 < orientation (m.reference a) (m.reference b) (m.reference c₀))
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hf : segmentPoint (m.reference a) (m.reference b) t ∈ m.triangle f)
    (hk : segmentPoint (m.reference a) (m.reference b) t ∈ m.triangle k) (different : f ≠ k) :
    let x := segmentPoint (m.reference a) (m.reference b) t
    ∀ᶠ p : Point ℝ × Point ℝ in 𝓝 (x, x),
      p.1 ∈ m.triangle f → p.2 ∈ m.triangle k → g p.1 = g p.2 → p.1 = p.2 := by
  change ∀ᶠ p : Point ℝ × Point ℝ in 𝓝 (_, _), _
  let A := m.reference a
  let B := m.reference b
  let x := segmentPoint A B t
  have ab : a ≠ b := fun eq => by simp [eq, orientation] at area
  obtain ⟨fa, fb⟩ := incident_endpoints_of_open_edge disk corners area ht hf
  obtain ⟨ka, kb⟩ := incident_endpoints_of_open_edge disk corners area ht hk
  obtain ⟨c, cf, af⟩ := corners_of_endpoints disk fa fb ab
  obtain ⟨d, ck, ak⟩ := corners_of_endpoints disk ka kb ab
  have opposite := opposite_incident_areas disk cf ck different af ak ht
  let sF := orientation A B (m.reference c)
  let sK := orientation A B (m.reference d)
  obtain ⟨L, agreesL, detL⟩ := positive_chart disk aff pos f
  obtain ⟨R, agreesR, detR⟩ := positive_chart disk aff pos k
  have evF := triangle_hull_eventually_edge af ht
  have evK := triangle_hull_eventually_edge ak ht
  filter_upwards [(continuous_fst.tendsto (x, x)).eventually evF,
    (continuous_fst.tendsto (x, x)).eventually evK,
    (continuous_snd.tendsto (x, x)).eventually evK] with p fleft kleft kright py pz eq
  have tf : orientation (g A) (g B) (g p.1) = chartDet L * orientation A B p.1 := by
    rw [agreesL (m.vertex_mem_triangle fa), agreesL (m.vertex_mem_triangle fb), agreesL py,
      affine_det_orientation]
  have tk : orientation (g A) (g B) (g p.1) = chartDet R * orientation A B p.2 := by
    rw [eq, agreesR (m.vertex_mem_triangle ka), agreesR (m.vertex_mem_triangle kb), agreesR pz,
      affine_det_orientation]
  let u := orientation (g A) (g B) (g p.1)
  have nonnegF : 0 ≤ sF * u := by
    change 0 ≤ sF * orientation (g A) (g B) (g p.1)
    rw [tf, mul_left_comm, mul_nonneg_iff_of_pos_left detL]
    exact fleft.mp (triangle_of_vertices cf ▸ py)
  have nonnegK : 0 ≤ sK * u := by
    change 0 ≤ sK * orientation (g A) (g B) (g p.1)
    rw [tk, mul_left_comm, mul_nonneg_iff_of_pos_left detR]
    exact kright.mp (triangle_of_vertices ck ▸ pz)
  have zero : u = 0 := by
    by_contra h
    have neg : (sF * u) * (sK * u) < 0 := by
      rw [show (sF * u) * (sK * u) = (sF * sK) * u ^ 2 by ring]
      exact mul_neg_of_neg_of_pos opposite (sq_pos_of_ne_zero h)
    exact neg.not_ge (mul_nonneg nonnegF nonnegK)
  have yline : orientation A B p.1 = 0 :=
    (mul_eq_zero.mp (tf.symm.trans zero)).resolve_left detL.ne'
  have again : p.1 ∈ m.triangle k := by
    rw [triangle_of_vertices ck]
    exact kleft.mpr (by rw [yline, mul_zero])
  exact injOn_triangle disk aff pos k again pz eq

/-- Off the original vertices each preimage has an injective chart on the
carrier. At a shared open edge the two charts send the opposite half-planes
to opposite half-planes and agree on the edge. -/
theorem injOn_near_nonvertex (disk : m.IsTriangulatedDisk)
    (aff : m.AffineOnFaces g) (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {x : Point ℝ} (hx : x ∈ m.carrier) (off : x ∉ range m.reference) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn g (U ∩ m.carrier) := by
  letI := disk.finiteFaces
  obtain ⟨f₀, h₀⟩ := mem_iUnion.mp hx
  have incidentLeft := (continuous_fst.tendsto (x, x)).eventually (m.eventually_incident x)
  have incidentRight := (continuous_snd.tendsto (x, x)).eventually (m.eventually_incident x)
  have loc : ∀ᶠ p : Point ℝ × Point ℝ in 𝓝 (x, x),
      p.1 ∈ m.carrier → p.2 ∈ m.carrier → g p.1 = g p.2 → p.1 = p.2 := by
    have pairs : ∀ᶠ p : Point ℝ × Point ℝ in 𝓝 (x, x), ∀ f k,
        x ∈ m.triangle f → x ∈ m.triangle k →
          p.1 ∈ m.triangle f → p.2 ∈ m.triangle k → g p.1 = g p.2 → p.1 = p.2 := by
      apply eventually_all.mpr
      intro f
      apply eventually_all.mpr
      intro k
      by_cases hf : x ∈ m.triangle f
      · by_cases hk : x ∈ m.triangle k
        · by_cases same : f = k
          · subst k
            exact Eventually.of_forall fun _ _ _ hy hz eq => injOn_triangle disk aff pos f hy hz eq
          · rcases off_vertex_location disk h₀ off with unique | ⟨a, b, c, t, corners, area, ht, xeq⟩
            · exact (same ((unique f hf).trans (unique k hk).symm)).elim
            · subst x
              filter_upwards [locally_injective_across_edge disk aff pos corners area ht hf hk same]
                with p hh _ _
              exact hh
        · exact Eventually.of_forall fun _ _ h => (hk h).elim
      · exact Eventually.of_forall fun _ h => (hf h).elim
    filter_upwards [incidentLeft, incidentRight, pairs] with p pleft pright hp y z eq
    obtain ⟨f, hy⟩ := mem_iUnion.mp y
    obtain ⟨k, hz⟩ := mem_iUnion.mp z
    exact hp f k (pleft f hy) (pright k hz) hy hz eq
  obtain ⟨U, hU, W, hW, smaller⟩ := mem_nhds_prod_iff.mp loc
  refine ⟨interior (U ∩ W), isOpen_interior, mem_interior_iff_mem_nhds.mpr (inter_mem hU hW), ?_⟩
  intro y hy z hz eq
  have pair : (y, z) ∈ U ×ˢ W := ⟨(interior_subset hy.1).1, (interior_subset hz.1).2⟩
  exact smaller pair hy.2 hz.2 eq

theorem reference_range_finite (disk : m.IsTriangulatedDisk) : (range m.reference).Finite := by
  letI := disk.finiteFaces
  have all : (⋃ f, m.vertices f) = univ := eq_univ_of_forall fun v => mem_iUnion.mpr (disk.vertexUsed v)
  rw [← image_univ, ← all]
  exact (finite_iUnion fun f => show (m.vertices f).Finite by simp [vertices]).image _

theorem triangle_interior_nonempty (disk : m.IsTriangulatedDisk) (f : F) :
    (interior (m.triangle f)).Nonempty := by
  let a := m.reference (m.face f).1
  let b := m.reference (m.face f).2.1
  let c := m.reference (m.face f).2.2
  let q : Point ℝ := ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
  have area : 0 < orientation a b c := disk.oriented f
  have hab : orientation a b q = orientation a b c / 3 := by dsimp [orientation, q]; ring
  have hbc : orientation b c q = orientation a b c / 3 := by dsimp [orientation, q]; ring
  have hca : orientation c a q = orientation a b c / 3 := by dsimp [orientation, q]; ring
  refine ⟨q, ?_⟩
  rw [m.triangle_eq_hull]
  exact strict_orientations_mem_interior area (hab ▸ div_pos area (by norm_num))
    (hbc ▸ div_pos area (by norm_num)) (hca ▸ div_pos area (by norm_num))

/-- A transverse horizontal slice through a face has an outermost point.
Avoiding the finitely many vertex heights puts that point off all vertices. -/
theorem exists_frontier_off_vertices (disk : m.IsTriangulatedDisk) :
    ∃ x ∈ frontier m.carrier, x ∉ range m.reference := by
  letI := disk.finiteFaces
  obtain ⟨e⟩ := disk.disk
  have base := (e.symm ⟨0, Metric.mem_closedBall_self (by norm_num)⟩).2
  obtain ⟨f, _⟩ := mem_iUnion.mp base
  obtain ⟨q, hq⟩ := triangle_interior_nonempty disk f
  obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  let heights := Prod.snd '' range m.reference
  have heightFinite : heights.Finite := (reference_range_finite disk).image _
  have heightInfinite : (Ioo (q.2 - ε) (q.2 + ε)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨h, ⟨⟨hlo, hhi⟩, isolated⟩⟩ := (heightInfinite.sdiff heightFinite).nonempty
  let slice := m.carrier ∩ Prod.snd ⁻¹' {h}
  have slicePoint : (q.1, h) ∈ slice := by
    refine ⟨subset_iUnion m.triangle f (ball ?_), rfl⟩
    rw [Metric.mem_ball, dist_prod_same_left, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have compact : IsCompact m.carrier := isCompact_iUnion m.triangle_compact
  have sliceCompact : IsCompact slice := compact.inter_right (isClosed_singleton.preimage continuous_snd)
  obtain ⟨x, hx, maximal⟩ := sliceCompact.exists_isMaxOn ⟨_, slicePoint⟩ continuous_fst.continuousOn
  refine ⟨x, ⟨subset_closure hx.1, ?_⟩, ?_⟩
  · intro interior
    obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp interior)
    let y : Point ℝ := (x.1 + r / 2, x.2)
    have near : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_prod_same_right, Real.dist_eq]
      rw [show x.1 + r / 2 - x.1 = r / 2 by ring, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have le := maximal (show y ∈ slice from ⟨inside near, hx.2⟩)
    change x.1 + r / 2 ≤ x.1 at le
    linarith
  · intro vertex
    exact isolated ⟨x, vertex, hx.2⟩

end Max.MovingPlanar.PlanarMesh
