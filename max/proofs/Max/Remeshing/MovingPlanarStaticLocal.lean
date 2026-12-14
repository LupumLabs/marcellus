import Max.Remeshing.MovingPlanarStaticLocalCharts
import Max.Remeshing.MovingPlanarStaticLocalAngle

/-! Local preimages for an orientation-preserving affine triangulation.

A small circle about an interior source point meets only its incident closed faces. At each
direction, the center and two successive nearby points on the circle belong to a common face.
Its determinant makes their image directions turn strictly counterclockwise. Consequently every
target ray is met. Interpolating back along its source radius constructs an actual preimage
in a prescribed source neighborhood. In particular the argument applies around a shared edge
and around an interior vertex with a possibly multiply covered image link. -/

namespace Max.MovingPlanar.PlanarMesh

open Set Filter Topology

set_option autoImplicit false

variable {V F : Type*} {m : PlanarMesh V F} {g : Point ℝ → Point ℝ}

private noncomputable def sourceCircle (x : Point ℝ) (r t : ℝ) : Point ℝ :=
  (x.1 + r * Real.cos t, x.2 + r * Real.sin t)

private theorem continuous_sourceCircle (x : Point ℝ) (r : ℝ) : Continuous (sourceCircle x r) := by
  unfold sourceCircle
  fun_prop

private theorem sourceCircle_mem (x : Point ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    sourceCircle x r t ∈ Metric.closedBall x r := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  simp only [sourceCircle, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
  exact ⟨mul_le_of_le_one_right hr (abs_le.mpr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩),
    mul_le_of_le_one_right hr (abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩)⟩

private theorem sourceCircle_ne (x : Point ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sourceCircle x r t ≠ x := by
  intro heq
  have hc : r * Real.cos t = 0 := by simpa [sourceCircle] using congrArg Prod.fst heq
  have hs : r * Real.sin t = 0 := by simpa [sourceCircle] using congrArg Prod.snd heq
  have := Real.cos_sq_add_sin_sq t
  simp [(mul_eq_zero.mp hc).resolve_left hr.ne', (mul_eq_zero.mp hs).resolve_left hr.ne'] at this

private theorem sourceCircle_orientation (x : Point ℝ) (r s t : ℝ) :
    orientation x (sourceCircle x r s) (sourceCircle x r t) = r ^ 2 * Real.sin (t - s) := by
  dsimp [sourceCircle, orientation]
  rw [Real.sin_sub]
  ring

private theorem map_lineMap_on_face (aff : m.AffineOnFaces g)
    {f : F} {x p : Point ℝ} (hx : x ∈ m.triangle f) (hp : p ∈ m.triangle f)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    g (AffineMap.lineMap x p s) = AffineMap.lineMap (g x) (g p) s := by
  obtain ⟨L, agrees⟩ := aff f
  rw [agrees ((convex_convexHull ℝ _).lineMap_mem hx hp hs), L.apply_lineMap, agrees hx, agrees hp]

private theorem exists_incident_ball [Finite F] {x : Point ℝ} (hx : x ∈ interior m.carrier)
    {N : Set (Point ℝ)} (hN : N ∈ 𝓝 x) :
    ∃ r > 0, ∀ p ∈ Metric.closedBall x r,
      p ∈ N ∩ m.carrier ∧ ∀ f, p ∈ m.triangle f → x ∈ m.triangle f := by
  have near : {p | p ∈ N ∩ m.carrier ∧ ∀ f, p ∈ m.triangle f → x ∈ m.triangle f} ∈ 𝓝 x :=
    inter_mem (inter_mem hN (mem_interior_iff_mem_nhds.mp hx)) (eventually_incident m x)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp near
  exact ⟨δ / 2, half_pos hδ, fun _ hp => hball (Metric.closedBall_subset_ball (half_lt_self hδ) hp)⟩

/-- A nearby target has an actual preimage on a radius of an incident original face.
Both endpoints of the radius and its interpolation point belong to the prescribed source
neighborhood. The parameter may be zero when the target is the image of the center. -/
theorem radial_preimages_of_interior (disk : m.IsTriangulatedDisk) (aff : m.AffineOnFaces g)
    (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {x : Point ℝ} (hx : x ∈ interior m.carrier) {N : Set (Point ℝ)} (hN : N ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (g x), ∃ (f : F) (p : Point ℝ) (s : ℝ), x ∈ m.triangle f ∧ p ∈ m.triangle f ∧
      p ∈ N ∧ s ∈ Icc 0 1 ∧ AffineMap.lineMap x p s ∈ N ∧ g (AffineMap.lineMap x p s) = y := by
  letI : Finite F := disk.finiteFaces
  obtain ⟨r, hr, localFaces⟩ := exists_incident_ball hx hN
  let c := sourceCircle x r
  let z := fun t => Complex.equivRealProdCLM.symm (g (c t) - g x)
  have circle t := sourceCircle_mem x hr.le t
  have cover (t : ℝ) : c t ∈ m.carrier := (localFaces _ (circle t)).1.2
  have cont : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp
    ((aff.continuousOn.comp_continuous (continuous_sourceCircle x r) cover).sub continuous_const)
  have period : 0 < 2 * Real.pi := by positivity
  have closed : z (2 * Real.pi) = z 0 := by simp [z, c, sourceCircle]
  have nonzero (t : ℝ) : z t ≠ 0 := by
    intro eq
    have same : g (c t) = g x := sub_eq_zero.mp
      (Complex.equivRealProdCLM.symm.injective (by simpa only [map_zero] using eq))
    obtain ⟨f, hf⟩ := mem_iUnion.mp (cover t)
    exact sourceCircle_ne x hr t ((injOn_triangle disk aff pos f) hf ((localFaces _ (circle t)).2 f hf) same)
  have turns (t : ℝ) : ∀ᶠ s in 𝓝[>] t, 0 < directionCross (z t) (z s) := by
    have support : ∀ᶠ s in 𝓝 t, ∀ f, c s ∈ m.triangle f → c t ∈ m.triangle f :=
      (continuous_sourceCircle x r).continuousAt.eventually (eventually_incident m (c t))
    have after : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have soon : ∀ᶠ s in 𝓝[>] t, s < t + Real.pi :=
      (gt_mem_nhds (lt_add_of_pos_right t Real.pi_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [support.filter_mono nhdsWithin_le_nhds, after, soon] with s incident ha hb
    obtain ⟨f, hf⟩ := mem_iUnion.mp (cover s)
    obtain ⟨L, agrees, hL⟩ := positive_chart disk aff pos f
    change 0 < orientation (g x) (g (c t)) (g (c s))
    rw [agrees ((localFaces _ (circle s)).2 f hf), agrees (incident f hf), agrees hf,
      affine_det_orientation, sourceCircle_orientation]
    exact mul_pos hL (mul_pos (sq_pos_of_pos hr)
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha) (by linarith)))
  obtain ⟨u, hu, minNorm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr period.le)
    (cont.norm.continuousOn : ContinuousOn (fun t => ‖z t‖) (Icc 0 (2 * Real.pi)))
  have radius : 0 < ‖z u‖ := norm_pos_iff.mpr (nonzero u)
  have near : ∀ᶠ y in 𝓝 (g x), ‖Complex.equivRealProdCLM.symm (y - g x)‖ < ‖z u‖ := by
    apply (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.sub continuous_const)).norm.continuousAt.eventually_lt continuousAt_const
    simpa using radius
  filter_upwards [near] with y hy
  by_cases same : y = g x
  · obtain ⟨f, hf⟩ := mem_iUnion.mp (interior_subset hx)
    exact ⟨f, x, 0, hf, hf, mem_of_mem_nhds hN, ⟨le_rfl, zero_le_one⟩,
      by simpa using mem_of_mem_nhds hN, by simpa using same.symm⟩
  let w := Complex.equivRealProdCLM.symm (y - g x)
  have hw : w ≠ 0 := by
    intro eq
    exact same (sub_eq_zero.mp (Complex.equivRealProdCLM.symm.injective (by simpa only [map_zero] using eq)))
  obtain ⟨t, ht, a, ha, eq⟩ := closed_curve_reaches_ray period cont closed (fun s _ => nonzero s)
    (fun s _ => turns s) hw
  have normEq : ‖z t‖ = a * ‖w‖ := by rw [eq, norm_mul]; simp [abs_of_pos ha]
  have scale : 1 ≤ a := by
    have hb := isMinOn_iff.mp minNorm t ht
    change ‖w‖ < ‖z u‖ at hy
    by_contra! h
    linarith only [hb, hy, normEq, mul_lt_of_lt_one_left (norm_pos_iff.mpr hw) h]
  have hs : (1 / a) ∈ Icc 0 1 := ⟨by positivity, (div_le_one₀ ha).mpr scale⟩
  obtain ⟨f, hf⟩ := mem_iUnion.mp (cover t)
  have hxface := (localFaces _ (circle t)).2 f hf
  have coordinate : g (c t) - g x = a • (y - g x) := by
    apply Complex.equivRealProdCLM.symm.injective
    rw [map_smul]
    exact eq
  refine ⟨f, c t, 1 / a, hxface, hf, (localFaces _ (circle t)).1.1, hs, ?_, ?_⟩
  · exact (localFaces _ ((convex_closedBall x r).lineMap_mem (Metric.mem_closedBall_self hr.le) (circle t) hs)).1.1
  · rw [map_lineMap_on_face aff hxface hf hs, AffineMap.lineMap_apply_module', coordinate,
      smul_smul, one_div_mul_cancel ha.ne', one_smul, sub_add_cancel]

/-- The image of every neighborhood of an interior source point contains a target neighborhood. -/
theorem image_mem_nhds_of_interior (disk : m.IsTriangulatedDisk) (aff : m.AffineOnFaces g)
    (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {x : Point ℝ} (hx : x ∈ interior m.carrier) {N : Set (Point ℝ)} (hN : N ∈ 𝓝 x) :
    g '' (N ∩ m.carrier) ∈ 𝓝 (g x) := by
  filter_upwards [radial_preimages_of_interior disk aff pos hx hN] with y pre
  obtain ⟨f, p, s, hf, hp, _, hs, hN', eq⟩ := pre
  exact ⟨_, ⟨hN', mem_iUnion.mpr ⟨f, (convex_convexHull ℝ _).lineMap_mem hf hp hs⟩⟩, eq⟩

end Max.MovingPlanar.PlanarMesh
