import Max.Remeshing.MovingPlanar
import JordanPick.JordanCurve
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.GaugeRescale

/-! Identify the ambient boundary of an embedded disk and separate the plane
along its continuous injective boundary trace. -/

namespace Max.MovingPlanar

open Bornology Function Metric Set
open scoped Topology

set_option autoImplicit false

private abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)
private abbrev EuclideanDisk := closedBall (0 : EuclideanPlane) 1
private abbrev EuclideanCircle := sphere (0 : EuclideanPlane) 1

/-- The two complementary components of a Jordan curve and their common frontier. -/
structure JordanSeparation {P : Type*} [TopologicalSpace P] [Bornology P] (J : Set P) where
  inside : Set P
  outside : Set P
  insideOpen : IsOpen inside
  outsideOpen : IsOpen outside
  insideConnected : IsConnected inside
  outsideConnected : IsConnected outside
  insideBounded : IsBounded inside
  outsideUnbounded : ¬ IsBounded outside
  disjoint : Disjoint inside outside
  union_eq : inside ∪ outside = Jᶜ
  frontier_inside : frontier inside = J
  frontier_outside : frontier outside = J

private theorem euclidean_jordan_separation (r : EuclideanCircle → EuclideanPlane)
    (continuous : Continuous r) (injective : Injective r) :
    Nonempty (JordanSeparation (range r)) := by
  let hbr := JordanCurve.Brouwer.brouwerFPT
  obtain ⟨a, ha, haBounded⟩ := JordanCurve.step_A_exists_bounded hbr continuous injective
  obtain ⟨b, hb, hbUnbounded⟩ := JordanCurve.exists_unbounded_component r continuous
  let B := connectedComponentIn (range r)ᶜ a
  let U := connectedComponentIn (range r)ᶜ b
  have distinct : B ≠ U := by
    intro equal
    apply hbUnbounded
    show IsBounded U
    rw [← equal]
    exact haBounded
  refine ⟨{
    inside := B
    outside := U
    insideOpen := JordanCurve.isOpen_component r continuous a
    outsideOpen := JordanCurve.isOpen_component r continuous b
    insideConnected := isConnected_connectedComponentIn_iff.mpr ha
    outsideConnected := isConnected_connectedComponentIn_iff.mpr hb
    insideBounded := haBounded
    outsideUnbounded := hbUnbounded
    disjoint := ?_
    union_eq := ?_
    frontier_inside := JordanCurve.component_boundary_eq hbr continuous injective ha
      ⟨b, hb, distinct.symm⟩
    frontier_outside := JordanCurve.component_boundary_eq hbr continuous injective hb
      ⟨a, ha, distinct⟩ }⟩
  · refine Set.disjoint_left.mpr ?_
    intro z hzB hzU
    exact distinct ((connectedComponentIn_eq hzB).trans (connectedComponentIn_eq hzU).symm)
  · refine Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _)) ?_
    intro x hx
    by_cases h : IsBounded (connectedComponentIn (range r)ᶜ x)
    · left
      change x ∈ connectedComponentIn (range r)ᶜ a
      rw [← JordanCurve.step_B_bounded_unique hbr continuous injective x hx a ha h haBounded]
      exact mem_connectedComponentIn hx
    · right
      change x ∈ connectedComponentIn (range r)ᶜ b
      rw [← JordanCurve.unbounded_component_unique r continuous h hbUnbounded]
      exact mem_connectedComponentIn hx

/-- An embedded closed disk is a retract of the plane by Tietze extension. If a
bounded component of its complement contained `x`, gluing the retraction into
that component and projecting radially away from `x` would give a fixed-point-free
self-map of a large closed ball. This adapts Maehara's arc non-separation
argument as formalized by Rado Kirov in `JordanCurve.arc_not_separates`
(JordanPick, Apache-2.0). -/
private theorem unbounded_component_compl_disk {K : Set EuclideanPlane}
    (e : EuclideanDisk ≃ₜ K) {x : EuclideanPlane} (hx : x ∈ Kᶜ) :
    ¬ IsBounded (connectedComponentIn Kᶜ x) := by
  classical
  intro bounded
  have compact : IsCompact K := isCompact_iff_compactSpace.mpr e.compactSpace
  letI : TietzeExtension.{0, 0} ↥EuclideanDisk :=
    Metric.instTietzeExtensionClosedBall ℝ _ one_pos
  letI : TietzeExtension.{0, 0} ↥K := TietzeExtension.of_homeo e.symm
  obtain ⟨retract, hretract⟩ :=
    ContinuousMap.exists_restrict_eq compact.isClosed (ContinuousMap.id ↥K)
  let C := connectedComponentIn Kᶜ x
  have hopen : IsOpen C := compact.isClosed.isOpen_compl.connectedComponentIn
  have front : frontier C ⊆ K := by
    intro y hy
    by_contra hyK
    have hyOpen : IsOpen (connectedComponentIn Kᶜ y) :=
      compact.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨z, hzY, hzC⟩ := (_root_.mem_closure_iff.mp (frontier_subset_closure hy)) _
      hyOpen (mem_connectedComponentIn hyK)
    have hyC : y ∈ C := by
      change y ∈ connectedComponentIn Kᶜ x
      rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hzY]
      exact mem_connectedComponentIn hyK
    exact hy.2 (by rwa [hopen.interior_eq])
  let q : EuclideanPlane → EuclideanPlane := C.piecewise (fun y => retract y) id
  have cq : Continuous q := by
    apply Continuous.piecewise _ (continuous_subtype_val.comp retract.continuous) continuous_id
    intro y hy
    exact congrArg (fun p : K => (p : EuclideanPlane))
      (DFunLike.congr_fun hretract ⟨y, front hy⟩)
  have qAvoids (y : EuclideanPlane) : q y ≠ x := by
    by_cases hy : y ∈ C
    · rw [show q y = (retract y : EuclideanPlane) from piecewise_eq_of_mem _ _ _ hy]
      intro h
      exact hx (h ▸ (retract y).2)
    · rw [show q y = y from piecewise_eq_of_notMem _ _ _ hy]
      rintro rfl
      exact hy (mem_connectedComponentIn hx)
  obtain ⟨R₀, hR₀⟩ := bounded.subset_closedBall x
  let R := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : C ⊆ ball x R := hR₀.trans (closedBall_subset_ball
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)))
  let diff (y : EuclideanPlane) := q y - x
  let direction (y : EuclideanPlane) := ‖diff y‖⁻¹ • diff y
  let f (y : EuclideanPlane) := x - R • direction y
  have diff_ne (y : EuclideanPlane) : diff y ≠ 0 := sub_ne_zero.mpr (qAvoids y)
  have cf : Continuous f := by
    have cd : Continuous diff := cq.sub continuous_const
    exact continuous_const.sub (continuous_const.smul
      ((cd.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (diff_ne y))).smul cd))
  have hfNorm (y : EuclideanPlane) : ‖f y - x‖ = R := by
    have equal : f y - x = -(R • direction y) := by dsimp [f]; abel
    have unit : ‖direction y‖ = 1 := norm_smul_inv_norm (diff_ne y)
    rw [equal, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR, unit, mul_one]
  let F : C(closedBall x R, closedBall x R) :=
    ⟨fun y => ⟨f y, mem_closedBall.mpr (by rw [dist_eq_norm, hfNorm])⟩,
      (cf.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨y, hy⟩ := JordanCurve.Brouwer.brouwerFPT (closedBall x R)
    (convex_closedBall x R) (isCompact_closedBall x R) ⟨x, mem_closedBall_self hR.le⟩ F
  have fixed : f y = (y : EuclideanPlane) := congrArg (fun p : closedBall x R =>
    (p : EuclideanPlane)) hy
  have hyNorm : ‖(y : EuclideanPlane) - x‖ = R := fixed ▸ hfNorm y
  have hyC : (y : EuclideanPlane) ∉ C := by
    intro h
    exact (mem_ball.mp (hC h)).ne (by rw [dist_eq_norm, hyNorm])
  have qy : q y = (y : EuclideanPlane) := piecewise_eq_of_notMem _ _ _ hyC
  have reflect : f y = x - ((y : EuclideanPlane) - x) := by
    dsimp [f, direction, diff]
    rw [qy, hyNorm, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have twice : (2 : ℝ) • ((y : EuclideanPlane) - x) = 0 := by
    calc
      _ = (y : EuclideanPlane) - (x - ((y : EuclideanPlane) - x)) := by
        rw [two_smul]; abel
      _ = 0 := by rw [← reflect, fixed, sub_self]
  have zero := (smul_eq_zero.mp twice).resolve_left (by norm_num)
  exact hR.ne' (by rw [← hyNorm, zero, norm_zero])

private def diskOfCircle (s : EuclideanCircle) : EuclideanDisk :=
  ⟨s, sphere_subset_closedBall s.2⟩

private def diskOfBall (b : ball (0 : EuclideanPlane) 1) : EuclideanDisk :=
  ⟨b, ball_subset_closedBall b.2⟩

private def euclideanBoundary {K : Set EuclideanPlane} (e : EuclideanDisk ≃ₜ K)
    (s : EuclideanCircle) : EuclideanPlane := e (diskOfCircle s)

private theorem continuous_euclideanBoundary {K : Set EuclideanPlane} (e : EuclideanDisk ≃ₜ K) :
    Continuous (euclideanBoundary e) :=
  continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))

private theorem injective_euclideanBoundary {K : Set EuclideanPlane} (e : EuclideanDisk ≃ₜ K) :
    Injective (euclideanBoundary e) := by
  intro s t h
  exact Subtype.ext (congrArg (fun p : EuclideanDisk => (p : EuclideanPlane))
    (e.injective (Subtype.ext h)))

private theorem range_euclideanInterior {K : Set EuclideanPlane} (e : EuclideanDisk ≃ₜ K) :
    range (fun v : ball (0 : EuclideanPlane) 1 => (e (diskOfBall v) : EuclideanPlane)) =
      K \ range (euclideanBoundary e) := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(e (diskOfBall v)).2, ?_⟩
    rintro ⟨s, hs⟩
    have same : diskOfCircle s = diskOfBall v := e.injective (Subtype.ext hs)
    have equal : (s : EuclideanPlane) = (v : EuclideanPlane) := congrArg Subtype.val same
    have hv := v.2
    rw [← equal, mem_ball, mem_sphere.mp s.2] at hv
    exact lt_irrefl _ hv
  · rintro ⟨hw, hNot⟩
    let d := e.symm ⟨w, hw⟩
    have hd : (d : EuclideanPlane) ∈ ball (0 : EuclideanPlane) 1 := by
      rw [← closedBall_sdiff_sphere]
      refine ⟨d.2, ?_⟩
      intro hs
      apply hNot
      refine ⟨⟨d, hs⟩, ?_⟩
      change (e (e.symm ⟨w, hw⟩) : EuclideanPlane) = w
      rw [e.apply_symm_apply]
    refine ⟨⟨d, hd⟩, ?_⟩
    change (e (e.symm ⟨w, hw⟩) : EuclideanPlane) = w
    rw [e.apply_symm_apply]

/-- The bounded complementary component of the intrinsic circle is the image of
the open disk. Its unbounded component therefore has the carrier as complement. -/
private theorem range_euclideanBoundary {K : Set EuclideanPlane} (e : EuclideanDisk ≃ₜ K) :
    range (euclideanBoundary e) = frontier K := by
  let J := range (euclideanBoundary e)
  obtain ⟨regions⟩ := euclidean_jordan_separation (euclideanBoundary e)
    (continuous_euclideanBoundary e) (injective_euclideanBoundary e)
  have traceSubset : J ⊆ K := by
    rintro _ ⟨s, rfl⟩
    exact (e (diskOfCircle s)).2
  have fill : regions.inside ⊆ K \ J := by
    intro x hx
    have hxJ : x ∈ Jᶜ := regions.union_eq ▸ Or.inl hx
    refine ⟨?_, hxJ⟩
    by_contra hxK
    have hsub : connectedComponentIn Kᶜ x ⊆ regions.inside ∪ regions.outside :=
      regions.union_eq.symm ▸ (connectedComponentIn_subset Kᶜ x).trans
        (compl_subset_compl.mpr traceSubset)
    have hin := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      regions.insideOpen regions.outsideOpen regions.disjoint hsub
      ⟨x, mem_connectedComponentIn hxK, hx⟩
    exact unbounded_component_compl_disk e hxK (regions.insideBounded.subset hin)
  have fillExact : K \ J = regions.inside := by
    have connected : IsPreconnected (K \ J) := by
      haveI : PreconnectedSpace (ball (0 : EuclideanPlane) 1) :=
        isPreconnected_iff_preconnectedSpace.mp ((convex_ball _ _).isPreconnected)
      have cont : Continuous (fun v : ball (0 : EuclideanPlane) 1 =>
          (e (diskOfBall v) : EuclideanPlane)) :=
        continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
      rw [show K \ J = _ from (range_euclideanInterior e).symm]
      exact isPreconnected_range cont
    have cover : K \ J ⊆ regions.inside ∪ regions.outside := by
      rw [regions.union_eq]
      exact fun _ h => h.2
    obtain ⟨x, hx⟩ := regions.insideConnected.nonempty
    exact Subset.antisymm (connected.subset_left_of_subset_union regions.insideOpen
      regions.outsideOpen regions.disjoint cover ⟨x, fill hx, hx⟩) fill
  have complement : Kᶜ = regions.outside := by
    ext x
    constructor
    · intro hx
      have hxJ := compl_subset_compl.mpr traceSubset hx
      rw [← regions.union_eq] at hxJ
      rcases hxJ with hxB | hxU
      · exact (hx (fill hxB).1).elim
      · exact hxU
    · intro hxU hxK
      have hxJ : x ∈ Jᶜ := regions.union_eq ▸ Or.inr hxU
      have hxB : x ∈ regions.inside := fillExact ▸ ⟨hxK, hxJ⟩
      exact Set.disjoint_left.mp regions.disjoint hxB hxU
  rw [← frontier_compl K, complement, regions.frontier_outside]

private noncomputable def coordinateLinearEquiv : Point ℝ ≃L[ℝ] EuclideanPlane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private theorem exists_disk_model :
    ∃ h : Point ℝ ≃ₜ EuclideanPlane,
      h '' closedBall (0 : Point ℝ) 1 = EuclideanDisk := by
  let e := coordinateLinearEquiv.toHomeomorph
  let D := closedBall (0 : Point ℝ) 1
  let S := e '' D
  have hconv : Convex ℝ S :=
    (convex_closedBall (0 : Point ℝ) 1).linear_image coordinateLinearEquiv.toLinearEquiv.toLinearMap
  have hcpt : IsCompact S := (isCompact_closedBall (0 : Point ℝ) 1).image e.continuous
  have hint : (interior S).Nonempty := by
    rw [← e.image_interior, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.mpr zero_lt_one).image _
  obtain ⟨h, _, hclosed, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hcpt.isBounded
  rw [hcpt.isClosed.closure_eq] at hclosed
  exact ⟨e.trans h, (image_image h e D).symm.trans hclosed⟩

/-- A homeomorphism with the closed product-norm disk makes the ambient frontier
of the carrier a circle. -/
theorem disk_frontier_homeomorph {K : Set (Point ℝ)}
    (disk : Nonempty (K ≃ₜ closedBall (0 : Point ℝ) 1)) :
    Nonempty ((sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ frontier K) := by
  obtain ⟨e⟩ := disk
  obtain ⟨model, hModel⟩ := exists_disk_model
  let normalize := (model.image (closedBall (0 : Point ℝ) 1)).trans (Homeomorph.setCongr hModel)
  let embedded : EuclideanDisk ≃ₜ (model '' K) :=
    normalize.symm.trans (e.symm.trans (model.image K))
  let circle := JordanCurve.jordanCurveHomeo (euclideanBoundary embedded)
    (continuous_euclideanBoundary embedded) (injective_euclideanBoundary embedded)
  exact ⟨circle.trans ((Homeomorph.setCongr ((range_euclideanBoundary embedded).trans
    (model.image_frontier K).symm)).trans (model.image (frontier K)).symm)⟩

/-- An injective continuous trace of the ambient frontier of a planar disk
separates the plane into a bounded inside and unbounded outside. -/
theorem jordanSeparation_of_disk {K : Set (Point ℝ)}
    (disk : Nonempty (K ≃ₜ closedBall (0 : Point ℝ) 1)) {g : Point ℝ → Point ℝ}
    (cont : ContinuousOn g K) (boundary : InjOn g (frontier K)) :
    Nonempty (JordanSeparation (g '' frontier K)) := by
  obtain ⟨e⟩ := disk
  obtain ⟨circle⟩ := disk_frontier_homeomorph ⟨e⟩
  have compact : IsCompact K := isCompact_iff_compactSpace.mpr e.symm.compactSpace
  have subset : frontier K ⊆ K := calc
    frontier K ⊆ closure K := frontier_subset_closure
    _ = K := compact.isClosed.closure_eq
  let H := coordinateLinearEquiv.toHomeomorph
  let r (s : EuclideanCircle) := H (g (circle s))
  have contFrontier : Continuous (fun x : frontier K => g x) :=
    continuousOn_iff_continuous_restrict.mp (cont.mono subset)
  obtain ⟨regions⟩ := euclidean_jordan_separation r
    (H.continuous.comp (contFrontier.comp circle.continuous)) (fun s t equal =>
      circle.injective (Subtype.ext (boundary (circle s).2 (circle t).2 (H.injective equal))))
  have trace : H.symm '' range r = g '' frontier K := by
    ext w
    constructor
    · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
      exact ⟨circle s, (circle s).2, by simp [r]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨r (circle.symm ⟨x, hx⟩), mem_range_self _, by simp [r]⟩
  refine ⟨{
    inside := H.symm '' regions.inside
    outside := H.symm '' regions.outside
    insideOpen := H.symm.isOpenMap _ regions.insideOpen
    outsideOpen := H.symm.isOpenMap _ regions.outsideOpen
    insideConnected := H.symm.isConnected_image.mpr regions.insideConnected
    outsideConnected := H.symm.isConnected_image.mpr regions.outsideConnected
    insideBounded := coordinateLinearEquiv.symm.toContinuousLinearMap.lipschitz.isBounded_image
      regions.insideBounded
    outsideUnbounded := ?_
    disjoint := (Set.disjoint_image_iff H.symm.injective).mpr regions.disjoint
    union_eq := ?_
    frontier_inside := by rw [← H.symm.image_frontier, regions.frontier_inside, trace]
    frontier_outside := by rw [← H.symm.image_frontier, regions.frontier_outside, trace] }⟩
  · intro bounded
    apply regions.outsideUnbounded
    have imageBounded : IsBounded (H '' (H.symm '' regions.outside)) :=
      coordinateLinearEquiv.toContinuousLinearMap.lipschitz.isBounded_image bounded
    simpa only [image_image, H.apply_symm_apply, image_id'] using imageBounded
  · rw [← image_union, regions.union_eq, H.symm.image_compl, trace]

end Max.MovingPlanar
