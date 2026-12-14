import Max.Arithmetic.FiniteDimensionalConvexHull
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Exposed contact laws for a signed Euler moment margin

A unit direction minimizing the support of a compact chart image determines
a point of its hull on the same supporting hyperplane. That point has a single
positive law on at most the ambient dimension many exposed outputs.
-/

namespace Max.BackwardEulerCoupled

open Set Metric
open scoped RealInnerProductSpace Topology

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The maximal height of a nonempty compact chart image in direction `ξ`. -/
def contactSupport (S : Set E) (ξ : E) : ℝ := sSup ((inner ℝ ξ) '' S)

theorem isGreatest_contactSupport {S : Set E} (compact : IsCompact S) (nonempty : S.Nonempty)
    (ξ : E) : IsGreatest ((inner ℝ ξ) '' S) (contactSupport S ξ) :=
  (compact.image (innerSL ℝ ξ).continuous).isGreatest_sSup (nonempty.image _)

/-- Every point of the hull satisfies an upper bound on the chart heights. -/
theorem inner_le_of_mem_contactHull {S : Set E} {ξ : E} {b : ℝ}
    (upper : ∀ z ∈ S, ⟪ξ, z⟫ ≤ b) {y : E} (hy : y ∈ convexHull ℝ S) : ⟪ξ, y⟫ ≤ b :=
  convexHull_min upper (convex_halfSpace_le (innerSL ℝ ξ).toLinearMap.isLinear b) hy

private theorem exists_projection_normal {K : Set E} (nonempty : K.Nonempty)
    (complete : IsComplete K) (convex : Convex ℝ K) {x : E} (outside : x ∉ K) :
    ∃ y ∈ K, ∃ ν : E, ‖ν‖ = 1 ∧ (∀ z ∈ K, ⟪ν, z⟫ ≤ ⟪ν, y⟫) ∧
      ⟪ν, x - y⟫ = ‖x - y‖ := by
  obtain ⟨y, hy, closest⟩ := exists_norm_eq_iInf_of_complete_convex nonempty complete convex x
  have diff : x - y ≠ 0 := sub_ne_zero.mpr (fun eq => outside (eq ▸ hy))
  have unit := NormedSpace.norm_normalize diff
  refine ⟨y, hy, NormedSpace.normalize (x - y), unit, ?_, ?_⟩
  · intro z hz
    have h := (norm_eq_iInf_iff_real_inner_le_zero convex hy).mp closest z hz
    rw [← sub_nonpos, ← inner_sub_right, NormedSpace.normalize, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) h
  · rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr diff), one_mul]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

private theorem compact_contactHull {S : Set E} (compact : IsCompact S) (nonempty : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have image := (isCompact_convexHull_of_nonempty (compact.image e.continuous)
    (nonempty.image e)).image e.symm.continuous
  have mapHull := e.symm.toLinearEquiv.toLinearMap.image_convexHull (e '' S)
  change e.symm '' convexHull ℝ (e '' S) = convexHull ℝ (e.symm '' (e '' S)) at mapHull
  rw [mapHull, show e.symm '' (e '' S) = S from e.toEquiv.symm_image_image S] at image
  exact image

/-- A common lower bound on all unit supports puts the centered closed ball
of that radius in the hull. Projection of an exterior point supplies a strict
separating direction. -/
theorem closedBall_subset_contactHull {S : Set E} (compact : IsCompact S)
    (nonempty : S.Nonempty) {b : ℝ}
    (lower : ∀ ν : E, ‖ν‖ = 1 → b ≤ contactSupport S ν) :
    closedBall (0 : E) b ⊆ convexHull ℝ S := by
  intro x hx
  by_contra outside
  obtain ⟨y, hy, ν, unit, supports, gap⟩ := exists_projection_normal
    (nonempty.mono (subset_convexHull ℝ S))
    (compact_contactHull compact nonempty).isComplete (convex_convexHull ℝ S) outside
  obtain ⟨z, hz, eq⟩ := (isGreatest_contactSupport compact nonempty ν).1
  have lo := (lower ν unit).trans (eq ▸ supports z (subset_convexHull ℝ S hz))
  rw [inner_sub_right] at gap
  have hi : ⟪ν, x⟫ ≤ b := (real_inner_le_norm ν x).trans (by
    rw [unit, one_mul]; exact mem_closedBall_zero_iff.mp hx)
  have positive : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => outside (h ▸ hy)))
  linarith only [lo, hi, gap, positive]

/-- At an exterior support minimum the radial contact is a nearest point of
the convex hull, at distance `-b` from the origin. -/
theorem negative_contact_is_nearest {S : Set E} (compact : IsCompact S) (nonempty : S.Nonempty)
    {ξ : E} (unit : ‖ξ‖ = 1) {b : ℝ} (negative : b < 0)
    (upper : ∀ z ∈ S, ⟪ξ, z⟫ ≤ b) (lower : ∀ ν : E, ‖ν‖ = 1 → b ≤ contactSupport S ν) :
    b • ξ ∈ convexHull ℝ S ∧ ∀ z ∈ convexHull ℝ S, -b ≤ ‖z‖ := by
  have side {z : E} (hz : z ∈ convexHull ℝ S) := inner_le_of_mem_contactHull upper hz
  have normBound {z : E} (hz : z ∈ convexHull ℝ S) : -b ≤ ‖z‖ := by
    have h := (neg_le_of_abs_le (abs_real_inner_le_norm ξ z)).trans (side hz)
    rw [unit, one_mul] at h
    linarith
  refine ⟨?_, fun _ hz => normBound hz⟩
  have outside : (0 : E) ∉ convexHull ℝ S := by
    intro h
    exact negative.not_ge (by simpa using side h)
  obtain ⟨y, hy, ν, normalUnit, supports, gap⟩ := exists_projection_normal
    (nonempty.mono (subset_convexHull ℝ S))
    (compact_contactHull compact nonempty).isComplete (convex_convexHull ℝ S) outside
  obtain ⟨z, hz, eq⟩ := (isGreatest_contactSupport compact nonempty ν).1
  have lo := (lower ν normalUnit).trans (eq ▸ supports z (subset_convexHull ℝ S hz))
  simp only [zero_sub, inner_neg_right, norm_neg] at gap
  have distance : ‖y‖ = -b := le_antisymm (by linarith only [lo, gap]) (normBound hy)
  have contact : ⟪ξ, y⟫ = b := le_antisymm (side hy) (by
    simpa only [unit, one_mul, distance, neg_neg] using neg_le_of_abs_le (abs_real_inner_le_norm ξ y))
  have sqDist : ‖b • ξ - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, unit, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, contact, distance]
    ring
  have same : b • ξ = y := sub_eq_zero.mp (by simpa using sqDist)
  rwa [same]

/-- The radial contact belongs to the hull for either sign of its support
height. The closed-ball argument also gives the assertion at height zero. -/
theorem support_contact_mem_convexHull {S : Set E} (compact : IsCompact S)
    (nonempty : S.Nonempty) {ξ : E} (unit : ‖ξ‖ = 1)
    (minimum : IsMinOn (contactSupport S) (sphere 0 1) ξ) :
    contactSupport S ξ • ξ ∈ convexHull ℝ S := by
  have lower (ν : E) (hν : ‖ν‖ = 1) : contactSupport S ξ ≤ contactSupport S ν :=
    isMinOn_iff.mp minimum ν (mem_sphere_zero_iff_norm.mpr hν)
  by_cases positive : 0 ≤ contactSupport S ξ
  · apply closedBall_subset_contactHull compact nonempty lower
    rw [mem_closedBall_zero_iff, norm_smul, unit, mul_one, Real.norm_of_nonneg positive]
  · apply (negative_contact_is_nearest compact nonempty unit (lt_of_not_ge positive) _ lower).1
    intro z hz
    exact (isGreatest_contactSupport compact nonempty ξ).2 (mem_image_of_mem _ hz)

end FiniteDimensional

/-- A common law of positive masses on exposed points of a chart image. -/
structure ExposedContactLaw (S : Set E) (ξ : E) (b : ℝ) where
  size : ℕ
  size_le : size ≤ Module.finrank ℝ E
  point : Fin size → E
  weight : Fin size → ℝ
  mem (i) : point i ∈ S
  positive (i) : 0 < weight i
  total : ∑ i, weight i = 1
  mean : ∑ i, weight i • point i = b • ξ
  exposed (i) : ⟪ξ, point i⟫ = b

/-- Each positive-mass atom of any law attaining an exposed value is on the
supporting hyperplane, even if the atoms span a proper affine subspace. -/
theorem exposed_of_contact_mean {I : Type*} [Fintype I] {z : I → E} {w : I → ℝ}
    {ξ : E} {b : ℝ} (unit : ‖ξ‖ = 1) (upper : ∀ i, ⟪ξ, z i⟫ ≤ b)
    (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (mean : ∑ i, w i • z i = b • ξ)
    {i : I} (positive : 0 < w i) : ⟪ξ, z i⟫ = b := by
  have avg := congrArg (innerSL ℝ ξ) mean
  simp only [map_sum, map_smul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one, smul_eq_mul] at avg
  have sumGap : ∑ j, w j * (b - ⟪ξ, z j⟫) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul, avg, sub_self]
  have gap := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (nonneg j) (sub_nonneg.mpr (upper j)))).mp sumGap i (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp gap).resolve_left positive.ne')).symm

/-- Carathéodory reduction on an exposed hyperplane saves one atom from the
ordinary ambient bound. -/
theorem exists_exposedContactLaw [FiniteDimensional ℝ E] {S : Set E}
    (compact : IsCompact S) (nonempty : S.Nonempty)
    {ξ : E} (unit : ‖ξ‖ = 1) (minimum : IsMinOn (contactSupport S) (sphere 0 1) ξ) :
    Nonempty (ExposedContactLaw S ξ (contactSupport S ξ)) := by
  classical
  obtain ⟨I, _, z, w, supported, independent, positive, total, mean⟩ :=
    eq_pos_convex_span_of_mem_convexHull (support_contact_mem_convexHull compact nonempty unit minimum)
  have upper (i : I) := (isGreatest_contactSupport compact nonempty ξ).2
    (mem_image_of_mem _ (supported (mem_range_self i)))
  have exposed (i : I) := exposed_of_contact_mean unit upper (fun j => (positive j).le)
    total mean (positive i)
  let L := (innerSL ℝ ξ).toLinearMap
  have span_le : vectorSpan ℝ (range z) ≤ L.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change ⟪ξ, z i - z j⟫ = 0
    rw [inner_sub_right, exposed, exposed, sub_self]
  have proper : L.ker ≠ ⊤ := by
    intro full
    have self : ξ ∈ L.ker := full ▸ Submodule.mem_top
    change ⟪ξ, ξ⟫ = 0 at self
    simp [unit] at self
  have card := independent.card_le_finrank_succ.trans
    (Nat.succ_le_of_lt ((Submodule.finrank_mono span_le).trans_lt (Submodule.finrank_lt proper)))
  let e := (Fintype.equivFin I).symm
  exact ⟨⟨_, card, z ∘ e, w ∘ e, fun i => supported (mem_range_self _), fun i => positive _,
    (e.sum_comp w).trans total, (e.sum_comp (fun i => w i • z i)).trans mean, fun i => exposed _⟩⟩

/-- In positive dimension a minimizing normal and its exposed law exist for
every nonempty compact chart image. -/
theorem exists_minimizing_exposedContactLaw [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (compact : IsCompact S) (nonempty : S.Nonempty) :
    ∃ ξ : E, ‖ξ‖ = 1 ∧ IsMinOn (contactSupport S) (sphere 0 1) ξ ∧
      Nonempty (ExposedContactLaw S ξ (contactSupport S ξ)) := by
  have continuousSupport : Continuous (contactSupport S) :=
    compact.continuous_sSup (continuous_inner (𝕜 := ℝ))
  obtain ⟨ξ, unit, minimum⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) continuousSupport.continuousOn
  exact ⟨ξ, mem_sphere_zero_iff_norm.mp unit, minimum,
    exists_exposedContactLaw compact nonempty (mem_sphere_zero_iff_norm.mp unit) minimum⟩

/-- The optimized support on an exterior fiber is exactly the negative
Euclidean distance from the origin to the chart hull, and is attained. -/
theorem isLeast_contactSupport_eq_neg_infDist [FiniteDimensional ℝ E] {S : Set E}
    (compact : IsCompact S) (nonempty : S.Nonempty) (outside : (0 : E) ∉ convexHull ℝ S) :
    IsLeast (contactSupport S '' sphere 0 1) (-infDist (0 : E) (convexHull ℝ S)) := by
  letI : Nontrivial E := by
    obtain ⟨z, hz⟩ := nonempty
    exact ⟨⟨0, z, fun eq => outside (eq ▸ subset_convexHull ℝ S hz)⟩⟩
  obtain ⟨ξ, unit, minimum, _⟩ := exists_minimizing_exposedContactLaw compact nonempty
  have lower (ν : E) (hν : ‖ν‖ = 1) : contactSupport S ξ ≤ contactSupport S ν :=
    isMinOn_iff.mp minimum ν (mem_sphere_zero_iff_norm.mpr hν)
  have negative : contactSupport S ξ < 0 := lt_of_not_ge fun nonneg =>
    outside (closedBall_subset_contactHull compact nonempty lower (mem_closedBall_self nonneg))
  have upper (p : E) (hp : p ∈ S) := (isGreatest_contactSupport compact nonempty ξ).2
    (mem_image_of_mem _ hp)
  obtain ⟨contact, bound⟩ := negative_contact_is_nearest compact nonempty unit negative upper lower
  have distance : infDist (0 : E) (convexHull ℝ S) = -contactSupport S ξ := by
    apply le_antisymm
    · simpa [norm_smul, unit, abs_of_neg negative] using infDist_le_dist_of_mem (x := (0 : E)) contact
    · apply (le_infDist (nonempty.mono (subset_convexHull ℝ S))).mpr
      intro p hp
      simpa using bound p hp
  rw [distance, neg_neg]
  exact ⟨mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr unit),
    fun _ ⟨ν, hν, eq⟩ => eq ▸ isMinOn_iff.mp minimum ν hν⟩

/-- For a chart image the law's single list of outputs lifts to a single list
of schedule labels, using the same masses for every coordinate. -/
theorem ExposedContactLaw.exists_chart_nodes {Ω : Type*} {chart : Ω → E} {ξ : E} {b : ℝ}
    (law : ExposedContactLaw (range chart) ξ b) :
    ∃ node : Fin law.size → Ω, (∀ i, chart (node i) = law.point i) ∧
      (∑ i, law.weight i • chart (node i) = b • ξ) ∧ ∀ i, ⟪ξ, chart (node i)⟫ = b := by
  choose node eq using law.mem
  exact ⟨node, eq, by simpa only [eq] using law.mean, fun i => (eq i) ▸ law.exposed i⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A zero-sum variation of the masses on the exposed hyperplane contributes
zero in the normal direction. No uniqueness of the nodes or masses is needed. -/
theorem inner_mass_variation_eq_zero {I : Type*} [Fintype I] {ξ : E} {b : ℝ}
    {point : I → E} (exposed : ∀ i, ⟪ξ, point i⟫ = b) {velocity : I → ℝ}
    (conserved : ∑ i, velocity i = 0) : ⟪ξ, ∑ i, velocity i • point i⟫ = 0 := by
  rw [inner_sum]
  simp only [real_inner_smul_right, exposed, ← Finset.sum_mul, conserved, zero_mul]

/-- At a radial contact, local maximality of the normal coordinate annihilates
the full Fréchet derivative of the squared norm of a differentiable mean. -/
theorem normSq_hasFDerivAt_zero_of_exposed_mean {H : Y → E} {y : Y} {ξ : E} {b : ℝ}
    (smooth : DifferentiableAt ℝ H y) (mean : H y = b • ξ)
    (maximum : IsLocalMax (fun u => ⟪ξ, H u⟫) y) :
    HasFDerivAt (𝕜 := ℝ) (fun u => ‖H u‖ ^ 2) 0 y := by
  have normal := maximum.hasFDerivAt_eq_zero ((innerSL ℝ ξ).hasFDerivAt.comp y smooth.hasFDerivAt)
  have zero : 2 • (innerSL ℝ (H y)).comp (fderiv ℝ H y) = 0 := by
    ext v
    have hv := congrArg (fun L : Y →L[ℝ] ℝ => L v) normal
    change ⟪ξ, fderiv ℝ H y v⟫ = 0 at hv
    change (2 : ℕ) • ⟪H y, fderiv ℝ H y v⟫ = (0 : ℝ)
    rw [mean, real_inner_smul_left, hv, mul_zero, smul_zero]
  simpa only [zero] using smooth.hasFDerivAt.norm_sq

/-- On the relative interiors of the selected schedule faces, every node is a
local maximum of its normal height. Positive masses at the contact stay
positive under small differentiable variations. The squared mean is therefore
stationary in all mass and face coordinates at once. -/
theorem exposed_law_normSq_stationary {I : Type*} [Fintype I] {ξ : E} {b : ℝ} {y : Y}
    {w : I → Y → ℝ} {z : I → Y → E}
    (dw : ∀ i, DifferentiableAt ℝ (w i) y) (dz : ∀ i, DifferentiableAt ℝ (z i) y)
    (positive : ∀ i, 0 < w i y) (mass : ∀ᶠ u in 𝓝 y, ∑ i, w i u = 1)
    (exposed : ∀ i, ⟪ξ, z i y⟫ = b) (maximum : ∀ i, IsLocalMax (fun u => ⟪ξ, z i u⟫) y)
    (mean : ∑ i, w i y • z i y = b • ξ) :
    HasFDerivAt (𝕜 := ℝ) (fun u => ‖∑ i, w i u • z i u‖ ^ 2) 0 y := by
  have height (u : Y) : ⟪ξ, ∑ i, w i u • z i u⟫ = ∑ i, w i u * ⟪ξ, z i u⟫ := by
    simp only [inner_sum, real_inner_smul_right]
  apply normSq_hasFDerivAt_zero_of_exposed_mean
    (DifferentiableAt.fun_sum (fun i _ => (dw i).smul (dz i))) mean
  have atContact : ⟪ξ, ∑ i, w i y • z i y⟫ = b := by
    simp only [height, exposed, ← Finset.sum_mul, mass.self_of_nhds, one_mul]
  change ∀ᶠ u in 𝓝 y, ⟪ξ, ∑ i, w i u • z i u⟫ ≤ ⟪ξ, ∑ i, w i y • z i y⟫
  rw [atContact]
  have nearPositive := Filter.eventually_all.mpr fun i =>
    (dw i).continuousAt.eventually (lt_mem_nhds (positive i))
  have nearFace : ∀ᶠ u in 𝓝 y, ∀ i, ⟪ξ, z i u⟫ ≤ b :=
    Filter.eventually_all.mpr fun i => (maximum i).mono (fun u hu => (exposed i) ▸ hu)
  filter_upwards [mass, nearPositive, nearFace] with u hu hp hf
  calc
    _ = _ := height u
    _ ≤ ∑ i, w i u * b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i).le
    _ = b := by rw [← Finset.sum_mul, hu, one_mul]

/-- A differentiable variation of a contact law has stationary squared mean
when its masses sum to one locally and each node stays in the chart image
locally. These are exactly the allowed variations inside open face coordinates. -/
theorem ExposedContactLaw.normSq_stationary {S : Set E} {ξ : E} {b : ℝ}
    (law : ExposedContactLaw S ξ b) (upper : ∀ z ∈ S, ⟪ξ, z⟫ ≤ b) {y : Y}
    {w : Fin law.size → Y → ℝ} {z : Fin law.size → Y → E}
    (dw : ∀ i, DifferentiableAt ℝ (w i) y) (dz : ∀ i, DifferentiableAt ℝ (z i) y)
    (weightsAt : ∀ i, w i y = law.weight i) (pointsAt : ∀ i, z i y = law.point i)
    (mass : ∀ᶠ u in 𝓝 y, ∑ i, w i u = 1) (inside : ∀ i, ∀ᶠ u in 𝓝 y, z i u ∈ S) :
    HasFDerivAt (𝕜 := ℝ) (fun u => ‖∑ i, w i u • z i u‖ ^ 2) 0 y := by
  apply exposed_law_normSq_stationary dw dz (fun i => (weightsAt i) ▸ law.positive i) mass
    (fun i => (pointsAt i) ▸ law.exposed i) _ (by simpa only [weightsAt, pointsAt] using law.mean)
  intro i
  change ∀ᶠ u in 𝓝 y, ⟪ξ, z i u⟫ ≤ ⟪ξ, z i y⟫
  rw [pointsAt, law.exposed]
  exact (inside i).mono fun u hu => upper (z i u) hu

/-- When `s` is the independent step parameter and all free-coordinate
derivatives of `F` vanish, the derivative of the value pair `(F,s)` factors
through the scalar step coordinate. Its image is generated by `(a,1)`. -/
theorem contactValue_hasFDerivAt_rank_one {F : ℝ × Y → ℝ} {s : ℝ} {y : Y}
    (smooth : DifferentiableAt ℝ F (s, y))
    (stationary : HasFDerivAt (𝕜 := ℝ) (fun v => F (s, v)) 0 y) :
    ∃ a : ℝ, HasFDerivAt (fun p : ℝ × Y => (F p, p.1))
      ((ContinuousLinearMap.fst ℝ ℝ Y).smulRight (a, 1)) (s, y) := by
  let A := fderiv ℝ F (s, y)
  have slice := (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y (𝕜 := ℝ))
  have zero := (smooth.hasFDerivAt.comp y slice).unique stationary
  have vertical (v : Y) : A (0, v) = 0 :=
    congrArg (fun L : Y →L[ℝ] ℝ => L v) zero
  have split (p : ℝ × Y) : A p = p.1 * A (1, 0) := by
    have h : p.1 • ((1, 0) : ℝ × Y) + (0, p.2) = p := by ext <;> simp
    calc
      _ = A (p.1 • ((1, 0) : ℝ × Y) + (0, p.2)) := congrArg A h.symm
      _ = _ := by rw [map_add, map_smul, vertical, add_zero, smul_eq_mul]
  refine ⟨A (1, 0), ?_⟩
  have factors : (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (A (1, 0), (1 : ℝ)) =
      A.prod (ContinuousLinearMap.fst ℝ ℝ Y) := by
    apply ContinuousLinearMap.ext
    intro p
    exact Prod.ext (split p).symm (mul_one _)
  rw [factors]
  exact smooth.hasFDerivAt.prodMk (ContinuousLinearMap.fst ℝ ℝ Y).hasFDerivAt

/-- info: 'Max.BackwardEulerCoupled.support_contact_mem_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms support_contact_mem_convexHull

/-- info: 'Max.BackwardEulerCoupled.exists_minimizing_exposedContactLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_minimizing_exposedContactLaw

/-- info: 'Max.BackwardEulerCoupled.isLeast_contactSupport_eq_neg_infDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isLeast_contactSupport_eq_neg_infDist

/-- info: 'Max.BackwardEulerCoupled.ExposedContactLaw.exists_chart_nodes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExposedContactLaw.exists_chart_nodes

/-- info: 'Max.BackwardEulerCoupled.ExposedContactLaw.normSq_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExposedContactLaw.normSq_stationary

/-- info: 'Max.BackwardEulerCoupled.contactValue_hasFDerivAt_rank_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contactValue_hasFDerivAt_rank_one

end

end Max.BackwardEulerCoupled
