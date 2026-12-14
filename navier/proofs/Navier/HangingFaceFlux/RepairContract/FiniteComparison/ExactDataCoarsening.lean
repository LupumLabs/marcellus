import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! Exact-data coarsening on an admitted space with its physical inner product.

The finite-element application supplies the old subspace and a linear data map on
admitted fields. Data equality must encode each old-leaf divergence polynomial and
the complete signed outer-normal polynomial on each overlap segment. An old lift
must realize every admitted datum, including the internal trace equations defining the
old subspace. The projection argument starts from that lift or from fiber nonemptiness.
-/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening

noncomputable section

section LeastChange

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup D] [Module ℝ D]

/-- An old representative for every admitted data value, chosen linearly. -/
structure DataLift (W : Submodule ℝ V) (data : V →ₗ[ℝ] D) where
  toLinearMap : V →ₗ[ℝ] W
  preserves : ∀ w, data (toLinearMap w : V) = data w

/-- Fiber nonemptiness is enough to choose a linear lift over `ℝ`. Surjectivity is
needed onto the image of the admitted data only, allowing redundant data rows. -/
theorem nonempty_dataLift_iff (W : Submodule ℝ V) (data : V →ₗ[ℝ] D) :
    Nonempty (DataLift W data) ↔ ∀ w : V, ∃ s : W, data (s : V) = data w := by
  refine ⟨fun ⟨lift⟩ w => ⟨lift.toLinearMap w, lift.preserves w⟩, ?_⟩
  intro hexists
  let oldData := data.comp W.subtype
  let admittedData := data.codRestrict (LinearMap.range oldData) fun w => by
    obtain ⟨s, hs⟩ := hexists w
    exact ⟨s, hs⟩
  obtain ⟨lift, hlift⟩ := oldData.surjective_rangeRestrict.surjective_linearMapComp_left admittedData
  exact ⟨⟨lift, fun w => congrArg Subtype.val (LinearMap.congr_fun hlift w)⟩⟩

/-- The directions of an exact-data old fiber. -/
def oldDirections (W : Submodule ℝ V) (data : V →ₗ[ℝ] D) : Submodule ℝ V :=
  W ⊓ LinearMap.ker data

variable {W : Submodule ℝ V} {data : V →ₗ[ℝ] D}

theorem sub_mem_oldDirections_iff (lift : DataLift W data) (w : V) (s : W) :
    (s : V) - (lift.toLinearMap w : V) ∈ oldDirections W data ↔ data (s : V) = data w := by
  change (s : V) - (lift.toLinearMap w : V) ∈ W ∧
    (s : V) - (lift.toLinearMap w : V) ∈ LinearMap.ker data ↔ data (s : V) = data w
  rw [and_iff_right (W.sub_mem s.property (lift.toLinearMap w).property), LinearMap.mem_ker,
    map_sub, lift.preserves, sub_eq_zero]

variable [(oldDirections W data).HasOrthogonalProjection]

/-- The old lift plus the orthogonal projection of the remaining change onto the
old homogeneous data kernel. Finite-dimensional admitted spaces supply the projection. -/
def leastChange (lift : DataLift W data) : V →ₗ[ℝ] W :=
  let seed := W.subtype.comp lift.toLinearMap
  (seed + (oldDirections W data).starProjection.toLinearMap.comp (LinearMap.id - seed)).codRestrict W
    fun w => W.add_mem (lift.toLinearMap w).property
      ((oldDirections W data).starProjection_apply_mem _).1

theorem coe_leastChange (lift : DataLift W data) (w : V) :
    (leastChange lift w : V) = affineMinimizer (oldDirections W data) (lift.toLinearMap w : V) w :=
  rfl

@[simp] theorem leastChange_data (lift : DataLift W data) (w : V) :
    data (leastChange lift w : V) = data w := by
  apply (sub_mem_oldDirections_iff lift w (leastChange lift w)).mp
  rw [coe_leastChange]
  exact affineMinimizer_feasible _ _ _

@[simp] theorem leastChange_apply_old (lift : DataLift W data) (w : W) :
    leastChange lift (w : V) = w := by
  apply Subtype.ext
  rw [coe_leastChange, affineMinimizer]
  rw [(oldDirections W data).starProjection_eq_self_iff.mpr
      ((sub_mem_oldDirections_iff lift (w : V) w).mpr rfl)]
  abel

/-- Coarsening is a retraction of the old inclusion as a linear map. -/
theorem leastChange_retraction (lift : DataLift W data) :
    (leastChange lift).comp W.subtype = LinearMap.id := by
  apply LinearMap.ext
  intro w
  exact leastChange_apply_old lift w

/-- The gap identity for every feasible old field, with no restriction on how it was chosen. -/
theorem leastChange_error_sq (lift : DataLift W data) {w : V} {s : W}
    (hs : data (s : V) = data w) :
    ‖w - (s : V)‖ ^ 2 = ‖w - (leastChange lift w : V)‖ ^ 2 +
      ‖(leastChange lift w : V) - (s : V)‖ ^ 2 := by
  rw [coe_leastChange]
  exact feasible_error_sq (oldDirections W data) ((sub_mem_oldDirections_iff lift w s).mpr hs)

theorem leastChange_le (lift : DataLift W data) {w : V} {s : W}
    (hs : data (s : V) = data w) :
    ‖w - (leastChange lift w : V)‖ ≤ ‖w - (s : V)‖ := by
  rw [coe_leastChange]
  exact minimumError_le (oldDirections W data) ((sub_mem_oldDirections_iff lift w s).mpr hs)

/-- An old field matching the minimum cost must equal the selected field. -/
theorem leastChange_eq_of_cost_le (lift : DataLift W data) {w : V} {s : W}
    (hs : data (s : V) = data w)
    (hcost : ‖w - (s : V)‖ ≤ ‖w - (leastChange lift w : V)‖) : s = leastChange lift w := by
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcost
  rw [leastChange_error_sq lift hs] at hsq
  have hzero : ‖(leastChange lift w : V) - (s : V)‖ = 0 := by
    nlinarith only [hsq, sq_nonneg ‖(leastChange lift w : V) - (s : V)‖]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm


/-- The entire exact-data fiber has a unique norm minimizer. -/
theorem existsUnique_leastChange (lift : DataLift W data) (w : V) :
    ∃! s : W, data (s : V) = data w ∧ ∀ t : W, data (t : V) = data w →
      ‖w - (s : V)‖ ≤ ‖w - (t : V)‖ := by
  refine ⟨leastChange lift w, ⟨leastChange_data lift w, fun _ ht => leastChange_le lift ht⟩, ?_⟩
  intro s hs
  exact leastChange_eq_of_cost_le lift hs.1 (hs.2 _ (leastChange_data lift w))

/-- The chosen lift affects the representation of the proof, while the linear
least-change map is determined by the physical norm and the exact data. -/
theorem leastChange_lift_independent (lift lift' : DataLift W data) :
    leastChange lift = leastChange lift' := by
  apply LinearMap.ext
  intro w
  exact leastChange_eq_of_cost_le lift' (leastChange_data lift w)
    (leastChange_le lift (leastChange_data lift' w))

end LeastChange

section GradientAnchor

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Physical restriction to the parent and isometric extension by zero. The pairing
identity is with the same `L²` measure as both objectives. -/
structure ParentRestriction (E P : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] where
  restrict : E →ₗ[ℝ] P
  extend : P →ₗᵢ[ℝ] E
  inner_extend (x : E) (z : P) : inner ℝ x (extend z) = inner ℝ (restrict x) z

/-- A gradient with a weakly orthogonal residual attains the distance to the entire
gradient space. No closure or existence of a general Neumann projection is needed. -/
theorem gradientDistance_eq_norm_sub {G : Submodule ℝ P} {p g : P}
    (hg : g ∈ G) (horth : p - g ∈ Gᗮ) :
    Metric.infDist p (G : Set P) = ‖p - g‖ := by
  refine le_antisymm (by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hg) ?_
  apply (Metric.le_infDist ⟨g, hg⟩).2
  intro h hh
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    (p - g) (g - h) (Submodule.inner_left_of_mem_orthogonal (G.sub_mem hg hh) horth)
  rw [sub_add_sub_cancel] at hpy
  simp only [← pow_two] at hpy
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hpy]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Two weak gradients with the same exact parent data agree. Here `Z` comprises
the zero-divergence, zero-complete-normal directions and `G` the weak gradients. -/
theorem gradientAnchor_unique {G Z : Submodule ℝ P} (horth : Z ≤ Gᗮ)
    {g g' : P} (hg : g ∈ G) (hg' : g' ∈ G) (hzeroData : g - g' ∈ Z) : g = g' := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact Submodule.inner_right_of_mem_orthogonal (G.sub_mem hg hg') (horth hzeroData)

/-- The exact old replacement supplies a constant-one comparison on the ring.
The geometry supplies the weak-gradient realization of the curl-free parent,
zero divergence and complete parent normals for the difference, Green's
orthogonality to all weak gradients, and admissibility of the parent-only
replacement with unchanged retained neighbors. -/
theorem leastChange_le_gradientDistance {V D : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [AddCommGroup D] [Module ℝ D] {W : Submodule ℝ V}
    {data : V →ₗ[ℝ] D} [(oldDirections W data).HasOrthogonalProjection]
    (lift : DataLift W data) (embed : V →ₗᵢ[ℝ] E) (parent : ParentRestriction E P)
    {G Z : Submodule ℝ P} (horth : Z ≤ Gᗮ) {w : V} {g : P} (hg : g ∈ G)
    (hzeroData : parent.restrict (embed w) - g ∈ Z) {s : W} (hsData : data (s : V) = data w)
    (hsSupported : embed w - embed (s : V) = parent.extend (parent.restrict (embed w) - g)) :
    ‖w - (leastChange lift w : V)‖ ≤ Metric.infDist (parent.restrict (embed w)) (G : Set P) := by
  calc
    ‖w - (leastChange lift w : V)‖ ≤ ‖w - (s : V)‖ := leastChange_le lift hsData
    _ = ‖parent.restrict (embed w) - g‖ := by
      rw [← embed.norm_map (w - (s : V)), map_sub, hsSupported, parent.extend.norm_map]
    _ = Metric.infDist (parent.restrict (embed w)) (G : Set P) :=
      (gradientDistance_eq_norm_sub hg (horth hzeroData)).symm

/-- Stationarity for a common physical objective annihilates the zero-extended
parent variation. Its pairing equals the squared parent difference when both
the anchor and the parent restriction of the target are weak gradients. -/
theorem fresh_parent_eq_gradientAnchor (parent : ParentRestriction E P)
    (fresh : Submodule ℝ E) [fresh.HasOrthogonalProjection] {a q : E}
    {G Z : Submodule ℝ P} (horth : Z ≤ Gᗮ) {g : P} (hg : g ∈ G)
    (htarget : parent.restrict q ∈ G)
    (hzeroData : parent.restrict (affineMinimizer fresh a q) - g ∈ Z)
    (hlegal : parent.extend (parent.restrict (affineMinimizer fresh a q) - g) ∈ fresh) :
    parent.restrict (affineMinimizer fresh a q) = g := by
  let w := affineMinimizer fresh a q
  let e := parent.restrict w - g
  have he : e ∈ Gᗮ := horth hzeroData
  have hq : inner ℝ (parent.restrict q) e = 0 := Submodule.inner_right_of_mem_orthogonal htarget he
  have ha : inner ℝ g e = 0 := Submodule.inner_right_of_mem_orthogonal hg he
  have hres : q - w ∈ freshᗮ := by
    rw [affineMinimizer_residual]
    exact fresh.sub_starProjection_mem_orthogonal _
  have hstat := Submodule.inner_left_of_mem_orthogonal hlegal hres
  change inner ℝ (q - w) (parent.extend e) = 0 at hstat
  rw [inner_sub_left, parent.inner_extend, parent.inner_extend, hq, zero_sub, neg_eq_zero] at hstat
  have hself : inner ℝ e e = 0 := by
    change inner ℝ (parent.restrict w - g) e = 0
    rw [inner_sub_left, hstat, ha, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)

private theorem affineMinimizer_eq_of_mem_of_residual {U : Submodule ℝ E}
    [U.HasOrthogonalProjection] {a q w : E} (hw : w - a ∈ U) (hres : q - w ∈ Uᗮ) :
    affineMinimizer U a q = w := by
  unfold affineMinimizer
  have hr : q - a - (w - a) ∈ Uᗮ := by rwa [sub_sub_sub_cancel_right]
  rw [U.eq_starProjection_of_mem_orthogonal hw hr]
  abel

/-- Exact reuse on the common objective `‖q - field‖`. The old and fresh affine
sets share the old feasible anchor `a`, and the frozen directions are anchored
at the old minimizer. The old replacement equation proves that its supported
difference is a legal fresh variation. Fresh stationarity then makes the
replacement unnecessary, and all three minimizers and attained errors agree. -/
theorem exactReuse_of_gradientAnchor (parent : ParentRestriction E P)
    (old fresh frozen : Submodule ℝ E) [old.HasOrthogonalProjection]
    [fresh.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]
    (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh) {a q : E}
    {G Z : Submodule ℝ P} (horth : Z ≤ Gᗮ) {g : P} (hg : g ∈ G)
    (htarget : parent.restrict q ∈ G)
    (hzeroData : parent.restrict (affineMinimizer fresh a q) - g ∈ Z)
    (hreplacement : affineMinimizer fresh a q -
      parent.extend (parent.restrict (affineMinimizer fresh a q) - g) - a ∈ old) :
    let w := affineMinimizer fresh a q
    let tH := affineMinimizer old a q
    parent.restrict w = g ∧ w - a ∈ old ∧ tH = w ∧
      affineMinimizer frozen tH q = w ∧
      minimumError old a q = minimumError fresh a q ∧
      minimumError frozen tH q = minimumError fresh a q := by
  let w := affineMinimizer fresh a q
  let d := parent.extend (parent.restrict w - g)
  have hw := affineMinimizer_feasible fresh a q
  have hlegal : d ∈ fresh := by
    have h := fresh.sub_mem hw (hold hreplacement)
    have heq : w - a - (w - d - a) = d := by abel
    rwa [heq] at h
  have hparent := fresh_parent_eq_gradientAnchor parent fresh horth hg htarget hzeroData hlegal
  change parent.restrict w = g at hparent
  have hd : d = 0 := by simp only [d, hparent, sub_self, map_zero]
  have hwold : w - a ∈ old := by
    change w - d - a ∈ old at hreplacement
    simpa only [hd, sub_zero] using hreplacement
  have hres : q - w ∈ freshᗮ := by
    rw [affineMinimizer_residual]
    exact fresh.sub_starProjection_mem_orthogonal _
  have hH := affineMinimizer_eq_of_mem_of_residual hwold (Submodule.orthogonal_le hold hres)
  have hF : affineMinimizer frozen w q = w :=
    affineMinimizer_eq_of_mem_of_residual (by rw [sub_self]; exact frozen.zero_mem)
      (Submodule.orthogonal_le hfrozen hres)
  refine ⟨hparent, hwold, hH, ?_, ?_, ?_⟩
  · rw [hH, hF]
  · rw [minimumError, hH, minimumError]
  · rw [minimumError, hH, hF, minimumError]

end GradientAnchor

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
