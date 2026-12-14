import Max.BackwardEuler.BackwardEulerPointwiseDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Perturbation and lifting of centered Euler moment charts -/

namespace Max.BackwardEulerCoupled

open Set Metric
open scoped NNReal

set_option autoImplicit false
noncomputable section

variable {Ω E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Moving every centered atom in one coordinate space by at most `ε` costs at
most `ε` in radius. Closedness of the new hull includes its boundary. -/
theorem closedBall_subset_chartHull_of_perturbation {old new : Ω → E} {r ε : ℝ}
    (hr : 0 < r) (seed : closedBall (0 : E) r ⊆ convexHull ℝ (range old))
    (near : ∀ s, ‖old s - new s‖ ≤ ε) (closed : IsClosed (convexHull ℝ (range new))) :
    closedBall (0 : E) (r - ε) ⊆ convexHull ℝ (range new) := by
  intro z hz
  by_contra missing
  obtain ⟨f, c, below, above⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) closed missing
  have eval (v : E) : f v ≤ ‖f‖ * ‖v‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.le_opNorm v)
  have half : convexHull ℝ (range old) ⊆ {v | f v ≤ c + ‖f‖ * ε} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro _ ⟨s, rfl⟩
    have move := (eval (old s - new s)).trans (mul_le_mul_of_nonneg_left (near s) (norm_nonneg f))
    rw [map_sub] at move
    exact show f (old s) ≤ c + ‖f‖ * ε by
      linarith only [move, below _ (subset_convexHull ℝ _ ⟨s, rfl⟩)]
  have bound (v : E) (hv : ‖v‖ ≤ r) : f v ≤ c + ‖f‖ * ε :=
    half (seed (mem_closedBall_zero_iff.mpr hv))
  have side (v : E) (hv : ‖v‖ = 1) : f v ≤ (c + ‖f‖ * ε) / r := by
    have h := bound (r • v) (by simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one,
      le_refl])
    rwa [map_smul, smul_eq_mul, mul_comm, ← le_div_iff₀ hr] at h
  have h0 : 0 ≤ c + ‖f‖ * ε := by simpa only [map_zero] using bound 0 (by simpa using hr.le)
  have op : ‖f‖ ≤ (c + ‖f‖ * ε) / r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg h0 hr.le)
    intro v hv
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using neg_le_neg (side (-v) (by simpa using hv)), side v hv⟩
  nlinarith only [above, eval z, (le_div_iff₀ hr).mp op,
    mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg f)]

/-- Finite pilot tables supply the closedness premise for the perturbed hull. -/
theorem closedBall_subset_finite_chartHull [Finite Ω] {old new : Ω → E} {r ε : ℝ}
    (hr : 0 < r) (seed : closedBall (0 : E) r ⊆ convexHull ℝ (range old))
    (near : ∀ s, ‖old s - new s‖ ≤ ε) :
    closedBall (0 : E) (r - ε) ⊆ convexHull ℝ (range new) :=
  closedBall_subset_chartHull_of_perturbation hr seed near ((finite_range new).isClosed_convexHull ℝ)

/-- A positive normalized seed identifies the affine span of the raw hull
with the range of the lifting map. -/
theorem chartHull_affineSpan_eq_range (L : E →ₗ[ℝ] F) {chart : Ω → E} {r : ℝ}
    (hr : 0 < r) (seed : closedBall (0 : E) r ⊆ convexHull ℝ (range chart)) :
    affineSpan ℝ (convexHull ℝ (range fun s => L (chart s))) = L.range.toAffineSubspace := by
  have full : affineSpan ℝ (range chart) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨0,
      (isOpen_ball.subset_interior_iff.mpr (ball_subset_closedBall.trans seed)) (mem_ball_self hr)⟩
  have image : range (fun s => L (chart s)) = L.toAffineMap '' range chart := by
    simpa only [Function.comp_def, LinearMap.coe_toAffineMap] using range_comp L.toAffineMap chart
  rw [affineSpan_convexHull, image, ← AffineSubspace.map_span, full]
  ext y
  change y ∈ L.toAffineMap '' univ ↔ y ∈ range L
  rw [image_univ]
  rfl

/-- A bounded right inverse on the actual range transports a normalized ball
of radius `r` to a relative ball of radius `r / U`. -/
theorem relative_closedBall_subset_chart_image (L : E →ₗ[ℝ] F) (J : L.range →L[ℝ] E)
    (right : Function.RightInverse J L.rangeRestrict) {chart : Ω → E} {r U : ℝ}
    (hU : 0 < U) (bound : ‖J‖ ≤ U) (seed : closedBall (0 : E) r ⊆ convexHull ℝ (range chart)) :
    closedBall (0 : L.range) (r / U) ⊆
      Subtype.val ⁻¹' convexHull ℝ (range fun s => L (chart s)) := by
  intro y hy
  have small : ‖J y‖ ≤ r := calc
    _ ≤ ‖J‖ * ‖y‖ := J.le_opNorm y
    _ ≤ ‖y‖ * U := (mul_le_mul_of_nonneg_right bound (norm_nonneg y)).trans_eq (mul_comm _ _)
    _ ≤ r := (le_div_iff₀ hU).mp (mem_closedBall_zero_iff.mp hy)
  have image := mem_image_of_mem L (seed (mem_closedBall_zero_iff.mpr small))
  rw [L.image_convexHull, ← range_comp] at image
  change (y : F) ∈ convexHull ℝ (range fun s => L (chart s))
  simpa only [Function.comp_def, show L (J y) = (y : F) from congrArg Subtype.val (right y)] using
    image

variable {ι : Type*}

/-- A finite law with zero mean in the chart lifts to all physical rows through
an exact pointwise factorization, even when the lifting map loses rank. -/
theorem rowResidual_of_chart_mean {K : Type*} [Fintype K] (L : E →ₗ[ℝ] (ι → ℝ))
    (chart : Ω → E) (raw : Ω → ι → ℝ) (factor : ∀ s, L (chart s) = raw s)
    (s : K → Ω) (w : K → ℝ) (mean : ∑ k, w k • chart (s k) = 0) :
    ∀ j, ∑ k, w k * raw (s k) j = 0 := by
  have image := congrArg L mean
  rw [map_sum, map_zero] at image
  simp only [map_smul, factor] at image
  intro j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun image j

/-- An injective lift also recovers the normalized equations from all raw rows. -/
theorem chart_mean_eq_zero_iff_rows_of_injective {K : Type*} [Fintype K]
    (L : E →ₗ[ℝ] (ι → ℝ)) (hL : Function.Injective L) (chart : Ω → E) (raw : Ω → ι → ℝ)
    (factor : ∀ s, L (chart s) = raw s) (s : K → Ω) (w : K → ℝ) :
    (∑ k, w k • chart (s k)) = 0 ↔ ∀ j, ∑ k, w k * raw (s k) j = 0 := by
  refine ⟨rowResidual_of_chart_mean L chart raw factor s w, fun rows => hL ?_⟩
  ext j
  simpa only [map_sum, map_smul, map_zero, factor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] using rows j

variable [Fintype ι] [DecidableEq ι]

/-- Zero in the normalized hull of admissible base pairs gives a finite law
on those same schedules and hence a pointwise Euler endpoint at the deadline. -/
theorem eulerPair_mem_pointwiseTimeHull_of_chartHull {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ) {β : ℝ} (hβ : 0 < β)
    (eu : ∀ i, A.toEuclideanLin (U i) = (β * (a i : ℝ)) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (β * (b j : ℝ)) • V j)
    (h : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι) {q : ℝ} (hq : 0 < q)
    (node : Ω → coupledBaseDomain q) (chart : Ω → E) (L : E →ₗ[ℝ] (ι → ℝ))
    (factor : ∀ s, L (chart s) = stateRowResidual U V a b β h x (node s).val.1 (node s).val.2)
    (feasible : (0 : E) ∈ convexHull ℝ (range chart)) :
    eulerPair A B h x ∈ pointwiseTimeHull A B x (-Real.log q / β) := by
  obtain ⟨K, inst, w, y, hw, mass, hy, mean⟩ := mem_convexHull_iff_exists_fintype.mp feasible
  choose s hs using hy
  have admissible (k : K) := (node (s k)).property
  have positive (k : K) : 0 < (node (s k)).val.1 * (node (s k)).val.2 :=
    hq.trans_le (admissible k).2.2
  refine eulerPair_mem_pointwiseTimeHull_of_rowResidual hA hB U V a b hβ eu ev h x w
    (fun k => (node (s k)).val.1) (fun k => (node (s k)).val.2) ?_ ?_ hw mass hq
    (fun k _ => (admissible k).2.2) (rowResidual_of_chart_mean L chart _ factor s w ?_)
  · intro k
    exact ⟨pos_of_mul_pos_left (positive k) (admissible k).2.1.1, (admissible k).1.2⟩
  · intro k
    exact ⟨pos_of_mul_pos_right (positive k) (admissible k).1.1, (admissible k).2.1.2⟩
  · simpa only [hs] using mean

/-- info: 'Max.BackwardEulerCoupled.closedBall_subset_chartHull_of_perturbation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedBall_subset_chartHull_of_perturbation

/-- info: 'Max.BackwardEulerCoupled.relative_closedBall_subset_chart_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relative_closedBall_subset_chart_image

/-- info: 'Max.BackwardEulerCoupled.eulerPair_mem_pointwiseTimeHull_of_chartHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPair_mem_pointwiseTimeHull_of_chartHull

end

end Max.BackwardEulerCoupled
