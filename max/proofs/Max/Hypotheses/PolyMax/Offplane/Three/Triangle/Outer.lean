import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rim
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The triangle of three like charges: the outer set

Three sites s of space, not on one line. Write Ξ for the map to the disc of the copy of the
sites (`Disc.map`, `Disc.copy`). `Triangle.outer s` is the set of parameters with positive
weights at which |Ξ| > 1/3.

A parameter with positive weights is in the region, on its frontier or in the outer set
(`Triangle.inside_cases`), as |Ξ| is below, at or above 1/3. The outer set is open
(`Triangle.outer_open`), since Ξ is continuous on the open set of positive weights. Each
point x of the frontier is in the closure of the outer set (`Triangle.frontier_outer`):
otherwise |Ξ|² ≤ 1/9 = |Ξ x|² near x, so x is a local maximum of |Ξ|², whose derivative at x
is not zero because Ξ x ≠ 0.

The normalised charges are continuous at each parameter with positive weights
(`Triangle.normal_continuousAt`). At a point of the outer set their derivative is injective:
a vector a it kills has displacement δ with δ = −3Ξ conj δ (`Triangle.kernel_eq`), so
|δ| = 3|Ξ||δ| with 3|Ξ| > 1, hence δ = 0 and a = 0. By the inverse function theorem the
normalised charges are there the map of an open partial homeomorphism
(`Triangle.normal_local_outer`).

On the frontier the derivative kills a nonzero vector (`Triangle.kernel_exists`), so its
determinant is zero, and by the Sard lemma of Mathlib the image of the frontier, the caustic,
has measure zero (`Triangle.caustic_null`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Topology

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- The parameters with positive weights at which the map to the disc of the copy of the
sites has norm above 1/3. -/
def outer (s : Fin 3 → Space) : Set (ℝ × ℝ) :=
  {x | x ∈ Disc.inside ∧ 1 / 3 < ‖Disc.map (Disc.copy s) x‖}

/-- For sites not on one line, a parameter with positive weights is in the region, on its
frontier or in the outer set. -/
theorem inside_cases (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    x ∈ region s ∨ x ∈ frontier (region s) ∨ x ∈ outer s := by
  rcases lt_trichotomy ‖Disc.map (Disc.copy s) x‖ (1 / 3) with h | h | h
  · left
    rw [Disc.region_eq line]
    exact ⟨hx,h⟩
  · right
    left
    rw [Disc.region_frontier line]
    exact ⟨hx,h⟩
  · right
    right
    exact ⟨hx,h⟩

/-- For sites not on one line the outer set is open. -/
theorem outer_open (line : ¬Collinear ℝ (Set.range s)) : IsOpen (outer s) :=
  (Disc.continuousOn (Disc.area_copy line)).norm.isOpen_inter_preimage Disc.inside_open
    (isOpen_Ioi (a := (1 / 3 : ℝ)))

/-- For sites not on one line, each point of the frontier of the region is in the closure of
the outer set. -/
theorem frontier_outer (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ frontier (region s)) :
    x ∈ closure (outer s) := by
  rw [Disc.region_frontier line] at hx
  obtain ⟨hin,hn⟩ := hx
  by_contra h
  have nhd : (outer s)ᶜ ∈ 𝓝 x := by
    rw [← mem_interior_iff_mem_nhds,interior_compl]
    exact h
  have loc : IsLocalMax (fun y => ‖Disc.map (Disc.copy s) y‖ ^ 2) x := by
    filter_upwards [nhd,Disc.inside_open.mem_nhds hin] with y hy hyin
    have le : ‖Disc.map (Disc.copy s) y‖ ≤ 1 / 3 := not_lt.mp fun h' => hy ⟨hyin,h'⟩
    rw [hn]
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have ne : Disc.map (Disc.copy s) x ≠ 0 := by
    intro h0
    rw [h0,norm_zero] at hn
    norm_num at hn
  exact Disc.normSq_fderiv_ne (Disc.area_copy line) hin ne loc.fderiv_eq_zero

/-- For sites not on one line the normalised charges are continuous at each parameter with
positive weights. -/
theorem normal_continuousAt (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    ContinuousAt (normal s) x :=
  (normal_contDiffAt line hx).continuousAt

/-- For sites not on one line and a parameter of the outer set, the normalised charges are the
map of an open partial homeomorphism whose source holds the parameter. -/
theorem normal_local_outer (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ outer s) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ φ.source ∧
      (φ : ℝ × ℝ → ℝ × ℝ) = normal s := by
  have hd : HasStrictFDerivAt (normal s) (fderiv ℝ (normal s) x) x :=
    (normal_contDiffAt line hx.1).hasStrictFDerivAt (by norm_num)
  have ker : (fderiv ℝ (normal s) x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha => shift_eq_zero line ?_
    have k := congrArg norm (eq_neg_of_add_eq_zero_left ((kernel_eq line hx.1 a).mp ha))
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_conj] at k
    norm_num at k
    by_contra h0
    have := norm_pos_iff.mpr h0
    have h3 := hx.2
    nlinarith
  have surj := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))
  have hN : HasStrictFDerivAt (normal s)
      (ContinuousLinearEquiv.ofBijective (fderiv ℝ (normal s) x) ker surj :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  exact ⟨hN.toOpenPartialHomeomorph (normal s),hN.mem_toOpenPartialHomeomorph_source,
    hN.toOpenPartialHomeomorph_coe⟩

/-- For sites not on one line the image of the frontier of the region under the normalised
charges has measure zero. -/
theorem caustic_null (line : ¬Collinear ℝ (Set.range s)) :
    MeasureTheory.volume (normal s '' frontier (region s)) = 0 := by
  haveI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
    (f' := fun y => fderiv ℝ (normal s) y) (fun y hy => ?_) (fun y hy => ?_)
  · have hin : y ∈ Disc.inside := Disc.region_closure_inside line (frontier_subset_closure hy)
    exact ((normal_contDiffAt line hin).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  · obtain ⟨a,a0,ha⟩ := kernel_exists line hy
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun h => a0 ?_
    exact (LinearMap.ker_eq_bot'.mp h) a ha

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
