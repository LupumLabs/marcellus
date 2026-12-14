import Max.Hypotheses.Electrostatics.ProfileExtrema
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Separation.Connected

/-! # Regular profile fibers are compact topological one-manifolds

Slice a submersion chart at the prescribed pair of values. Its second
coordinate takes values in the one-dimensional kernel of the derivative.
-/

namespace Max.Hypotheses.Electrostatics.ProfileCritical

open FourCaps Module

set_option autoImplicit false
noncomputable section

private theorem slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : OpenPartialHomeomorph X (Y × Z)) (y : Y) {S : Set X}
    (eq : ∀ x, x ∈ S ↔ (e x).1 = y) (p : S) (hp : p.val ∈ e.source) :
    ∃ chart : OpenPartialHomeomorph S Z, p ∈ chart.source := by
  classical
  let inv (z : Z) : S := if h : e.symm (y, z) ∈ S then ⟨_, h⟩ else p
  have back {z : Z} (hz : (y, z) ∈ e.target) : (inv z).val = e.symm (y, z) := by
    have mem := (eq (e.symm (y, z))).mpr (by rw [e.right_inv hz])
    simp [inv, mem]
  have pair (x : S) : (y, (e x.val).2) = e x.val := Prod.ext ((eq _).mp x.property).symm rfl
  refine ⟨{
    toFun x := (e x.val).2
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := (fun z => (y, z)) ⁻¹' e.target
    map_source' := fun x hx => show (y, (e x.val).2) ∈ e.target by
      rw [pair]; exact e.map_source hx
    map_target' := fun z hz => show (inv z).val ∈ e.source by rw [back hz]; exact e.map_target hz
    left_inv' := fun x hx => Subtype.ext (by
      rw [back (by rw [pair]; exact e.map_source hx), pair, e.left_inv hx])
    right_inv' := fun z hz => by rw [back hz, e.right_inv hz]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (by fun_prop)
    continuousOn_toFun := (e.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ h => h)).snd
    continuousOn_invFun := ?_ }, hp⟩
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  exact (e.symm.continuousOn.comp (show Continuous (fun z => (y, z)) by fun_prop).continuousOn
    (fun _ h => h)).congr (fun _ h => back h)

variable {b : Fin 3 → Point} {A : Fin 3 → ℝ} {t : ℝ}

private theorem chart_at (hu : ∀ i, ‖b i‖ < 1)
    (p : {x : Point // x ∈ Metric.sphere 0 1 ∧ profile b A x = t})
    (reg : ¬ Critical b A p.val) :
    ∃ chart : OpenPartialHomeomorph {x : Point // x ∈ Metric.sphere 0 1 ∧ profile b A x = t} ℝ,
      p ∈ chart.source := by
  have hp : ‖p.val‖ = 1 := by simpa using p.property.1
  let f (x : Point) := (‖x‖ ^ 2, profile b A x)
  let D := ((2 : ℝ) • innerSL ℝ p.val).prod (innerSL ℝ (gradient b A p.val))
  have hd : HasStrictFDerivAt f D p.val := by
    simpa only [D, f, two_smul] using
      (hasStrictFDerivAt_norm_sq p.val).prodMk (derivative hu hp A)
  have full : LinearMap.range D.toLinearMap = ⊤ := by
    obtain ⟨v, hv, hn⟩ := tangent hu hp reg
    rw [(derivative hu hp A).hasFDerivAt.fderiv] at hn
    let L := innerSL ℝ (gradient b A p.val)
    change L v ≠ 0 at hn
    apply LinearMap.range_eq_top.mpr
    rintro ⟨u, w⟩
    refine ⟨(u/2) • p.val + ((w - u/2 * L p.val) / L v) • v, ?_⟩
    apply Prod.ext
    · change 2 * inner ℝ p.val _ = u
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hv,
        real_inner_self_eq_norm_sq, hp]
      ring
    · change L _ = w
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hn]
      ring
  have dim : finrank ℝ (LinearMap.ker D.toLinearMap) = finrank ℝ ℝ := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [full, finrank_top] at h
    simp [Point] at h ⊢
    omega
  let e := hd.implicitToOpenPartialHomeomorph f D full
  have eq (x : Point) : (x ∈ Metric.sphere 0 1 ∧ profile b A x = t) ↔ (e x).1 = (1, t) := by
    change _ ↔ f x = _
    rw [Prod.ext_iff]
    simp only [f, Metric.mem_sphere, dist_zero_right]
    exact and_congr_left' (by simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg x) zero_le_one).symm)
  obtain ⟨c, h⟩ := slice e (1, t) (S := {x | x ∈ Metric.sphere 0 1 ∧ profile b A x = t})
    eq p (hd.mem_implicitToOpenPartialHomeomorph_source full)
  exact ⟨c.trans (ContinuousLinearEquiv.ofFinrankEq dim).toHomeomorph.toOpenPartialHomeomorph,
    h, Set.mem_univ _⟩

/-- A regular level is locally a line. Compactness then makes the component
count finite, and each component contains an open real interval in a chart. -/
theorem regular_fiber (hu : ∀ i, ‖b i‖ < 1)
    (reg : ∀ x ∈ Metric.sphere (0 : Point) 1, profile b A x = t → ¬ Critical b A x) :
    let S := {x : Point | x ∈ Metric.sphere 0 1 ∧ profile b A x = t}
    CompactSpace S ∧ Nonempty (ChartedSpace ℝ S) ∧ Finite (ConnectedComponents S) ∧
      ∀ x : S, ¬ (connectedComponent x).Countable := by
  intro S
  haveI compact : CompactSpace S := by
    let U := Metric.sphere (0 : Point) 1
    haveI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hs : IsClosed {x : U | profile b A x = t} :=
      isClosed_eq (continuousOn_iff_continuous_restrict.mp (continuous hu A)) continuous_const
    apply isCompact_iff_compactSpace.mp
    convert! hs.isCompact.image continuous_subtype_val using 1
    ext x
    simp [S, U, and_comm]
  choose c hc using fun p : S => chart_at hu p (reg p p.property.1 p.property.2)
  letI charts : ChartedSpace ℝ S := ⟨Set.range c, c, hc, Set.mem_range_self⟩
  haveI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℝ S
  refine ⟨compact, ⟨charts⟩, inferInstance, ?_⟩
  intro x
  have openSet := (c x).isOpen_inter_preimage_symm (isOpen_connectedComponent (x := x))
  have mem : c x x ∈ (c x).target ∩ (c x).symm ⁻¹' connectedComponent x :=
    ⟨(c x).map_source (hc x), by
      rw [Set.mem_preimage, (c x).left_inv (hc x)]
      exact mem_connectedComponent⟩
  obtain ⟨a, b, h, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openSet.mem_nhds mem)
  intro fin
  apply (h.1.trans h.2).not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply (fin.image (c x)).mono
  intro z hz
  exact ⟨(c x).symm z, (sub hz).2, (c x).right_inv (sub hz).1⟩

end
end Max.Hypotheses.Electrostatics.ProfileCritical
