import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxSites
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPoint

/-! # A connecting piece of the actual ridge in the open half-plane

In the closed rectangle the zero set of the angular field is a graph
over the horizontal interval. Compactness makes the projection a
homeomorphism. The graph lies on the regular ridge at strictly positive
charge. At the right edge its radius and charge exceed those at both
candidate maxima.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleBranch

open Set Function Ridge RidgeArcs RidgeBoxPlane RidgeExampleData RidgeExampleSites
open RidgeBoxValid RidgeBoxSites RidgeBoxField
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Angular stationarity within the working rectangle. -/
def graph : Set (ℝ × ℝ) := (X ×ˢ Y) ∩ (fun t => B source t.1 t.2) ⁻¹' {0}

theorem compact_graph : IsCompact graph := by
  have hc : IsCompact (X ×ˢ Y) := isCompact_Icc.prod isCompact_Icc
  have hb : ContinuousOn (fun t : ℝ × ℝ => B source t.1 t.2) (X ×ˢ Y) := by
    rintro ⟨x, y⟩ h
    exact (continuousAt_B source x y (away h.1 y)).continuousWithinAt
  exact hc.of_isClosed_subset (hb.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
    inter_subset_left

/-- One and only one angular zero over each abscissa in the rectangle. -/
theorem root {x : ℝ} (hx : x ∈ X) : ∃! y, (x, y) ∈ graph := by
  have hv (y : ℝ) := vertical_deriv source x y (away hx y)
  have hc : ContinuousOn (B source x) Y := fun y _ => (hv y).continuousAt.continuousWithinAt
  have mono : StrictMonoOn (B source x) Y := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc
    intro y hy
    rw [(hv y).deriv]
    exact (estimates hx (interior_subset hy)).vertical
  have bot := (estimates hx (show -(3 / 32) ∈ Y by norm_num [Y])).bottom rfl
  have top := (estimates hx (show 3 / 32 ∈ Y by norm_num [Y])).top rfl
  rw [angular_eq] at bot top
  obtain ⟨y, hy, eq⟩ := intermediate_value_Icc (by norm_num) hc ⟨bot.le, top.le⟩
  refine ⟨y, ⟨⟨hx, hy⟩, eq⟩, ?_⟩
  intro z hz
  exact mono.injOn hz.1.2 hy ((show B source x z = 0 from hz.2).trans eq.symm)

/-- Projection onto the horizontal coordinate identifies the compact zero set
with the whole horizontal interval. -/
def chart : graph ≃ₜ X := by
  let f : graph → X := fun z => ⟨z.1.1, z.2.1.1⟩
  have hf : Continuous f := continuous_subtype_val.fst.subtype_mk _
  have hb : Bijective f := by
    constructor
    · rintro ⟨⟨x, y⟩, h⟩ ⟨⟨z, w⟩, h'⟩ eq
      have xz : x = z := congrArg Subtype.val eq
      subst z
      exact Subtype.ext (Prod.ext rfl ((root h.1.1).unique h h'))
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := root hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  letI : CompactSpace graph := isCompact_iff_compactSpace.mp compact_graph
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

theorem connected_graph : IsPreconnected graph := by
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h := isPreconnected_range (continuous_subtype_val.comp chart.symm.continuous)
  rwa [range_comp, chart.symm.surjective.range_eq, image_univ, Subtype.range_val] at h

/-- The compact piece in physical space. -/
def T : Set Space := (fun t : ℝ × ℝ => pt t.1 t.2) '' graph

theorem compact : IsCompact T := compact_graph.image pt_cont

theorem connected : IsPreconnected T := connected_graph.image _ pt_cont.continuousOn

private theorem source_loc : loc source = p := rfl

private theorem source_q : strengths source = q := rfl

theorem regular : T ⊆ ridges p q 2 normal 0 U := by
  rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩
  have h := RidgeBoxPoint.ridge (P := source) (away hx y) (first_pos hx) (estimates hx hy) hz
  rw [source_loc, source_q] at h
  exact ⟨in_side (hx.2.trans (by norm_num)) (le_trans (by norm_num) hy.1), h⟩

theorem charge_pos : ∀ z ∈ T, 0 < charge p q 2 z := by
  rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩
  have h := RidgeBoxPoint.positive (P := source) (away hx y) (first_pos hx) (estimates hx hy) hz
  rw [source_loc, source_q] at h
  exact h

private theorem mem_of_max {x : ℝ} (hx : x ∈ X) (hm : Maximum p q normal 0 (pt x 0)) :
    pt x 0 ∈ T := by
  have h : Maximum p (update q 2 (q 2)) normal 0 (pt x 0) := by simpa using hm
  refine ⟨(x, 0), ⟨⟨hx, by norm_num [Y]⟩, ?_⟩, rfl⟩
  exact angular h.1 normal (Z source x 0) (flat ..) (RidgeBoxPoint.tangent (P := source))

theorem left_mem : left ∈ T := mem_of_max (by norm_num [X, δ]) both.1

theorem right_mem : right ∈ T := mem_of_max (by norm_num [X, δ]) both.2

/-- A later point of the same regular ridge above the charge at both maxima. -/
theorem later : ∃ z ∈ T, dist left (p 2) < dist z (p 2) ∧
    dist right (p 2) < dist z (p 2) ∧ q 2 < charge p q 2 z := by
  have hx : 3 / 8 ∈ X := by norm_num [X, δ]
  obtain ⟨y, ⟨⟨_, hy⟩, hz⟩, _⟩ := root hx
  have hl : dist left (p 2) ^ 2 < 2 := by
    rw [left, p, sites, dist_sq, sep]
    rw [show a 2 = -31163078117 / 28270034944 from rfl,
      show c 2 = 4957762425 / 7067508736 from rfl]
    norm_num [δ]
  have hr : dist right (p 2) ^ 2 < 2 := by
    rw [right, p, sites, dist_sq, sep]
    rw [show a 2 = -31163078117 / 28270034944 from rfl,
      show c 2 = 4957762425 / 7067508736 from rfl]
    norm_num [δ]
  have he : 2 < dist (pt (3 / 8) y) (p 2) ^ 2 := by
    rw [p, sites, dist_sq, sep]
    apply lt_add_of_lt_of_nonneg _ (sq_nonneg _)
    rw [show a 2 = -31163078117 / 28270034944 from rfl]
    norm_num
  have h := RidgeBoxPoint.higher (P := source) (away hx y) (first_pos hx)
    (estimates hx hy) hz rfl
  rw [source_loc, source_q] at h
  exact ⟨pt (3 / 8) y, ⟨(3 / 8, y), ⟨⟨hx, hy⟩, hz⟩, rfl⟩,
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hl.trans he),
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hr.trans he), h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleBranch
