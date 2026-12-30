import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffBounds
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExample

/-! # The part of the whole regular ridge between the prescribed maxima

Restrict the angular graph horizontally to the interval between the two
abscissas. The edge tests put it inside the small square. Each intermediate
radius occurs on this connected piece. Injectivity of radius on the full
ridge then certifies the same enclosure for every point of that component
between the indicated radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeNarrow

open Set Ridge RidgeArcs RidgeOverlap RidgeBoxPlane RidgeExampleData RidgeBoxSites
open RidgeDiffBounds RidgeExampleBranch
open RidgeExampleSites (U single)
open RidgeFar (side_open)

set_option autoImplicit false
noncomputable section

def lo := dist left (p 2)
def hi := dist right (p 2)

theorem ordered : lo < hi := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [left, right, p, sites, dist_sq, dist_sq, sep, sep,
    show a 2 = -31163078117 / 28270034944 from rfl,
    show c 2 = 4957762425 / 7067508736 from rfl]
  norm_num [δ]

/-- Full regular ridge containing the left candidate, within the whole open side. -/
def ridge := connectedComponentIn (ridges p q 2 normal 0 U) left

/-- The portion with radii in the closed interval between the two maxima. -/
def portion := {z ∈ ridge | dist z (p 2) ∈ Icc lo hi}

theorem member_right : right ∈ ridge :=
  connected.subset_connectedComponentIn left_mem regular right_mem

theorem sub_x : narrow ⊆ X :=
  Icc_subset_Icc_right (by norm_num [δ])

theorem sub_y : narrow ⊆ Y :=
  Icc_subset_Icc (by norm_num [δ]) (by norm_num [δ])

private def restrict (x : narrow) : ℝ × ℝ := chart.symm ⟨x.val, sub_x x.property⟩

private theorem input (x : narrow) : (restrict x).1 = x.val := by
  let t : X := ⟨x.val, sub_x x.property⟩
  have eq (z : graph) : (chart z).val = z.val.1 := rfl
  exact (eq (chart.symm t)).symm.trans (congrArg Subtype.val (chart.apply_symm_apply t))

private theorem section_range : Set.range restrict = {z ∈ graph | z.1 ∈ narrow} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(chart.symm _).property, (input x).symm ▸ x.property⟩
  rintro ⟨hz, hx⟩
  refine ⟨⟨z.1, hx⟩, Prod.ext (input _) ?_⟩
  let t : narrow := ⟨z.1, hx⟩
  have hg : (restrict t).1 = z.1 := input t
  have h : ((restrict t).1, (restrict t).2) ∈ graph := (chart.symm _).property
  rw [hg] at h
  exact (root hz.1.1).unique h hz

private def small := (fun t : ℝ × ℝ => pt t.1 t.2) '' {z ∈ graph | z.1 ∈ narrow}

private theorem small_connected : IsPreconnected small := by
  letI : PreconnectedSpace narrow := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have cont : Continuous restrict := continuous_subtype_val.comp
    (chart.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  rw [small, ← section_range]
  exact (isPreconnected_range cont).image _ pt_cont.continuousOn

private theorem sub : small ⊆ T := image_mono (fun _ h => h.1)

private theorem small_of_mem {x y : ℝ} (h : pt x y ∈ T) (hx : x ∈ narrow) :
    pt x y ∈ small := by
  obtain ⟨⟨s, t⟩, hz, eq⟩ := h
  exact ⟨(s, t), ⟨hz, (pt_eq.mp eq).1.symm ▸ hx⟩, eq⟩

private theorem small_of_between {z : Space} (hz : z ∈ portion) : z ∈ small := by
  have hl : left ∈ small := small_of_mem left_mem (by norm_num [narrow, δ])
  have hr : right ∈ small := small_of_mem right_mem (by norm_num [narrow, δ])
  obtain ⟨u, hu, same⟩ := small_connected.intermediate_value hl hr
    (show ContinuousOn (fun t => dist t (p 2)) small by fun_prop) hz.2
  have comp := small_connected.subset_connectedComponentIn hl (sub.trans regular)
  have eq : u = z := radius_inj single.unit single.level side_open left (comp hu) hz.1 same
  exact eq ▸ hu

theorem in_piece : portion ⊆ T := fun _ hz => sub (small_of_between hz)

/-- The eight-strip test covers every point of the whole ridge between the two radii. -/
theorem square {z : Space} (hz : z ∈ portion) :
    ∃ x ∈ narrow, ∃ y ∈ narrow, z = pt x y := by
  obtain ⟨⟨x, y⟩, ⟨hg, hx⟩, rfl⟩ := small_of_between hz
  obtain ⟨bot, top⟩ := edges hx
  have hc : ContinuousOn (RidgeBoxField.B source x) narrow := fun t _ =>
    (RidgeBoxField.vertical_deriv source x t (away (sub_x hx) t)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc (by norm_num [δ]) hc ⟨bot.le, top.le⟩
  have same : y = t := (root (sub_x hx)).unique hg ⟨⟨sub_x hx, sub_y ht⟩, eq⟩
  exact ⟨x, hx, y, same.symm ▸ ht, rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeNarrow
