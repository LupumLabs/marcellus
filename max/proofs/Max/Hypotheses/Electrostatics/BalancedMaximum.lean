import Max.Hypotheses.Electrostatics.BalancedHeight
import Mathlib.Analysis.Convex.Deriv

/-! # No local maximum on the balanced graph -/

namespace Max.Hypotheses.Electrostatics.Balanced

open Filter Topology

set_option autoImplicit false

private theorem strict_midpoint {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hd : 0 < deriv (deriv f) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < 1 / 2 * f t + 1 / 2 * f (-t) := by
  have hc := ((hf.derivWithin (m := 1) (by norm_num)).derivWithin
    (m := 0) (by norm_num)).continuousAt
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t ∧ 0 < deriv (deriv f) t :=
    ((hf.eventually (by norm_num)).mono fun _ h => h.continuousAt).and
      (hc.eventually (lt_mem_nhds hd))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp he
  have hconv : StrictConvexOn ℝ (Metric.ball (0 : ℝ) r) f :=
    strictConvexOn_of_deriv2_pos' (convex_ball _ _)
      (fun t ht => (show ContinuousAt f t from (hb ht).1).continuousWithinAt)
      (fun _ ht => (hb ht).2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hr),
    self_mem_nhdsWithin] with t ht hp
  have ht' : -t ∈ Metric.ball (0 : ℝ) r := by simpa using ht
  have hp' : 0 < t := hp
  have h := hconv.2 ht ht' (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring] at h
  exact h

variable {Q : (ℝ × ℝ) × ℝ → ℝ} {p : ℝ × ℝ}

private theorem midpoint_bound (hQ : ConvexOn ℝ Set.univ Q) (hm : IsLocalMax (restrict Q) p)
    (x y : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Q (p, 1 / 2 * slice p.1 p.2 x y t +
      1 / 2 * slice p.1 p.2 x y (-t)) ≤ restrict Q p := by
  let q := fun t : ℝ => (p.1 + t * x, p.2 + t * y)
  have ht : Tendsto q (𝓝 0) (𝓝 p) := by
    simpa [q] using (show ContinuousAt q 0 by unfold q; fun_prop).tendsto
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : ℝ))).neg.tendsto
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), restrict Q (q t) ≤ restrict Q p := ht.eventually hm
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [he, hn.eventually he] with t ha hb
  let P := fun t => (q t, slice p.1 p.2 x y t)
  have hm' := (hQ.le_on_segment' (Set.mem_univ (P t)) (Set.mem_univ (P (-t)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).trans (max_le ha hb)
  have hmid : (1 / 2 : ℝ) • P t + (1 / 2 : ℝ) • P (-t) =
      (p, 1 / 2 * slice p.1 p.2 x y t + 1 / 2 * slice p.1 p.2 x y (-t)) := by
    ext <;> simp [P, q] <;> ring
  rwa [hmid] at hm'

/-- Opposite slice curvatures place two chord midpoints on either side of the graph
on the same vertical line. Strict convexity there rules out a local maximum. -/
theorem no_local_max (hQ : StrictConvexOn ℝ Set.univ Q) (hp : p ∈ diamond) :
    ¬ IsLocalMax (restrict Q) p := by
  intro hm
  have hg := graph_height (a := p.1) (b := p.2) hp
  obtain ⟨⟨x, y, hpos⟩, ⟨u, v, hneg⟩⟩ := hg.saddle
  have ha := strict_midpoint (hg.smooth x y).1 hpos
  have hb := strict_midpoint (hg.smooth u v).1.neg (by
    simpa [curvature] using hneg)
  obtain ⟨t, ⟨hi, lo⟩, hiQ, loQ⟩ := ((ha.and hb).and
    ((midpoint_bound hQ.convexOn hm x y).and (midpoint_bound hQ.convexOn hm u v))).exists
  let H := 1 / 2 * slice p.1 p.2 x y t + 1 / 2 * slice p.1 p.2 x y (-t)
  let L := 1 / 2 * slice p.1 p.2 u v t + 1 / 2 * slice p.1 p.2 u v (-t)
  have hh : height p.1 p.2 < H := by simpa [H, slice] using hi
  have hl : L < height p.1 p.2 := by
    simp only [mul_neg, ← neg_add, neg_lt_neg_iff] at lo
    simpa [L, slice] using lo
  have ht : height p.1 p.2 ∈ openSegment ℝ L H := Ioo_subset_openSegment ⟨hl, hh⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := ht
  have hne : (p, L) ≠ (p, H) := fun e => (hl.trans hh).ne (congrArg Prod.snd e)
  have hlt := hQ.lt_on_open_segment' (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
  have eq : a • (p, L) + b • (p, H) = (p, height p.1 p.2) :=
    Prod.ext (Convex.combo_self hab p) he
  rw [eq] at hlt
  exact hlt.not_ge (max_le loQ hiQ)

theorem no_local_max_on (hQ : StrictConvexOn ℝ Set.univ Q) (hp : p ∈ diamond) :
    ¬ IsLocalMaxOn (restrict Q) diamond p := by
  have ho : IsOpen diamond := isOpen_lt (by fun_prop) continuous_const
  exact fun h => no_local_max hQ hp (h.isLocalMax (ho.mem_nhds hp))

end Max.Hypotheses.Electrostatics.Balanced
