import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowRank
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowChart

/-! # An open family of nonsymmetric S1 certificates

The base observations are x = (0,0), y = (1,0), and the marks are a = (1/5,2/5),
b = (27/29,-24/29). All four positions can vary independently in an open ball.
The distance ratios straddle one and have product strictly below one. Thus no
pair has a common midpoint, a reflected observation pair, or both observations
on the perpendicular bisector of the marks.

WindowBlock gives the compact matrix test. WindowTail and WindowLocal control
its moving roots. WindowSolve interpolates the contact rows. WindowSample and
WindowRank check the strict base point and its rank, and WindowChart transfers
the test to physical coordinates. The unrestricted S1 problem remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Window

open Jet Inversion Cone Exclusion WindowBlock WindowChart Filter Topology
open WindowSample (data first second pair)

set_option autoImplicit false
noncomputable section

/-- Two observations followed by two marked positions. -/
abbrev Four := (V × V) × (V × V)

/-- A rational, strictly straddling example with no imposed symmetry. -/
def sample : Four :=
  (((0,0), (1,0)), ((1 / 5, 2 / 5), (27 / 29, -24 / 29)))

/-- Compact coordinates of the ray pair. -/
def project (p : Four) := params p.1.1 p.1.2 p.2.1 p.2.2

/-- Signed height of a point relative to the marks. -/
def side (a b x : V) : ℝ := dot (Angular.twist (a - b)) (x - a)

theorem opposite {a b x y : V} (up : 0 < side a b x) (dn : side a b y < 0) :
    Opposite a b x y := by
  refine ⟨Angular.twist (a - b), ?_, up, dn⟩
  simp only [Angular.twist, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem straddles : Opposite sample.2.1 sample.2.2 sample.1.1 sample.1.2 := by
  apply opposite <;> norm_num [sample, side, Angular.twist, dot]

private theorem ratio_value {x y a : V} {t : ℝ} (ay : a ≠ y) (ht : 0 < t)
    (e : (a.1 - x.1) ^ 2 + (a.2 - x.2) ^ 2 =
      t ^ 2 * ((a.1 - y.1) ^ 2 + (a.2 - y.2) ^ 2)) : ratio x y a = t := by
  have h := radius_pos (sub_ne_zero.mpr ay)
  have g : 0 ≤ radius (a - x) := Real.sqrt_nonneg _
  rw [ratio, div_eq_iff h.ne', ← sq_eq_sq₀ g (mul_pos ht h).le]
  rw [mul_pow, radius_sq, radius_sq]
  exact e

theorem ratios :
    ratio sample.1.1 sample.1.2 sample.2.1 = 1 / 2 ∧
    ratio sample.1.1 sample.1.2 sample.2.2 = 3 / 2 := by
  obtain ⟨_, _, ay, _, by'⟩ := distinct straddles
  exact ⟨ratio_value ay (by norm_num) (by norm_num [sample]),
    ratio_value by' (by norm_num) (by norm_num [sample])⟩

theorem project_sample : project sample = pair := by
  simp only [project, params, coordRay, Rectangle.direction, ray, ratios.1, ratios.2]
  norm_num [sample, pair, WindowSample.first, WindowSample.second, RectRay.bounded, chart,
    anchor, invert, radius_sq,
    Angular.twist, dot]

theorem continuous : ContinuousAt project sample := by
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct straddles
  have h : ContinuousAt (@id Four) sample := continuousAt_id
  exact (cont_ray h.fst.fst h.fst.snd h.snd.fst xy ax ay).prodMk
    (cont_ray h.fst.fst h.fst.snd h.snd.snd xy bx by')

/-- The nonsymmetric regime at which both ratios differ from one, from each other
and from the reciprocal of the other. -/
structure Region (p : Four) : Prop where
  opp : Opposite p.2.1 p.2.2 p.1.1 p.1.2
  small : ratio p.1.1 p.1.2 p.2.1 < 1
  large : 1 < ratio p.1.1 p.1.2 p.2.2
  uneven : ratio p.1.1 p.1.2 p.2.1 * ratio p.1.1 p.1.2 p.2.2 < 1
  pass : Pass data p.1.1 p.1.2 p.2.1 p.2.2

private theorem cont_ratio {p : Four → V} (c : Continuous p) (h : p sample ≠ sample.1.2) :
    ContinuousAt (fun t : Four => ratio t.1.1 t.1.2 (p t)) sample := by
  have r : Continuous radius := by unfold radius; fun_prop
  exact (r.comp (c.sub continuous_fst.fst)).continuousAt.div
    (r.comp (c.sub continuous_fst.snd)).continuousAt (radius_pos (sub_ne_zero.mpr h)).ne'

/-- All the geometrical inequalities and the certificate persist together. -/
theorem near : ∀ᶠ p in 𝓝 sample, Region p := by
  have up : Continuous (fun p : Four => side p.2.1 p.2.2 p.1.1) := by
    unfold side Angular.twist dot
    fun_prop
  have dn : Continuous (fun p : Four => side p.2.1 p.2.2 p.1.2) := by
    unfold side Angular.twist dot
    fun_prop
  have hu : 0 < side sample.2.1 sample.2.2 sample.1.1 := by
    norm_num [sample, side, Angular.twist, dot]
  have hd : side sample.2.1 sample.2.2 sample.1.2 < 0 := by
    norm_num [sample, side, Angular.twist, dot]
  obtain ⟨_, _, ay, _, by'⟩ := distinct straddles
  have ca := cont_ratio continuous_snd.fst ay
  have cb := cont_ratio continuous_snd.snd by'
  have h₁ := ca.eventually (gt_mem_nhds (ratios.1.trans_lt (by norm_num : (1:ℝ)/2 < 1)))
  have h₂ := cb.eventually (lt_mem_nhds ((by norm_num : (1:ℝ) < 3/2).trans_eq ratios.2.symm))
  have e : ratio sample.1.1 sample.1.2 sample.2.1 * ratio sample.1.1 sample.1.2 sample.2.2 < 1 := by
    rw [ratios.1, ratios.2]; norm_num
  have transfer : Tendsto project (𝓝 sample) (𝓝 pair) := project_sample ▸ continuous.tendsto
  filter_upwards [up.continuousAt.eventually (lt_mem_nhds hu),
    dn.continuousAt.eventually (gt_mem_nhds hd), h₁, h₂,
    (ca.mul cb).eventually (gt_mem_nhds e), transfer.eventually WindowRank.near]
    with p ha hb lo hi product valid using ⟨opposite ha hb, lo, hi, product, valid⟩

theorem Region.separates {p : Four} (h : Region p) :
    ∃ L, Certificate p.1.1 p.1.2 p.2.1 p.2.2 L := WindowChart.separates h.opp h.pass

/-- A ball in the full eight-dimensional space of perturbations. -/
theorem ball : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Metric.ball sample ε,
    Region p ∧ ∃ L, Certificate p.1.1 p.1.2 p.2.1 p.2.2 L := by
  obtain ⟨ε, pos, inc⟩ := Metric.mem_nhds_iff.mp (show {p | Region p} ∈ 𝓝 sample from near)
  exact ⟨ε, pos, fun p hp => ⟨inc hp, Region.separates (inc hp)⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Window
