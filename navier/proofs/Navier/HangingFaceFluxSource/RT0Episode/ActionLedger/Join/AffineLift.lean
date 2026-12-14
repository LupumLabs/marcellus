import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Length
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Order
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Progress
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Conditioning

/-! # Affine timed lifts of graph competitors

An increasing affine clock carries every admissible Lipschitz graph into the slab class when
the graph window maps into the physical state set. Its metric length is the graph action.
This supplies the competitor in `graphMinimal_of_timed` for the metric graph density.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open PotentialLower (Coord AC rate)
open SlabRegularity (SlabMetric Elliptic Admissible Minimizer length speed)
open Semantics.MeanOscillation (sqNorm)

/-- Physical coordinates at a pair (progress, height). -/
def graphState (z : ℝ × ℝ) : Coord := (z.1 - z.2, z.2)

/-- Metric length per unit progress for a graph of slope `w`. -/
noncomputable def metricGraphDensity (G : SlabMetric) (z : ℝ × ℝ) (w : ℝ) : ℝ :=
  √(G.energy (graphState z) (1 - w, w))

/-- Run a graph in physical coordinates with progress `k * t + c`. -/
def affineGraphLift (Y : ℝ → ℝ) (k c t : ℝ) : Coord :=
  graphState (k * t + c, Y (k * t + c))

/-- A positive affine change of progress produces a timed competitor, with its exact
endpoints and metric length. A window mapping into `K` suffices. -/
theorem GraphAdmissible.affineLift {G : SlabMetric} {K W : Set Coord}
    {lam Lam a b p q k c : ℝ} {Y : ℝ → ℝ}
    (hY : GraphAdmissible (metricGraphDensity G) W p q Y)
    (hab : a < b) (hG : Elliptic G K lam Lam) (hW : MapsTo graphState W K) (hk : 0 < k)
    (ha : k * a + c = p) (hb : k * b + c = q) :
    Admissible G K a b (affineGraphLift Y k c) ∧
      affineGraphLift Y k c a = graphState (p, Y p) ∧
      affineGraphLift Y k c b = graphState (q, Y q) ∧
      length G (affineGraphLift Y k c) a b = graphAction (metricGraphDensity G) p q Y := by
  let σ : ℝ → ℝ := fun t => k * t + c
  let ρ := affineGraphLift Y k c
  have mono : StrictMono σ := fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h hk) c
  have maps : MapsTo σ (Icc a b) (Icc p q) := by
    rw [← ha, ← hb]
    exact fun t ht => ⟨mono.monotone ht.1, mono.monotone ht.2⟩
  have mem : ∀ t ∈ Icc a b, ρ t ∈ K := fun t ht => hW (hY.mem (σ t) (maps ht))
  have σlip : LipschitzWith ⟨k, hk.le⟩ σ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(k * x + c) - (k * y + c)| ≤ k * |x - y|
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hk]
  obtain ⟨C, hC⟩ := hY.lipschitz
  have ylip := hC.comp σlip.lipschitzOnWith maps
  have toAC {f : ℝ → ℝ} {D : NNReal} (hf : LipschitzOnWith D f (Icc a b)) :
      AbsolutelyContinuousOnInterval f a b :=
    (show LipschitzOnWith D f (uIcc a b) by rwa [uIcc_of_le hab.le]).absolutelyContinuousOnInterval
  have ac : AC ρ a b := ⟨toAC (σlip.lipschitzOnWith.sub ylip), toAC ylip⟩
  -- An invertible affine clock preserves null sets under pullback.
  have clock : Measure.QuasiMeasurePreserving σ volume volume :=
    (quasiMeasurePreserving_add_right volume c).comp
      (Measure.quasiMeasurePreserving_smul volume hk.ne')
  have slope := hY.slope
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at slope
  have good : ∀ᵐ t ∂volume.restrict (Ioc a b),
      DifferentiableAt ℝ Y (σ t) ∧ deriv Y (σ t) ∈ Icc (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hyp := (ae_restrict_iff' measurableSet_Ioc).1 (hY.ae_differentiableAt.and slope)
    filter_upwards [clock.ae hyp] with t ht hI
    apply ht
    rw [← ha, ← hb]
    exact ⟨mono hI.1, mono.monotone hI.2⟩
  have dσ (t : ℝ) : HasDerivAt σ k t := by
    simpa [σ] using ((hasDerivAt_id' t).const_mul k).add_const c
  have rates : ∀ᵐ t ∂volume.restrict (Ioc a b),
      rate ρ t = k • ((1 - deriv Y (σ t), deriv Y (σ t)) : Coord) := by
    filter_upwards [good] with t ht
    have dy := ht.1.hasDerivAt.comp t (dσ t)
    change (deriv (σ - Y ∘ σ) t, deriv (Y ∘ σ) t) = _
    rw [((dσ t).sub dy).deriv, dy.deriv]
    ext <;> simp [smul_eq_mul] <;> ring
  have fwd : ∀ᵐ t ∂volume.restrict (Ioc a b),
      0 ≤ (rate ρ t).1 ∧ 0 ≤ (rate ρ t).2 := by
    filter_upwards [rates, good] with t h ht
    rw [h]
    exact ⟨mul_nonneg hk.le (sub_nonneg.2 ht.2.2), mul_nonneg hk.le ht.2.1⟩
  have hLam : 0 ≤ Lam := hG.pos.le.trans (elliptic_lam_le hG (mem a ⟨le_rfl, hab.le⟩))
  have cont : ContinuousOn ρ (Icc a b) := by
    simpa [uIcc_of_le hab.le] using SlabRegularity.ac_continuousOn ac
  have bound : IntegrableOn (fun _ : ℝ => k ^ 2 * Lam) (Ioc a b) := integrableOn_const (by simp)
  have finite : IntegrableOn (fun t => G.energy (ρ t) (rate ρ t)) (Ioc a b) := by
    refine bound.mono' (SlabRegularity.energy_aestronglyMeasurable hG cont mem) ?_
    filter_upwards [rates, good, ae_restrict_mem measurableSet_Ioc] with t h ht hI
    have hx := mem t (Ioc_subset_Icc_self hI)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG.energy_nonneg hx _), h, G.energy_smul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    refine (hG.upper _ hx _).trans ?_
    apply mul_le_of_le_one_right hLam
    dsimp [sqNorm]
    nlinarith [mul_nonneg ht.2.1 (sub_nonneg.2 ht.2.2)]
  refine ⟨⟨ac, mem, fwd, finite, hab.le⟩, by simp [affineGraphLift, ha],
    by simp [affineGraphLift, hb], ?_⟩
  let f := fun s => metricGraphDensity G (s, Y s) (deriv Y s)
  change (∫ t in a..b, speed G ρ t) = ∫ s in p..q, f s
  calc
    _ = ∫ t in a..b, k * f (σ t) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hab.le]
      filter_upwards [rates] with t ht
      rw [speed, ht, G.energy_smul, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [σ, smul_eq_mul, ha, hb] using
        (intervalIntegral.smul_integral_comp_mul_add (a := a) (b := b) f k c)

/-- A timed minimizer with the matching graph endpoints and length gives a graph minimizer.
The affine lift constructs the required timed path for every competitor in `W`. -/
theorem graphMinimal_of_timed_affineLift {G : SlabMetric} {K W : Set Coord}
    {lam Lam a b p q : ℝ} {r : ℝ → Coord} {y : ℝ → ℝ} (hab : a < b) (hpq : p < q)
    (hG : Elliptic G K lam Lam) (hr : Minimizer G K a b r) (hW : MapsTo graphState W K)
    (hy : GraphAdmissible (metricGraphDensity G) W p q y)
    (ha : graphState (p, y p) = r a) (hb : graphState (q, y q) = r b)
    (hlen : length G r a b = graphAction (metricGraphDensity G) p q y) :
    GraphMinimal (metricGraphDensity G) W p q y := by
  apply graphMinimal_of_timed hab hG hr hy hlen
  intro Y hY hp hq
  let k := (q - p) / (b - a)
  let c := p - k * a
  have hk : 0 < k := div_pos (sub_pos.2 hpq) (sub_pos.2 hab)
  have ha' : k * a + c = p := by dsimp [c]; ring
  have hb' : k * b + c = q := by
    have h : k * (b - a) = q - p := div_mul_cancel₀ _ (sub_pos.2 hab).ne'
    dsimp [c]
    linarith [mul_sub k b a]
  obtain ⟨adm, start, finish, len⟩ := hY.affineLift hab hG hW hk ha' hb'
  exact ⟨affineGraphLift Y k c, adm, start.trans (hp ▸ ha), finish.trans (hq ▸ hb), len⟩

/-! ## Mismatched graph and timed state sets -/

/-- The graph of the two axis segments from `(0, 0)` through `(1, 0)` to `(1, 1)`. -/
def axisCorner (s : ℝ) : ℝ := max 0 (s - 1)

/-- The axis route is a Lipschitz graph from height zero to one and has Euclidean action two. -/
theorem axisCorner_graph :
    GraphAdmissible (metricGraphDensity euclidMetric) univ 0 2 axisCorner ∧
    axisCorner 0 = 0 ∧ axisCorner 2 = 1 ∧
    graphAction (metricGraphDensity euclidMetric) 0 2 axisCorner = 2 := by
  have lip : LipschitzWith 1 axisCorner := by
    have shift : LipschitzWith 1 (fun t : ℝ => t - 1) :=
      LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
    change LipschitzWith 1 (fun t : ℝ => max 0 (t - 1))
    exact (show max (0 : NNReal) 1 = 1 by norm_num) ▸
      (LipschitzWith.const (α := ℝ) (0 : ℝ)).max shift
  have slopes : ∀ᵐ s : ℝ, deriv axisCorner s = 0 ∨ deriv axisCorner s = 1 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · left
      apply HasDerivAt.deriv
      apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with t ht
      exact max_eq_left (sub_nonpos.2 (le_of_lt ht))
    · right
      apply HasDerivAt.deriv
      apply ((hasDerivAt_id' s).sub_const (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with t ht
      exact max_eq_right (sub_nonneg.2 (le_of_lt ht))
  have density : (fun s => metricGraphDensity euclidMetric (s, axisCorner s) (deriv axisCorner s))
      =ᵐ[volume] fun _ => (1 : ℝ) := by
    filter_upwards [slopes] with s hs
    rcases hs with h | h <;> norm_num [metricGraphDensity, euclidMetric_energy, h]
  refine ⟨⟨⟨1, lip.lipschitzOnWith⟩, ?_, fun _ _ => mem_univ _, ?_, by norm_num⟩,
    by norm_num [axisCorner], by norm_num [axisCorner], ?_⟩
  · apply ae_restrict_of_ae
    filter_upwards [slopes] with s hs
    rcases hs with h | h <;> norm_num [h]
  · exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae (ae_restrict_of_ae density.symm)
  · rw [graphAction, intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae density)]
    norm_num

/-- The same corner in a matching square survives the affine change from progress `[0, 2]`
to time `[1, 2]`, with both coordinates moving and a change of slope. -/
theorem axisCorner_square_lift :
    let ρ := affineGraphLift axisCorner 2 (-2)
    Admissible euclidMetric SlabRegularity.unitSquare 1 2 ρ ∧
      ρ 1 = (0, 0) ∧ ρ 2 = (1, 1) ∧ length euclidMetric ρ 1 2 = 2 := by
  obtain ⟨hy, h0, h2, cost⟩ := axisCorner_graph
  have square : GraphAdmissible (metricGraphDensity euclidMetric)
      (graphState ⁻¹' SlabRegularity.unitSquare) 0 2 axisCorner := by
    refine ⟨hy.lipschitz, hy.slope, ?_, hy.finite, hy.ordered⟩
    intro s hs
    change (s - axisCorner s ∈ Icc (0 : ℝ) 1) ∧ axisCorner s ∈ Icc (0 : ℝ) 1
    rcases le_total s 1 with h | h
    · rw [show axisCorner s = 0 from max_eq_left (sub_nonpos.2 h), sub_zero]
      exact ⟨⟨hs.1, h⟩, le_rfl, zero_le_one⟩
    · rw [show axisCorner s = s - 1 from max_eq_right (sub_nonneg.2 h)]
      constructor <;> constructor <;> linarith [hs.2]
  obtain ⟨adm, start, finish, len⟩ := square.affineLift (a := 1) (b := 2) (by norm_num)
    euclid_elliptic (fun _ hx => hx) (k := 2) (c := -2) (by norm_num) (by norm_num) (by norm_num)
  rw [h0] at start
  rw [h2] at finish
  exact ⟨adm, start.trans (by norm_num [graphState]), finish.trans (by norm_num [graphState]),
    len.trans cost⟩

/-- Every forward path on the diagonal has length equal to its first displacement times `√2`. -/
theorem euclid_diagonal_length {a b : ℝ} {ρ : ℝ → Coord}
    (hρ : Admissible euclidMetric SlabRegularity.diagonal a b ρ) :
    length euclidMetric ρ a b = √2 * ((ρ b).1 - (ρ a).1) := by
  have rate_eq : ∀ t ∈ Ioo a b, (rate ρ t).2 = (rate ρ t).1 := by
    intro t ht
    have eqn : (fun u => (ρ u).2) =ᶠ[𝓝 t] fun u => (ρ u).1 := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact (hρ.mem u hu).1.symm
    exact eqn.deriv_eq
  rw [length, ← hρ.ac.first.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hρ.ordered, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have fwd := hρ.forward
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at fwd
  filter_upwards [fwd, ae_restrict_mem measurableSet_Ioo] with t hf ht
  rw [speed, euclidMetric_energy, rate_eq t ht, ← two_mul,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hf.1]
  rfl

/-- The diagonal segment has a timed minimizer with these endpoints. Every timed competitor
there has length `√2`, so none realizes the length-two competitor from the full graph window. -/
theorem unmatched_window_counterexample :
    ∃ r : ℝ → Coord, Minimizer euclidMetric SlabRegularity.diagonal 0 2 r ∧
      r 0 = (0, 0) ∧ r 2 = (1, 1) ∧
      ¬ ∃ ρ, Admissible euclidMetric SlabRegularity.diagonal 0 2 ρ ∧
        ρ 0 = r 0 ∧ ρ 2 = r 2 ∧
        length euclidMetric ρ 0 2 =
          graphAction (metricGraphDensity euclidMetric) 0 2 axisCorner := by
  have hG : Elliptic euclidMetric SlabRegularity.diagonal 1 1 :=
    ⟨one_pos, fun x _ v => by simp [euclidMetric_energy, sqNorm],
      fun x _ v => by simp [euclidMetric_energy, sqNorm],
      continuousOn_const, continuousOn_const, continuousOn_const⟩
  have hab : (0 : ℝ) < 2 := by norm_num
  let r := SlabRegularity.chord ((0, 0) : Coord) (1, 1) 0 2
  have left : r 0 = (0, 0) := SlabRegularity.chord_left _ _
  have right : r 2 = (1, 1) := SlabRegularity.chord_right _ _ hab
  obtain ⟨adm, upper⟩ := SlabRegularity.chord_admissible hG SlabRegularity.diagonal_convex
    (p := ((0, 0) : Coord)) (q := (1, 1)) ⟨rfl, by norm_num⟩ ⟨rfl, by norm_num⟩
    ⟨zero_le_one, zero_le_one⟩ hab
  have len {ρ : ℝ → Coord} (hρ : Admissible euclidMetric SlabRegularity.diagonal 0 2 ρ)
      (h0 : ρ 0 = r 0) (h2 : ρ 2 = r 2) : length euclidMetric ρ 0 2 = √2 := by
    rw [euclid_diagonal_length hρ, h0, h2, left, right]
    norm_num
  refine ⟨r, ⟨adm, ?_⟩, left, right, ?_⟩
  · intro ρ hρ h0 h2
    have lower := SlabRegularity.length_sq_le hG hab.le hρ
    rw [len hρ h0 h2, Real.sq_sqrt (by norm_num)] at lower
    change euclidMetric.action r 0 2 ≤ _
    change euclidMetric.action r 0 2 ≤ _ at upper
    norm_num [sqNorm] at upper
    linarith
  · rintro ⟨ρ, hρ, h0, h2, heq⟩
    rw [len hρ h0 h2, axisCorner_graph.2.2.2] at heq
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
