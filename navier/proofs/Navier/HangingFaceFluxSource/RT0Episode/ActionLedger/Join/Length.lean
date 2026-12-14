import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Count
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Velocity

/-! # From action to length (J5)

For a fixed duration `h = b - a` the landed theorems give `L² ≤ h E` for admissible paths
(`SlabRegularity.length_sq_le`) and `E = L² / h` for a slab minimizer
(`SlabRegularity.Minimizer.constant_energy`). `graphMinimal_of_timed`: for `a < b`, a metric
elliptic on `K`, a slab minimizer `r` on `[a, b]` in `K` and `y` graph-admissible for an
arbitrary integrand `F` in `W` on `[p, q]`: if the metric length of `r` equals the graph action
of `y` (premise `hlen`) and the graph action of every competitor of `y` with its end values is
the metric length of an admissible path on `[a, b]` in `K` with the endpoints of `r` (premise
`hreparam`, stated with the landed `Admissible` and `length`), then `y` is graph-minimal. The
proof runs that path at nearly constant speed (`SlabRegularity.exists_reparam`) and compares
actions. For `metricGraphDensity G`, `Join.AffineLift` supplies `hreparam` by a positive affine
change of time when `graphState` maps `W` into `K` and the lifted endpoints equal `r a` and
`r b`. The length equality `hlen` along the chosen minimizer remains a separate premise.

`timed_instance`: both premises hold for the vertical segment `r t = (0, t)` on `[0, 1]` in the
unit square with the Euclidean metric, whose progress graph is `y = id` (`s = x₁ + x₂ = t`) and
whose length density is `unitDensity` (`unitDensity_euclid`). It is a slab minimizer
(`v₂² ≥ 2 v₂ - 1`), and every competitor graph from
`0` to `1` has slope `1` almost everywhere, so `hreparam` holds with the segment itself. The
instance is degenerate in that sense: the graph class is one graph up to null sets.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open PotentialLower (Coord rate AC)
open Semantics.MeanOscillation (sqNorm)
open SlabRegularity (SlabMetric Elliptic Admissible Minimizer length speed speed_nonneg
  exists_reparam unitSquare)

/-- **J5.** Let `r` be a slab minimizer on `[a, b]`, `a < b`, for a metric elliptic on `K`, and
`y` admissible for the graph integrand `F` in `W` on `[p, q]`. If the metric length of `r`
equals the graph action of `y` (`hlen`) and every competitor `Y` of `y` with its end values has
an admissible path `ρ` on `[a, b]` in `K` with the endpoints of `r` and metric length equal to
the graph action of `Y` (`hreparam`), then `y` is graph-minimal. -/
theorem graphMinimal_of_timed {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ} {r : ℝ → Coord}
    {a b : ℝ} (hab : a < b) (hG : Elliptic G K lam Lam) (hr : Minimizer G K a b r)
    {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {p q : ℝ} {y : ℝ → ℝ}
    (hy : GraphAdmissible F W p q y) (hlen : length G r a b = graphAction F p q y)
    (hreparam : ∀ Y, GraphAdmissible F W p q Y → Y p = y p → Y q = y q →
      ∃ ρ, Admissible G K a b ρ ∧ ρ a = r a ∧ ρ b = r b ∧ length G ρ a b = graphAction F p q Y) :
    GraphMinimal F W p q y := by
  refine ⟨hy, fun Y hY hYp hYq => ?_⟩
  obtain ⟨ρ, hρ, hρa, hρb, hρlen⟩ := hreparam Y hY hYp hYq
  rw [← hlen, ← hρlen]
  have hpos : 0 < b - a := sub_pos.2 hab
  set Lr := length G r a b
  set Lρ := length G ρ a b
  have Lr0 : 0 ≤ Lr := intervalIntegral.integral_nonneg hab.le fun t _ => speed_nonneg t
  have Lρ0 : 0 ≤ Lρ := intervalIntegral.integral_nonneg hab.le fun t _ => speed_nonneg t
  obtain ⟨E, -⟩ := hr.constant_energy hab hG
  have sq : Lr ^ 2 ≤ Lρ ^ 2 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := δ / ((Lρ + 1) * (b - a)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨ρ', hρ', ha', hb', hact⟩ := exists_reparam hab hG hρ hε
    have cmp := hr.minimal ρ' hρ' (ha'.trans hρa) (hb'.trans hρb)
    rw [E] at cmp
    have h1 : Lr ^ 2 ≤ Lρ * (Lρ + ε * (b - a)) := by
      have := cmp.trans hact
      rwa [div_le_div_iff_of_pos_right hpos] at this
    have e : ε * (b - a) = δ / (Lρ + 1) := by
      rw [hεdef]; field_simp
    have h2 : Lρ * (δ / (Lρ + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [e] at h1
    nlinarith
  exact (pow_le_pow_iff_left₀ Lr0 Lρ0 two_ne_zero).1 sq

/-! ## An instance of both premises -/

/-- The Euclidean metric. -/
def euclidMetric : SlabMetric := ⟨fun _ => 1, fun _ => 0, fun _ => 1⟩

theorem euclidMetric_energy (x v : Coord) : euclidMetric.energy x v = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [euclidMetric, SlabMetric.energy, SlabMetric.form]
  ring

/-- `unitDensity` is the length density of the Euclidean metric in progress coordinates. -/
theorem unitDensity_euclid (x : ℝ × ℝ) (w : ℝ) :
    unitDensity x w = √(euclidMetric.energy (x.1 - x.2, x.2) (1 - w, w)) := by
  rw [unitDensity_eq, euclidMetric_energy]

/-- The vertical segment `t ↦ (0, t)`. -/
def vertical (t : ℝ) : Coord := (0, t)

theorem rate_vertical (t : ℝ) : rate vertical t = (0, 1) := by
  simp only [rate, vertical, deriv_const', deriv_id'']

theorem euclid_elliptic : Elliptic euclidMetric unitSquare 1 1 :=
  ⟨one_pos, fun x _ v => by rw [euclidMetric_energy]; simp [sqNorm],
    fun x _ v => by rw [euclidMetric_energy]; simp [sqNorm],
    continuousOn_const, continuousOn_const, continuousOn_const⟩

theorem vertical_admissible : Admissible euclidMetric unitSquare 0 1 vertical := by
  refine ⟨⟨?_, ?_⟩, fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩,
    ae_of_all _ fun t => by rw [rate_vertical]; norm_num, ?_, zero_le_one⟩
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact (LipschitzWith.id.lipschitzOnWith (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  · simp only [rate_vertical, euclidMetric_energy]
    exact integrableOn_const (by simp)

theorem vertical_minimizer : Minimizer euclidMetric unitSquare 0 1 vertical := by
  refine ⟨vertical_admissible, fun ρ hρ h0 h1 => ?_⟩
  have act : euclidMetric.action vertical 0 1 = 1 := by
    simp [SlabMetric.action, rate_vertical, euclidMetric_energy]
  rw [act]
  have fund := hρ.ac.second.integral_deriv_eq_sub
  rw [h0, h1] at fund
  simp only [vertical] at fund
  have i2 := hρ.ac.second.intervalIntegrable_deriv
  have iE : IntervalIntegrable (fun t => euclidMetric.energy (ρ t) (rate ρ t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]; exact hρ.finite
  have low := intervalIntegral.integral_mono_on zero_le_one
    ((i2.const_mul 2).sub (intervalIntegrable_const (c := (1 : ℝ)))) iE fun t _ => by
      rw [euclidMetric_energy]
      simp only [rate]
      nlinarith [sq_nonneg (deriv (fun u => (ρ u).2) t - 1),
        sq_nonneg (deriv (fun u => (ρ u).1) t)]
  rw [intervalIntegral.integral_sub (i2.const_mul 2) (intervalIntegrable_const (c := (1 : ℝ))),
    intervalIntegral.integral_const_mul, fund] at low
  simp only [SlabMetric.action]
  norm_num at low
  linarith

/-- **J5, instance.** For the Euclidean metric on the unit square and the vertical segment
`r t = (0, t)` on `[0, 1]`, with progress graph `id` and length density `unitDensity`: `r` is a
slab minimizer, `id ((r t).1 + (r t).2) = (r t).2`, `id` is admissible, both premises of
`graphMinimal_of_timed` hold, and `id` is graph-minimal. -/
theorem timed_instance :
    Minimizer euclidMetric unitSquare 0 1 vertical ∧
    (∀ t, id ((vertical t).1 + (vertical t).2) = (vertical t).2) ∧
    GraphAdmissible unitDensity univ 0 1 id ∧
    length euclidMetric vertical 0 1 = graphAction unitDensity 0 1 id ∧
    (∀ Y, GraphAdmissible unitDensity univ 0 1 Y → Y 0 = id 0 → Y 1 = id 1 →
      ∃ ρ, Admissible euclidMetric unitSquare 0 1 ρ ∧ ρ 0 = vertical 0 ∧ ρ 1 = vertical 1 ∧
        length euclidMetric ρ 0 1 = graphAction unitDensity 0 1 Y) ∧
    GraphMinimal unitDensity univ 0 1 id := by
  have did : ∀ s, deriv (id : ℝ → ℝ) s = 1 := fun s => deriv_id s
  have act1 : graphAction unitDensity 0 1 id = 1 := by
    simp [graphAction, did, unitDensity_eq]
  have len1 : length euclidMetric vertical 0 1 = 1 := by
    simp [length, speed, rate_vertical, euclidMetric_energy]
  have hadm : GraphAdmissible unitDensity univ 0 1 id := by
    refine ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, ae_of_all _ fun s => by rw [did]; norm_num,
      fun _ _ => trivial, ?_, zero_le_one⟩
    simp only [did, unitDensity_eq]
    exact intervalIntegrable_const
  have hrep : ∀ Y, GraphAdmissible unitDensity univ 0 1 Y → Y 0 = id 0 → Y 1 = id 1 →
      ∃ ρ, Admissible euclidMetric unitSquare 0 1 ρ ∧ ρ 0 = vertical 0 ∧ ρ 1 = vertical 1 ∧
        length euclidMetric ρ 0 1 = graphAction unitDensity 0 1 Y := by
    intro Y hY h0 h1
    refine ⟨vertical, vertical_admissible, rfl, rfl, ?_⟩
    rw [len1]
    obtain ⟨KY, hKY⟩ := hY.lipschitz
    have ac : AbsolutelyContinuousOnInterval Y 0 1 := by
      rw [← uIcc_of_le zero_le_one] at hKY; exact hKY.absolutelyContinuousOnInterval
    have fund := ac.integral_deriv_eq_sub
    rw [h0, h1] at fund
    simp only [id] at fund
    have slope := hY.slope
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at slope
    have nonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1 ∪ Ioc 1 0)] fun s => 1 - deriv Y s := by
      rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty]
      filter_upwards [slope] with s hs
      simp only [Pi.zero_apply, sub_nonneg]
      exact hs.2
    have zero : ∫ s in (0 : ℝ)..1, (1 - deriv Y s) = 0 := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)))
        ac.intervalIntegrable_deriv, fund]
      norm_num
    have ae1 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae nonneg
      ((intervalIntegrable_const (c := (1 : ℝ))).sub ac.intervalIntegrable_deriv)).1 zero
    rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty] at ae1
    have eqY : graphAction unitDensity 0 1 Y = graphAction unitDensity 0 1 id := by
      unfold graphAction
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      have ae1' : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), 1 - deriv Y s = 0 := ae1
      rw [ae_restrict_iff' measurableSet_Ioc] at ae1'
      filter_upwards [ae1'] with s hs hsI
      have e : deriv Y s = 1 := by have := hs hsI; linarith
      simp only [unitDensity_eq, e, did]
    rw [eqY, act1]
  exact ⟨vertical_minimizer, fun t => by simp [vertical], hadm, by rw [len1, act1], hrep,
    graphMinimal_of_timed zero_lt_one euclid_elliptic vertical_minimizer hadm
      (by rw [len1, act1]) hrep⟩

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
