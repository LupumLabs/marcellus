import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Slab
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.BoundaryOptimum
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Unique

/-! # Existence needs a closed state set

The two-cell metric `I/64 + w wᵀ/(64 (1 + 9 x₁))`, `w = (1, 3)`, of `edge_minimizer_kink` has
on the unit square, with `T = 1`, `τ = 1/2` and level `x₁ + x₂ = 2`, a minimizer that keeps
`x₂ = 0` up to a time `t₀ ∈ (0, 1/2)` with `x₁(t₀) = x₀ > 0`, and every competitor costing no
more equals it on `[0, 1]` (`edge_unique`). The level forces `(1, 1)` at `1/2`, so on the slab
`[0, 1/2]` from `(0, 0)` to `(1, 1)` the restriction is a slab minimizer in the unit square.
Remove the bottom edge except `(0, 0)`: the set is convex, not closed, and its closure is the
unit square. No path in it attains the closed minimum, since such a path, continued by the
route, would be the route, which visits `(x₀, 0)`. Mixing the minimizer with the diagonal chord
in proportion `λ > 0` lifts it off the edge, and joint convexity of the action density bounds
the cost by `(1 - λ) m + λ A`, so the infimum is the closed minimum.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-- The two-cell metric `I/64 + w wᵀ/(64 (1 + 9 x₁))`, `w = (1, 3)`. -/
def edgeMetric : SlabMetric :=
  ⟨fun x => 1 / 64 + 1 / (64 * (1 + 9 * x.1)), fun x => 3 / (64 * (1 + 9 * x.1)),
    fun x => 1 / 64 + 9 / (64 * (1 + 9 * x.1))⟩

theorem edgeMetric_energy (x v : Coord) :
    edgeMetric.energy x v =
      (v.1 ^ 2 + v.2 ^ 2) / 64 + (v.1 + 3 * v.2) ^ 2 / (64 * (1 + 9 * x.1)) := by
  simp only [edgeMetric, SlabMetric.energy, SlabMetric.form]
  ring

/-- The unit square without the points `(x₁, 0)` with `x₁ ≠ 0`. -/
def edgeSet : Set Coord := {x | x ∈ unitSquare ∧ (x.2 = 0 → x.1 = 0)}

theorem edgeSet_subset : edgeSet ⊆ unitSquare := fun _ hx => hx.1

theorem unitSquare_closed : IsClosed unitSquare := isClosed_Icc.prod isClosed_Icc

theorem unitSquare_convex : Convex ℝ unitSquare := (convex_Icc 0 1).prod (convex_Icc 0 1)

theorem edgeSet_convex : Convex ℝ edgeSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨unitSquare_convex hx.1 hy.1 ha hb hab, fun h => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha hx.1.2.1)
    (mul_nonneg hb hy.1.2.1)).1 h
  have e₁ : a * x.1 = 0 := by
    rcases mul_eq_zero.1 h₁ with h | h
    · rw [h, zero_mul]
    · rw [hx.2 h, mul_zero]
  have e₂ : b * y.1 = 0 := by
    rcases mul_eq_zero.1 h₂ with h | h
    · rw [h, zero_mul]
    · rw [hy.2 h, mul_zero]
  rw [e₁, e₂, add_zero]

theorem closure_edgeSet : closure edgeSet = unitSquare := by
  refine subset_antisymm (closure_minimal edgeSet_subset unitSquare_closed) fun x hx => ?_
  set u : ℕ → Coord := fun n => (x.1, x.2 + (1 - x.2) / ((n + 2 : ℕ) : ℝ))
  have lim : Tendsto u atTop (𝓝 x) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 - x.2)).comp (tendsto_add_atTop_nat 2)
    have := tendsto_const_nhds (x := x.1) |>.prodMk_nhds (tendsto_const_nhds (x := x.2) |>.add h)
    rw [add_zero] at this
    exact this
  refine mem_closure_of_tendsto lim (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have h1 : 0 ≤ (1 - x.2) / ((n + 2 : ℕ) : ℝ) := div_nonneg (by linarith [hx.2.2]) hn.le
  have h2 : (1 - x.2) / ((n + 2 : ℕ) : ℝ) ≤ 1 - x.2 :=
    div_le_self (by linarith [hx.2.2]) (by norm_cast; omega)
  refine ⟨⟨hx.1, ⟨by linarith [hx.2.1], by linarith⟩⟩, fun h => ?_⟩
  exfalso
  simp only [u] at h
  rcases hx.2.1.lt_or_eq with h0 | h0
  · linarith
  · rw [← h0] at h
    have : (1 - 0) / ((n + 2 : ℕ) : ℝ) > 0 := by positivity
    simp only [sub_zero] at this h
    linarith

theorem edgeSet_not_closed : ¬ IsClosed edgeSet := by
  intro h
  have := closure_edgeSet ▸ h.closure_eq
  have m : ((1 : ℝ), (0 : ℝ)) ∈ edgeSet := by
    rw [← this]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  exact one_ne_zero (m.2 rfl)

theorem edge_elliptic : Elliptic edgeMetric unitSquare (1 / 64) (11 / 64) := by
  have pos : ∀ x ∈ unitSquare, 0 < 64 * (1 + 9 * x.1) := fun x hx => by
    have := hx.1.1
    positivity
  refine ⟨by norm_num, fun x hx v => ?_, fun x hx v => ?_, ?_, ?_, ?_⟩
  · rw [edgeMetric_energy, sqNorm]
    have := div_nonneg (sq_nonneg (v.1 + 3 * v.2)) (pos x hx).le
    linarith
  · rw [edgeMetric_energy, sqNorm]
    have hm : 64 ≤ 64 * (1 + 9 * x.1) := by nlinarith [hx.1.1]
    have cs : (v.1 + 3 * v.2) ^ 2 ≤ 10 * (v.1 ^ 2 + v.2 ^ 2) := by
      nlinarith [sq_nonneg (3 * v.1 - v.2)]
    have : (v.1 + 3 * v.2) ^ 2 / (64 * (1 + 9 * x.1)) ≤ 10 * (v.1 ^ 2 + v.2 ^ 2) / 64 :=
      div_le_div₀ (by positivity) cs (by norm_num) hm
    linarith
  · exact continuousOn_const.add (continuousOn_const.div (by fun_prop) fun x hx => (pos x hx).ne')
  · exact continuousOn_const.div (by fun_prop) fun x hx => (pos x hx).ne'
  · exact continuousOn_const.add (continuousOn_const.div (by fun_prop) fun x hx => (pos x hx).ne')

theorem edge_lipschitz : LipschitzMetric edgeMetric unitSquare (45 / 32) := by
  intro x hx y hy u v
  have px : 0 < 1 + 9 * x.1 := by linarith [hx.1.1]
  have py : 0 < 1 + 9 * y.1 := by linarith [hy.1.1]
  have e : edgeMetric.form x u v - edgeMetric.form y u v =
      (1 / (1 + 9 * x.1) - 1 / (1 + 9 * y.1)) / 64 * ((u.1 + 3 * u.2) * (v.1 + 3 * v.2)) := by
    simp only [edgeMetric, SlabMetric.form]
    field_simp
    ring
  have k : |1 / (1 + 9 * x.1) - 1 / (1 + 9 * y.1)| ≤ 9 * |x.1 - y.1| := by
    rw [div_sub_div _ _ px.ne' py.ne', abs_div, abs_of_pos (mul_pos px py), div_le_iff₀
      (mul_pos px py)]
    have : |1 * (1 + 9 * y.1) - (1 + 9 * x.1) * 1| = 9 * |x.1 - y.1| := by
      rw [show 1 * (1 + 9 * y.1) - (1 + 9 * x.1) * 1 = 9 * (y.1 - x.1) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_sub_comm]
    rw [this]
    have : 1 ≤ (1 + 9 * x.1) * (1 + 9 * y.1) := by nlinarith [hx.1.1, hy.1.1]
    nlinarith [abs_nonneg (x.1 - y.1)]
  have cs : ∀ w : Coord, |w.1 + 3 * w.2| ≤ Real.sqrt 10 * norm2 w := fun w => by
    rw [norm2, ← Real.sqrt_mul (by norm_num)]
    exact Real.abs_le_sqrt (by simp only [sqNorm]; nlinarith [sq_nonneg (3 * w.1 - w.2)])
  have dx : |x.1 - y.1| ≤ norm2 (x - y) := by
    rw [norm2]
    have : (x.1 - y.1) ^ 2 ≤ sqNorm (x - y) := by
      simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (x.2 - y.2)]
    exact Real.abs_le_sqrt this
  have s10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  rw [e, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_mul]
  have nu := norm2_nonneg u
  have nv := norm2_nonneg v
  have nxy := norm2_nonneg (x - y)
  have prod : |u.1 + 3 * u.2| * |v.1 + 3 * v.2| ≤ 10 * (norm2 u * norm2 v) := by
    calc _ ≤ (Real.sqrt 10 * norm2 u) * (Real.sqrt 10 * norm2 v) :=
          mul_le_mul (cs u) (cs v) (abs_nonneg _) (by positivity)
      _ = (Real.sqrt 10 * Real.sqrt 10) * (norm2 u * norm2 v) := by ring
      _ = 10 * (norm2 u * norm2 v) := by rw [s10]
  have kk : |1 / (1 + 9 * x.1) - 1 / (1 + 9 * y.1)| ≤ 9 * norm2 (x - y) :=
    k.trans (by linarith)
  calc |1 / (1 + 9 * x.1) - 1 / (1 + 9 * y.1)| / 64 * (|u.1 + 3 * u.2| * |v.1 + 3 * v.2|)
      ≤ 9 * norm2 (x - y) / 64 * (10 * (norm2 u * norm2 v)) :=
        mul_le_mul (div_le_div_of_nonneg_right kk (by norm_num)) prod
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = 45 / 32 * norm2 (x - y) * norm2 u * norm2 v := by ring

/-- Joint convexity of the two-cell action density on `x₁ ≥ 0`. -/
theorem edge_convex {x y u w : Coord} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hab : α + β = 1) :
    edgeMetric.energy (α • x + β • y) (α • u + β • w) ≤
      α * edgeMetric.energy x u + β * edgeMetric.energy y w := by
  simp only [edgeMetric_energy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  set M₁ := 64 * (1 + 9 * x.1)
  set M₂ := 64 * (1 + 9 * y.1)
  have h₁ : 0 < M₁ := by positivity
  have h₂ : 0 < M₂ := by positivity
  have den : 64 * (1 + 9 * (α * x.1 + β * y.1)) = α * M₁ + β * M₂ := by
    simp only [M₁, M₂]
    linear_combination (-64) * hab
  set a := u.1 + 3 * u.2
  set b := w.1 + 3 * w.2
  have num : α * u.1 + β * w.1 + 3 * (α * u.2 + β * w.2) = α * a + β * b := by
    simp only [a, b]
    ring
  rw [den, num]
  have hM : 0 < α * M₁ + β * M₂ := by
    rcases hα.lt_or_eq with h | h
    · positivity
    · rw [← h, zero_mul, zero_add]
      rw [← h, zero_add] at hab
      rw [hab, one_mul]
      exact h₂
  have persp : (α * a + β * b) ^ 2 / (α * M₁ + β * M₂) ≤ α * (a ^ 2 / M₁) + β * (b ^ 2 / M₂) := by
    rw [div_le_iff₀ hM]
    have key : (α * a + β * b) ^ 2 * (M₁ * M₂) ≤
        (α * a ^ 2 * M₂ + β * b ^ 2 * M₁) * (α * M₁ + β * M₂) := by
      nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (a * M₂ - b * M₁))]
    have e : (α * (a ^ 2 / M₁) + β * (b ^ 2 / M₂)) * (α * M₁ + β * M₂) =
        (α * a ^ 2 * M₂ + β * b ^ 2 * M₁) * (α * M₁ + β * M₂) / (M₁ * M₂) := by
      field_simp
    rw [e, le_div_iff₀ (mul_pos h₁ h₂)]
    exact key
  have quad : ((α * u.1 + β * w.1) ^ 2 + (α * u.2 + β * w.2) ^ 2) / 64 ≤
      α * ((u.1 ^ 2 + u.2 ^ 2) / 64) + β * ((w.1 ^ 2 + w.2 ^ 2) / 64) := by
    have hb : β = 1 - α := by linarith
    subst hb
    nlinarith [mul_nonneg hα hβ, mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u.1 - w.1)),
      mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u.2 - w.2))]
  linarith

/-- Rates of a linear combination where both paths are differentiable. -/
theorem rate_combo {r c : ℝ → Coord} {t : ℝ} (α β : ℝ)
    (h₁ : DifferentiableAt ℝ (fun u => (r u).1) t) (h₂ : DifferentiableAt ℝ (fun u => (r u).2) t)
    (k₁ : DifferentiableAt ℝ (fun u => (c u).1) t) (k₂ : DifferentiableAt ℝ (fun u => (c u).2) t) :
    rate (fun u => α • r u + β • c u) t = α • rate r t + β • rate c t := by
  have e₁ : (fun u => (α • r u + β • c u).1) = fun u => α * (r u).1 + β * (c u).1 := by
    funext u
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e₂ : (fun u => (α • r u + β • c u).2) = fun u => α * (r u).2 + β * (c u).2 := by
    funext u
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  simp only [rate]
  rw [e₁, e₂]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact ((h₁.hasDerivAt.const_mul α).add (k₁.hasDerivAt.const_mul β)).deriv
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact ((h₂.hasDerivAt.const_mul α).add (k₂.hasDerivAt.const_mul β)).deriv

/-- For `edgeMetric`, `a < b` and `l ∈ [0, 1]`, mixing two admissible paths on `[a, b]` in the
unit square, the second with coordinates differentiable everywhere, gives an admissible path in
any `K' ⊆ unitSquare` containing the mixture on `[a, b]`, at cost at most the mixed cost. -/
theorem combo_admissible {r c : ℝ → Coord} {a b : ℝ} (hab : a < b)
    (hr : Admissible edgeMetric unitSquare a b r) (hc : Admissible edgeMetric unitSquare a b c)
    (hcd : ∀ t, DifferentiableAt ℝ (fun u => (c u).1) t ∧ DifferentiableAt ℝ (fun u => (c u).2) t)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) {K' : Set Coord} (hK' : K' ⊆ unitSquare)
    (mem : ∀ t ∈ Icc a b, (1 - l) • r t + l • c t ∈ K') :
    Admissible edgeMetric K' a b (fun t => (1 - l) • r t + l • c t) ∧
      edgeMetric.action (fun t => (1 - l) • r t + l • c t) a b ≤
        (1 - l) * edgeMetric.action r a b + l * edgeMetric.action c a b := by
  set ρ : ℝ → Coord := fun t => (1 - l) • r t + l • c t
  have hG := elliptic_mono edge_elliptic hK'
  have ac : AC ρ a b := ⟨(hr.ac.first.const_mul (1 - l)).fun_add (hc.ac.first.const_mul l),
    (hr.ac.second.const_mul (1 - l)).fun_add (hc.ac.second.const_mul l)⟩
  have uI : uIcc a b = Icc a b := uIcc_of_le hab.le
  have rates : ∀ᵐ t ∂volume.restrict (Ioc a b), rate ρ t = (1 - l) • rate r t + l • rate c t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hr.ac.first.ae_differentiableAt, hr.ac.second.ae_differentiableAt]
      with t d₁ d₂ ht
    have hu : t ∈ uIcc a b := uI ▸ Ioc_subset_Icc_self ht
    exact rate_combo (1 - l) l (d₁ hu) (d₂ hu) (hcd t).1 (hcd t).2
  have forward : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ (rate ρ t).1 ∧ 0 ≤ (rate ρ t).2 := by
    filter_upwards [rates, hr.forward, hc.forward] with t h f₁ f₂
    rw [h]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> nlinarith [f₁.1, f₁.2, f₂.1, f₂.2]
  have bound : ∀ᵐ t ∂volume.restrict (Ioc a b), edgeMetric.energy (ρ t) (rate ρ t) ≤
      (1 - l) * edgeMetric.energy (r t) (rate r t) + l * edgeMetric.energy (c t) (rate c t) := by
    rw [ae_restrict_iff' measurableSet_Ioc] at rates ⊢
    filter_upwards [rates] with t h ht
    rw [h ht]
    exact edge_convex (hr.mem t (Ioc_subset_Icc_self ht)).1.1
      (hc.mem t (Ioc_subset_Icc_self ht)).1.1 (by linarith) hl₀ (by ring)
  have cont : ContinuousOn ρ (Icc a b) := by
    have := ac_continuousOn ac
    rwa [uI] at this
  have meas := energy_aestronglyMeasurable hG cont mem
  have nonneg : ∀ t ∈ Ioc a b, 0 ≤ edgeMetric.energy (ρ t) (rate ρ t) := fun t ht =>
    hG.energy_nonneg (mem t (Ioc_subset_Icc_self ht)) _
  have dom : IntegrableOn (fun t => (1 - l) * edgeMetric.energy (r t) (rate r t) +
      l * edgeMetric.energy (c t) (rate c t)) (Ioc a b) :=
    (hr.finite.const_mul _).add (hc.finite.const_mul _)
  have finite : IntegrableOn (fun t => edgeMetric.energy (ρ t) (rate ρ t)) (Ioc a b) := by
    refine dom.mono' meas ?_
    filter_upwards [bound, ae_restrict_mem measurableSet_Ioc] with t h ht
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg t ht)]
    exact h
  refine ⟨⟨ac, mem, forward, finite, hab.le⟩, ?_⟩
  simp only [SlabMetric.action]
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hr.finite.const_mul _) (hc.finite.const_mul _)]
  exact integral_mono_ae finite dom bound

/-- For `a ≤ b`, a path constant on `[a, b]` has zero action there. -/
theorem action_stationary {G : SlabMetric} {r : ℝ → Coord} {a b : ℝ} {x : Coord} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, r t = x) : G.action r a b = 0 := by
  simp only [SlabMetric.action]
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => 0) fun t ht => ?_]
  · simp
  have e₁ : (fun u => (r u).1) =ᶠ[𝓝 t] fun _ => x.1 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [h u (Ioo_subset_Icc_self hu)]
  have e₂ : (fun u => (r u).2) =ᶠ[𝓝 t] fun _ => x.2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [h u (Ioo_subset_Icc_self hu)]
  simp only [rate, e₁.deriv_eq, e₂.deriv_eq, deriv_const, SlabMetric.energy, SlabMetric.form]
  ring

/-- The bottom-edge minimizer of `edge_minimizer_kink` in the slab vocabulary on `[0, 1]`. -/
theorem edge_route : ∃ r : ℝ → Coord, ∃ t₀ ∈ Ioo (0 : ℝ) (1 / 2), ∃ x₀ : ℝ, 0 < x₀ ∧
    Admissible edgeMetric unitSquare 0 1 r ∧ r 0 = (0, 0) ∧ r t₀ = (x₀, 0) ∧
    (∀ t ∈ Icc (1 / 2 : ℝ) 1, r t = (1, 1)) ∧
    (∀ ρ, Admissible edgeMetric unitSquare 0 1 ρ → ρ 0 = (0, 0) → ρ (1 / 2) = (1, 1) →
      edgeMetric.action r 0 1 ≤ edgeMetric.action ρ 0 1) ∧
    (∀ ρ, Admissible edgeMetric unitSquare 0 1 ρ → ρ 0 = (0, 0) → ρ (1 / 2) = (1, 1) →
      edgeMetric.action ρ 0 1 ≤ edgeMetric.action r 0 1 → ∀ t ∈ Icc (0 : ℝ) 1, ρ t = r t) := by
  obtain ⟨s, -, x₀, hx₀, t₀, ht₀, r, ⟨-, ac, r0, -, states, fw, hit, -, fin⟩, minimal, ride, rx, -,
    rise, -, h, hroute⟩ := StopCalibration.Boundary.edge_minimizer_kink
  have fe : ∀ ρ : ℝ → Coord, (fun t => edgeMetric.energy (ρ t) (rate ρ t)) = fun t =>
      ((rate ρ t).1 ^ 2 + (rate ρ t).2 ^ 2) / 64 +
        ((rate ρ t).1 + 3 * (rate ρ t).2) ^ 2 / (64 * (1 + 9 * (ρ t).1)) :=
    fun ρ => funext fun t => edgeMetric_energy _ _
  have act : ∀ ρ : ℝ → Coord, edgeMetric.action ρ 0 1 = ∫ t in (0 : ℝ)..1,
      (((rate ρ t).1 ^ 2 + (rate ρ t).2 ^ 2) / 64 +
        ((rate ρ t).1 + 3 * (rate ρ t).2) ^ 2 / (64 * (1 + 9 * (ρ t).1))) := fun ρ => by
    simp only [SlabMetric.action, edgeMetric_energy]
  have adm : Admissible edgeMetric unitSquare 0 1 r :=
    ⟨ac, states, fw, by rw [fe]; exact fin, zero_le_one⟩
  have half : r (1 / 2) = (1, 1) := by
    have m := states (1 / 2) ⟨by norm_num, by norm_num⟩
    exact Prod.ext (by linarith [m.1.2, m.2.2]) (by linarith [m.1.2, m.2.2])
  have tail : ∀ t ∈ Icc (1 / 2 : ℝ) 1, r t = (1, 1) := by
    intro t ht
    have mono := admissible_monotone adm (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 ht.2
    have m := states t ⟨by linarith [ht.1], ht.2⟩
    rw [half] at mono
    exact Prod.ext (le_antisymm m.1.2 mono.1) (le_antisymm m.2.2 mono.2)
  have contact : ∀ ρ : ℝ → Coord, ρ (1 / 2) = (1, 1) → (ρ (1 / 2)).1 + (ρ (1 / 2)).2 = 2 :=
    fun ρ hh => by rw [hh]; norm_num
  refine ⟨r, t₀, ht₀, x₀, hx₀.1, adm, r0, ?_, tail, fun ρ hρ h0 hh => ?_, fun ρ hρ h0 hh hle => ?_⟩
  · rw [← rx, ← ride t₀ ⟨ht₀.1.le, le_rfl⟩]
  · rw [act, act]
    exact minimal ρ hρ.ac h0 hρ.mem hρ.forward (contact ρ hh) (by rw [← fe]; exact hρ.finite)
  · rw [hroute]
    refine StopCalibration.Boundary.edge_unique rise h hρ.ac h0 hρ.mem hρ.forward (contact ρ hh)
      (by rw [← fe]; exact hρ.finite) ?_
    rw [← hroute, ← act, ← act]
    exact hle

/-- Let `r` be admissible on `[0, 1]` in the unit square with `r 0 = (0, 0)` and `r = (1, 1)` on
`[1/2, 1]`. A slab path on `[0, 1/2]` in the unit square from `(0, 0)` to `(1, 1)`, continued by
`r` after `1/2`, is admissible on `[0, 1]` with the same action. -/
theorem edge_extend {r : ℝ → Coord} (hr : Admissible edgeMetric unitSquare 0 1 r)
    (r0 : r 0 = (0, 0)) (tail : ∀ t ∈ Icc (1 / 2 : ℝ) 1, r t = (1, 1)) {ρ : ℝ → Coord}
    (hρ : Admissible edgeMetric unitSquare 0 (1 / 2) ρ) (h0 : ρ 0 = (0, 0))
    (hh : ρ (1 / 2) = (1, 1)) :
    Admissible edgeMetric unitSquare 0 1 (replace r ρ 0 (1 / 2)) ∧
      replace r ρ 0 (1 / 2) 0 = (0, 0) ∧ replace r ρ 0 (1 / 2) (1 / 2) = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), replace r ρ 0 (1 / 2) t = ρ t) ∧
      edgeMetric.action (replace r ρ 0 (1 / 2)) 0 1 = edgeMetric.action ρ 0 (1 / 2) := by
  have half : r (1 / 2) = (1, 1) := tail _ ⟨le_rfl, by norm_num⟩
  have s0 : ρ 0 = r 0 := h0.trans r0.symm
  obtain ⟨adm, split⟩ := hr.splice hρ le_rfl (by norm_num) (by norm_num) s0 (hh.trans half.symm)
  have mid : ∀ t ∈ Icc (0 : ℝ) (1 / 2), replace r ρ 0 (1 / 2) t = ρ t :=
    fun t ht => replace_mid ht.1 ht.2 s0
  refine ⟨adm, by rw [mid 0 ⟨le_rfl, by norm_num⟩, h0], by rw [mid _ ⟨by norm_num, le_rfl⟩, hh],
    mid, ?_⟩
  rw [split, action_stationary (by norm_num) tail]
  simp [SlabMetric.action]

/-- **X6, closedness is needed.** `edgeSet`, the unit square without the points `(x₁, 0)` with
`x₁ ≠ 0`, is convex and not closed, and its closure is the unit square, on which the two-cell
metric is elliptic (`λ = 1/64`, `Λ = 11/64`) and `45/32`-Lipschitz. On `[0, 1/2]` from `(0, 0)` to
`(1, 1)`, both in `edgeSet`, the closure has a slab minimizer of action `m`; every admissible path
in `edgeSet` costs more than `m`, and for every `ε > 0` one costs less than `m + ε` and has
`x₂ > 0` on `(0, 1/2]`. -/
theorem closed_needed :
    Convex ℝ edgeSet ∧ ¬ IsClosed edgeSet ∧ closure edgeSet = unitSquare ∧
      Elliptic edgeMetric (closure edgeSet) (1 / 64) (11 / 64) ∧
      LipschitzMetric edgeMetric (closure edgeSet) (45 / 32) ∧
      ((0 : ℝ), (0 : ℝ)) ∈ edgeSet ∧ ((1 : ℝ), (1 : ℝ)) ∈ edgeSet ∧
      ∃ m : ℝ, (∃ r, Minimizer edgeMetric (closure edgeSet) 0 (1 / 2) r ∧ r 0 = (0, 0) ∧
          r (1 / 2) = (1, 1) ∧ edgeMetric.action r 0 (1 / 2) = m) ∧
        (∀ ρ, Admissible edgeMetric edgeSet 0 (1 / 2) ρ → ρ 0 = (0, 0) → ρ (1 / 2) = (1, 1) →
          m < edgeMetric.action ρ 0 (1 / 2)) ∧
        ∀ ε > 0, ∃ ρ, Admissible edgeMetric edgeSet 0 (1 / 2) ρ ∧ ρ 0 = (0, 0) ∧
          ρ (1 / 2) = (1, 1) ∧ (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < (ρ t).2) ∧
          edgeMetric.action ρ 0 (1 / 2) < m + ε := by
  rw [closure_edgeSet]
  obtain ⟨r, t₀, ht₀, x₀, hx₀, adm, r0, rt₀, tail, minimal, unique⟩ := edge_route
  have half : r (1 / 2) = (1, 1) := tail _ ⟨le_rfl, by norm_num⟩
  have sub : Admissible edgeMetric unitSquare 0 (1 / 2) r :=
    adm.sub le_rfl (by norm_num) (by norm_num)
  set m := edgeMetric.action r 0 (1 / 2)
  have whole : edgeMetric.action r 0 1 = m := by
    have i₁ := energy_intervalIntegrable (by norm_num) sub
    have i₂ := energy_intervalIntegrable (by norm_num)
      (adm.sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl)
    have := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
    simp only [SlabMetric.action] at this ⊢
    rw [← this]
    have z := action_stationary (G := edgeMetric) (by norm_num) tail
    simp only [SlabMetric.action] at z
    rw [z, add_zero]
    rfl
  have minR : Minimizer edgeMetric unitSquare 0 (1 / 2) r := by
    refine ⟨sub, fun ρ hρ h0 hh => ?_⟩
    obtain ⟨a, e0, eh, -, eact⟩ := edge_extend adm r0 tail hρ (h0.trans r0) (hh.trans half)
    have := minimal _ a e0 eh
    rwa [eact, whole] at this
  have p0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have p1 : ((1 : ℝ), (1 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨edgeSet_convex, edgeSet_not_closed, rfl, edge_elliptic, edge_lipschitz,
    ⟨p0, fun _ => rfl⟩, ⟨p1, fun h => absurd h one_ne_zero⟩, m, ⟨r, minR, r0, half, rfl⟩, ?_, ?_⟩
  · intro ρ hρ h0 hh
    by_contra hle
    replace hle := not_lt.1 hle
    obtain ⟨a, e0, eh, eq, eact⟩ := edge_extend adm r0 tail (hρ.mono_set edgeSet_subset) h0 hh
    have := unique _ a e0 eh (by rw [eact, whole]; exact hle) t₀ ⟨ht₀.1.le, by linarith [ht₀.2]⟩
    rw [eq t₀ ⟨ht₀.1.le, ht₀.2.le⟩, rt₀] at this
    have mem := hρ.mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩
    rw [this] at mem
    exact hx₀.ne' (mem.2 rfl)
  · intro ε hε
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    set c := chord ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) 0 (1 / 2)
    obtain ⟨hc, -⟩ := chord_admissible edge_elliptic unitSquare_convex p0 p1
      ⟨zero_le_one, zero_le_one⟩ hh
    have c0 : c 0 = (0, 0) := chord_left _ _
    have ch : c (1 / 2) = (1, 1) := chord_right _ _ hh
    have hcd : ∀ t, DifferentiableAt ℝ (fun u => (c u).1) t ∧
        DifferentiableAt ℝ (fun u => (c u).2) t := fun t =>
      ⟨(chord_hasDerivAt₁ _ _ _ _ t).differentiableAt,
        (chord_hasDerivAt₂ _ _ _ _ t).differentiableAt⟩
    set A := edgeMetric.action c 0 (1 / 2)
    have hAm : m ≤ A := minR.minimal c hc (c0.trans r0.symm) (ch.trans half.symm)
    set l := min 1 (ε / (A - m + 1))
    have hl₀ : 0 < l := lt_min one_pos (div_pos hε (by linarith))
    have hl₁ : l ≤ 1 := min_le_left _ _
    have c2 : ∀ t, (c t).2 = t / (1 / 2) := fun t => by simp [c, chord]
    have mem : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (1 - l) • r t + l • c t ∈ edgeSet := by
      intro t ht
      refine ⟨unitSquare_convex (sub.mem t ht) (hc.mem t ht) (by linarith) hl₀.le (by ring),
        fun h => ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      have r2 := (sub.mem t ht).2.1
      rw [c2] at h
      have t0 : t = 0 := by
        by_contra hne
        have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
        have : t / (1 / 2) = 2 * t := by ring
        rw [this] at h
        nlinarith [mul_pos hl₀ htp, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - l) r2]
      rw [t0, r0, c0]
      ring
    obtain ⟨adm', cost⟩ := combo_admissible hh sub hc hcd hl₀.le hl₁ edgeSet_subset mem
    refine ⟨_, adm', ?_, ?_, fun t ht => ?_, ?_⟩
    · show (1 - l) • r 0 + l • c 0 = (0, 0)
      rw [r0, c0]
      ext <;> simp
    · show (1 - l) • r (1 / 2) + l • c (1 / 2) = (1, 1)
      rw [half, ch]
      ext <;> simp
    · show 0 < ((1 - l) • r t + l • c t).2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, c2]
      have r2 := (sub.mem t (Ioc_subset_Icc_self ht)).2.1
      have : 0 < t / (1 / 2) := div_pos ht.1 hh
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - l) r2, mul_pos hl₀ this]
    have hlA : l * (A - m) < ε := by
      have h₁ : l * (A - m) ≤ ε / (A - m + 1) * (A - m) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      have h₂ : ε / (A - m + 1) * (A - m) < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
