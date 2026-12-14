import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CornerDominance
import Navier.Semantics.MeanOscillation

/-! # Slab paths, metrics and minimizers

A metric is `G(x) = [[g₁₁, g₁₂], [g₁₂, g₂₂]](x)` with action density `f(x, v) = vᵀ G(x) v`.
`Elliptic G K λ Λ` asks `λ |v|² ≤ f(x, v) ≤ Λ |v|²` on `K`, `λ > 0`, with coefficients continuous
on `K`. A path on the slab `[a, b]`, `a ≤ b`, is admissible in `K` when it is absolutely
continuous, stays in `K`, has forward rates almost everywhere and integrable action; rates are
`rate r` of the landed class, the coordinatewise `deriv`, which is the classical derivative wherever
that exists. A slab minimizer has least action among admissible paths with its endpoints.

The landed class embeds: `PotentialLower.action cells` is the energy of `cellMetric cells`, and a
path absolutely continuous on `[0, T]` with states in `K`, forward rates and integrable landed
action is admissible in `K` for `cellMetric cells` on every slab `[a, b] ⊆ [0, T]`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-- A symmetric metric `[[g₁₁, g₁₂], [g₁₂, g₂₂]]` on the plane. -/
structure SlabMetric where
  g₁₁ : Coord → ℝ
  g₁₂ : Coord → ℝ
  g₂₂ : Coord → ℝ

namespace SlabMetric

/-- `uᵀ G(x) v`. -/
def form (G : SlabMetric) (x u v : Coord) : ℝ :=
  G.g₁₁ x * u.1 * v.1 + G.g₁₂ x * (u.1 * v.2 + u.2 * v.1) + G.g₂₂ x * u.2 * v.2

/-- The action density `f(x, v) = vᵀ G(x) v`. -/
def energy (G : SlabMetric) (x v : Coord) : ℝ := G.form x v v

/-- Action of `r` on `[a, b]`, with `rate r`, the coordinatewise `deriv`, as rates. -/
def action (G : SlabMetric) (r : ℝ → Coord) (a b : ℝ) : ℝ := ∫ t in a..b, G.energy (r t) (rate r t)

theorem energy_smul (G : SlabMetric) (x : Coord) (k : ℝ) (v : Coord) :
    G.energy x (k • v) = k ^ 2 * G.energy x v := by
  simp only [energy, form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end SlabMetric

/-- `λ |v|² ≤ vᵀ G(x) v ≤ Λ |v|²` on `K`, `λ > 0`, coefficients continuous on `K`. -/
structure Elliptic (G : SlabMetric) (K : Set Coord) (lam Lam : ℝ) : Prop where
  pos : 0 < lam
  lower : ∀ x ∈ K, ∀ v, lam * sqNorm v ≤ G.energy x v
  upper : ∀ x ∈ K, ∀ v, G.energy x v ≤ Lam * sqNorm v
  cont₁₁ : ContinuousOn G.g₁₁ K
  cont₁₂ : ContinuousOn G.g₁₂ K
  cont₂₂ : ContinuousOn G.g₂₂ K

/-- Admissible on the slab `[a, b]`, `a ≤ b`, in `K`. -/
structure Admissible (G : SlabMetric) (K : Set Coord) (a b : ℝ) (r : ℝ → Coord) : Prop where
  ac : AC r a b
  mem : ∀ t ∈ Icc a b, r t ∈ K
  forward : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2
  finite : IntegrableOn (fun t => G.energy (r t) (rate r t)) (Ioc a b)
  ordered : a ≤ b

/-- Least action among admissible paths on `[a, b]` with the same endpoints. -/
structure Minimizer (G : SlabMetric) (K : Set Coord) (a b : ℝ) (r : ℝ → Coord) : Prop where
  admissible : Admissible G K a b r
  minimal : ∀ ρ, Admissible G K a b ρ → ρ a = r a → ρ b = r b → G.action r a b ≤ G.action ρ a b

/-! ## Basic facts -/

theorem sqNorm_nonneg (v : Coord) : 0 ≤ sqNorm v := by
  simp only [sqNorm]
  positivity

theorem Elliptic.energy_nonneg {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {x : Coord} (hx : x ∈ K) (v : Coord) : 0 ≤ G.energy x v :=
  (mul_nonneg hG.pos.le (sqNorm_nonneg v)).trans (hG.lower x hx v)

theorem ac_continuousOn {r : ℝ → Coord} {a b : ℝ} (hr : AC r a b) :
    ContinuousOn r (uIcc a b) :=
  hr.first.continuousOn.prodMk hr.second.continuousOn

/-- For a metric elliptic on `K`, measurability of the action density along a path continuous on
`[a, b]` with values in `K`. -/
theorem energy_aestronglyMeasurable {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ}
    (hc : ContinuousOn r (Icc a b)) (hm : ∀ t ∈ Icc a b, r t ∈ K) :
    AEStronglyMeasurable (fun t => G.energy (r t) (rate r t)) (volume.restrict (Ioc a b)) := by
  have sub : volume.restrict (Ioc a b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have coef (g : Coord → ℝ) (hg : ContinuousOn g K) :
      AEStronglyMeasurable (fun t => g (r t)) (volume.restrict (Ioc a b)) :=
    ((hg.comp hc hm).aestronglyMeasurable measurableSet_Icc).mono_measure sub
  have d₁ : AEStronglyMeasurable (fun t => (rate r t).1) (volume.restrict (Ioc a b)) :=
    (measurable_deriv _).aestronglyMeasurable
  have d₂ : AEStronglyMeasurable (fun t => (rate r t).2) (volume.restrict (Ioc a b)) :=
    (measurable_deriv _).aestronglyMeasurable
  simp only [SlabMetric.energy, SlabMetric.form]
  exact (((coef _ hG.cont₁₁).mul d₁).mul d₁).add (((coef _ hG.cont₁₂).mul
    ((d₁.mul d₂).add (d₂.mul d₁))).add (((coef _ hG.cont₂₂).mul d₂).mul d₂)) |>.congr
    (ae_of_all _ fun t => by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- Rates of an admissible path for a metric elliptic on `K` are square integrable. -/
theorem Admissible.rate_sq {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ} (hab : a ≤ b)
    (hr : Admissible G K a b r) :
    IntervalIntegrable (fun t => (rate r t).1 ^ 2) volume a b ∧
      IntervalIntegrable (fun t => (rate r t).2 ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have bound := hr.finite.const_mul (1 / lam)
  have pt : ∀ t ∈ Ioc a b, (rate r t).1 ^ 2 + (rate r t).2 ^ 2 ≤
      1 / lam * G.energy (r t) (rate r t) := by
    intro t ht
    have := hG.lower _ (hr.mem t (Ioc_subset_Icc_self ht)) (rate r t)
    rw [sqNorm] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hG.pos]
    linarith
  constructor
  · refine bound.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [pt t ht, sq_nonneg (rate r t).2]
  · refine bound.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [pt t ht, sq_nonneg (rate r t).1]

/-- Forward rates make the increment nonnegative. -/
theorem Admissible.increment_nonneg {G : SlabMetric} {K : Set Coord} {r : ℝ → Coord} {a b : ℝ}
    (hab : a ≤ b) (hr : Admissible G K a b r) :
    0 ≤ (r b).1 - (r a).1 ∧ 0 ≤ (r b).2 - (r a).2 := by
  rw [← hr.ac.first.integral_deriv_eq_sub, ← hr.ac.second.integral_deriv_eq_sub]
  have f := hr.forward
  rw [ae_restrict_iff' measurableSet_Ioc] at f
  constructor
  · refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [f, (volume : Measure ℝ).ae_ne a] with t ht hta htI
    exact (ht ⟨lt_of_le_of_ne htI.1 (Ne.symm hta), htI.2⟩).1
  · refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [f, (volume : Measure ℝ).ae_ne a] with t ht hta htI
    exact (ht ⟨lt_of_le_of_ne htI.1 (Ne.symm hta), htI.2⟩).2

/-! ## Chords -/

/-- The affine path from `p` at time `a` to `q` at time `b`. -/
def chord (p q : Coord) (a b t : ℝ) : Coord :=
  (p.1 + (t - a) / (b - a) * (q.1 - p.1), p.2 + (t - a) / (b - a) * (q.2 - p.2))

theorem chord_left (p q : Coord) {a b : ℝ} : chord p q a b a = p := by
  simp [chord]

theorem chord_right (p q : Coord) {a b : ℝ} (hab : a < b) : chord p q a b b = q := by
  simp only [chord, div_self (sub_pos.2 hab).ne', one_mul]
  ext <;> simp

theorem chord_hasDerivAt₁ (p q : Coord) (a b t : ℝ) :
    HasDerivAt (fun u => (chord p q a b u).1) ((q.1 - p.1) / (b - a)) t :=
  ((((hasDerivAt_id t).sub_const a).div_const (b - a)).mul_const (q.1 - p.1)).const_add
    p.1 |>.congr_deriv (by simp; ring)

theorem chord_hasDerivAt₂ (p q : Coord) (a b t : ℝ) :
    HasDerivAt (fun u => (chord p q a b u).2) ((q.2 - p.2) / (b - a)) t :=
  ((((hasDerivAt_id t).sub_const a).div_const (b - a)).mul_const (q.2 - p.2)).const_add
    p.2 |>.congr_deriv (by simp; ring)

/-- The rate of a chord is its constant velocity. -/
theorem rate_chord (p q : Coord) (a b t : ℝ) :
    rate (chord p q a b) t = ((q.1 - p.1) / (b - a), (q.2 - p.2) / (b - a)) := by
  simp only [rate]
  rw [(chord_hasDerivAt₁ p q a b t).deriv, (chord_hasDerivAt₂ p q a b t).deriv]

theorem chord_mem {K : Set Coord} (hK : Convex ℝ K) {p q : Coord} (hp : p ∈ K) (hq : q ∈ K)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) : chord p q a b t ∈ K := by
  set θ := (t - a) / (b - a)
  have h0 : 0 ≤ θ := div_nonneg (by linarith [ht.1]) (by linarith)
  have h1 : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith [ht.2])
  have := hK hp hq (by linarith : 0 ≤ 1 - θ) h0 (by ring)
  convert this using 1
  ext <;> simp only [chord, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, θ] <;> ring

theorem chord_ac (p q : Coord) {a b : ℝ} (hab : a ≤ b) : AC (chord p q a b) a b := by
  refine ActiveControls.Lipschitz.ac ?_ hab
  obtain ⟨K₁, h₁⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := a) (b := b)
    (f' := fun _ => (q.1 - p.1) / (b - a)) (fun t _ => chord_hasDerivAt₁ p q a b t)
    continuousOn_const
  obtain ⟨K₂, h₂⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := a) (b := b)
    (f' := fun _ => (q.2 - p.2) / (b - a)) (fun t _ => chord_hasDerivAt₂ p q a b t)
    continuousOn_const
  exact ⟨max K₁ K₂, h₁.weaken (le_max_left _ _), h₂.weaken (le_max_right _ _)⟩

/-- For a metric elliptic on a convex `K` and `a < b`, a chord between points `p ≤ q` of `K` is
admissible on `[a, b]`, and its action is at most `Λ |q - p|² / (b - a)`. -/
theorem chord_admissible {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) (hK : Convex ℝ K) {p q : Coord} (hp : p ∈ K) (hq : q ∈ K)
    (hpq : p.1 ≤ q.1 ∧ p.2 ≤ q.2) {a b : ℝ} (hab : a < b) :
    Admissible G K a b (chord p q a b) ∧
      G.action (chord p q a b) a b ≤ Lam * sqNorm (q - p) / (b - a) := by
  have mem := fun t (ht : t ∈ Icc a b) => chord_mem hK hp hq hab ht
  have meas := energy_aestronglyMeasurable hG
    ((ac_continuousOn (chord_ac p q hab.le)).mono (by rw [uIcc_of_le hab.le])) mem
  set c : Coord := ((q.1 - p.1) / (b - a), (q.2 - p.2) / (b - a))
  have bound : ∀ t ∈ Ioc a b, G.energy (chord p q a b t) (rate (chord p q a b) t) ≤
      Lam * sqNorm c := by
    intro t ht
    rw [rate_chord]
    exact hG.upper _ (mem t (Ioc_subset_Icc_self ht)) _
  have nonneg : ∀ t ∈ Ioc a b, 0 ≤ G.energy (chord p q a b t) (rate (chord p q a b) t) :=
    fun t ht => hG.energy_nonneg (mem t (Ioc_subset_Icc_self ht)) _
  have finite : IntegrableOn (fun t => G.energy (chord p q a b t) (rate (chord p q a b) t))
      (Ioc a b) := by
    refine Integrable.mono' (integrableOn_const (C := Lam * sqNorm c)
      (by simp [Real.volume_Ioc])) meas ((ae_restrict_iff' measurableSet_Ioc).2
        (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg t ht)]
    exact bound t ht
  refine ⟨⟨chord_ac p q hab.le, mem, ae_of_all _ fun t => ?_, finite, hab.le⟩, ?_⟩
  · rw [rate_chord]
    exact ⟨div_nonneg (by linarith [hpq.1]) (by linarith),
      div_nonneg (by linarith [hpq.2]) (by linarith)⟩
  · calc G.action (chord p q a b) a b ≤ ∫ _ in a..b, Lam * sqNorm c := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le ?_ intervalIntegrable_const
            fun t ht => bound t (Ioo_subset_Ioc_self ht)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
          exact finite
      _ = Lam * sqNorm (q - p) / (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          simp only [sqNorm, c, Prod.fst_sub, Prod.snd_sub]
          field_simp [(sub_pos.2 hab).ne']

/-! ## The landed class -/

section Landed

variable {ι : Type*} [Fintype ι]

/-- The metric `Σ Sᵢ / mᵢ(x)` displayed by landed cells. -/
def cellMetric (cells : ι → Cell) : SlabMetric :=
  ⟨CornerDominance.g11 cells, CornerDominance.g12 cells, CornerDominance.g22 cells⟩

/-- The landed action density is the energy of the cell metric. -/
theorem cellMetric_energy (cells : ι → Cell) (x v : Coord) :
    (cellMetric cells).energy x v = PotentialLower.action cells x v := by
  rw [CornerDominance.action_expand]
  simp only [cellMetric, SlabMetric.energy, SlabMetric.form]
  ring

/-- A path absolutely continuous on `[0, T]` with states in `K`, forward rates and integrable
landed action is admissible in `K` for the cell metric on every slab `[a, b] ⊆ [0, T]`. -/
theorem landed_admissible {cells : ι → Cell} {K : Set Coord} {r : ℝ → Coord} {T a b : ℝ}
    (hr : AC r 0 T) (mem : ∀ t ∈ Icc (0 : ℝ) T, r t ∈ K)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => PotentialLower.action cells (r t) (rate r t)) (Ioc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : Admissible (cellMetric cells) K a b r := by
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have subIoc : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha hb
  refine ⟨PotentialLower.AC.mono hr ?_, fun t ht => mem t (sub ht), ?_, ?_, hab⟩
  · rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact sub
  · exact ae_restrict_of_ae_restrict_of_subset subIoc forward
  · simp only [cellMetric_energy]
    exact finite.mono_set subIoc

end Landed

/-! ## Metric length and Cauchy and Schwarz -/

/-- Metric speed `√(vᵀ G v)` along `r`. -/
def speed (G : SlabMetric) (r : ℝ → Coord) (t : ℝ) : ℝ := Real.sqrt (G.energy (r t) (rate r t))

/-- Metric length of `r` on `[a, b]`. -/
def length (G : SlabMetric) (r : ℝ → Coord) (a b : ℝ) : ℝ := ∫ t in a..b, speed G r t

section Length

variable {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ} {r : ℝ → Coord} {a b : ℝ}

theorem speed_nonneg (t : ℝ) : 0 ≤ speed G r t := Real.sqrt_nonneg _

theorem speed_sq (hG : Elliptic G K lam Lam) (hr : Admissible G K a b r) {t : ℝ}
    (ht : t ∈ Icc a b) : speed G r t ^ 2 = G.energy (r t) (rate r t) :=
  Real.sq_sqrt (hG.energy_nonneg (hr.mem t ht) _)

theorem energy_intervalIntegrable (hab : a ≤ b) (hr : Admissible G K a b r) :
    IntervalIntegrable (fun t => G.energy (r t) (rate r t)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hr.finite

theorem speed_sq_intervalIntegrable (hG : Elliptic G K lam Lam) (hab : a ≤ b)
    (hr : Admissible G K a b r) :
    IntervalIntegrable (fun t => speed G r t ^ 2) volume a b := by
  refine (energy_intervalIntegrable hab hr).congr ?_
  rw [uIoc_of_le hab]
  exact fun t ht => (speed_sq hG hr (Ioc_subset_Icc_self ht)).symm

theorem speed_intervalIntegrable (hG : Elliptic G K lam Lam) (hab : a ≤ b)
    (hr : Admissible G K a b r) : IntervalIntegrable (speed G r) volume a b := by
  have sq := speed_sq_intervalIntegrable hG hab hr
  refine ((sq.add (intervalIntegrable_const (c := (1 : ℝ)))).div_const 2).mono_fun' ?_
    (ae_of_all _ fun t => ?_)
  · rw [uIoc_of_le hab]
    exact (hr.finite.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  · show ‖speed G r t‖ ≤ (speed G r t ^ 2 + 1) / 2
    rw [Real.norm_eq_abs, abs_of_nonneg (speed_nonneg (G := G) (r := r) t)]
    nlinarith [sq_nonneg (speed G r t - 1)]

/-- `L² ≤ (b - a) E` for an admissible path of a metric elliptic on `K`. -/
theorem length_sq_le (hG : Elliptic G K lam Lam) (hab : a ≤ b) (hr : Admissible G K a b r) :
    length G r a b ^ 2 ≤ (b - a) * G.action r a b := by
  have cs := Navier.Semantics.MeanOscillation.sq_integral_mul_le hab
    (speed_intervalIntegrable hG hab hr) intervalIntegrable_const
    (speed_sq_intervalIntegrable hG hab hr) intervalIntegrable_const (G := fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul] at cs
  have e : ∫ t in a..b, speed G r t ^ 2 = G.action r a b := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    exact ae_of_all _ fun t ht => speed_sq hG hr (Ioc_subset_Icc_self ht)
  rw [e] at cs
  simp only [length]
  linarith

end Length

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity
