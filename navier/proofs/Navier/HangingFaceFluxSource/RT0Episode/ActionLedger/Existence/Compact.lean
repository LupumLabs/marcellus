import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Modulus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Compactness of bounded-action paths

Admissible paths on `[a, b]` in `K` with action at most `E`, for `G` elliptic on `K` with
constant `λ`, share the modulus `dist (r s) (r t) ≤ √((E/λ) |s - t|)` for `s, t ∈ [a, b]`. With
starts in a ball their restrictions to `[a, b]` lie in a compact ball, so Arzelà and Ascoli in the
bounded continuous functions on `[a, b]` give a uniformly convergent subsequence. The limit is
extended constantly outside `[a, b]`; its coordinates are nondecreasing on `[a, b]` and its
states on `[a, b]` lie in the closure of `K`.
-/

open MeasureTheory Set Filter Topology BoundedContinuousFunction

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity

noncomputable section

variable {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}

/-- For `G` elliptic on `K`, an admissible action is nonnegative. -/
theorem action_nonneg (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ}
    (hr : Admissible G K a b r) : 0 ≤ G.action r a b :=
  intervalIntegral.integral_nonneg_of_ae_restrict hr.ordered (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hG.energy_nonneg (hr.mem t ht) _)

/-- The coordinates of an admissible path are nondecreasing on `[a, b]`. -/
theorem admissible_monotone {r : ℝ → Coord} {a b : ℝ} (hr : Admissible G K a b r) {s t : ℝ}
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : (r s).1 ≤ (r t).1 ∧ (r s).2 ≤ (r t).2 := by
  have := (hr.sub hs hst ht).increment_nonneg hst
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Pointwise limits keep the coordinates nondecreasing. -/
theorem monotone_of_tendsto {rs : ℕ → ℝ → Coord} {r : ℝ → Coord} {a b : ℝ}
    (mono : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → (rs n s).1 ≤ (rs n t).1 ∧
      (rs n s).2 ≤ (rs n t).2)
    (lim : ∀ t ∈ Icc a b, Tendsto (fun n => rs n t) atTop (𝓝 (r t))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → (r s).1 ≤ (r t).1 ∧ (r s).2 ≤ (r t).2 := by
  intro s hs t ht hst
  exact ⟨le_of_tendsto_of_tendsto' (lim s hs).fst_nhds (lim t ht).fst_nhds
      fun n => (mono n s hs t ht hst).1,
    le_of_tendsto_of_tendsto' (lim s hs).snd_nhds (lim t ht).snd_nhds
      fun n => (mono n s hs t ht hst).2⟩

/-- Arzelà and Ascoli: for `G` elliptic on `K` and `a ≤ b`, admissible paths with actions at
most `E` and starts within `R` of `p` have a subsequence converging uniformly on `[a, b]` to a
continuous path. -/
theorem exists_uniform_subseq (hG : Elliptic G K lam Lam) {a b : ℝ} (hab : a ≤ b)
    {rs : ℕ → ℝ → Coord} (adm : ∀ n, Admissible G K a b (rs n)) {E : ℝ}
    (bound : ∀ n, G.action (rs n) a b ≤ E) {p : Coord} {R : ℝ}
    (start : ∀ n, dist (rs n a) p ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℝ → Coord, Continuous r ∧
      TendstoUniformlyOn (fun n => rs (φ n)) r atTop (Icc a b) := by
  set C := E / lam
  have hC : 0 ≤ C := div_nonneg ((action_nonneg hG (adm 0)).trans (bound 0)) hG.pos.le
  have mods := fun n => modulus_of_admissible hG (adm n) (bound n)
  have close : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (rs n s) (rs n t) ≤ Real.sqrt (C * dist s t) := fun n s hs t ht =>
    dist_le_sqrt (mods n).1 (mods n).2 (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
  have cont : ∀ n, Continuous ((Icc a b).restrict (rs n)) := fun n => by
    have := ac_continuousOn (adm n).ac
    rw [uIcc_of_le hab] at this
    exact this.restrict
  set F : ℕ → Icc a b →ᵇ Coord := fun n => mkOfCompact ⟨_, cont n⟩ with hF
  have Fapp : ∀ n (t : Icc a b), F n t = rs n t := fun _ _ => rfl
  set R' := R + Real.sqrt (C * (b - a))
  have in_s : ∀ (f : Icc a b →ᵇ Coord) (t : Icc a b), f ∈ range F →
      f t ∈ Metric.closedBall p R' := by
    rintro f t ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Fapp]
    have ht := t.2
    have d := close n t ht a ⟨le_rfl, hab⟩
    have hd : dist (t : ℝ) a ≤ b - a := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have sq : Real.sqrt (C * dist (t : ℝ) a) ≤ Real.sqrt (C * (b - a)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hC)
    calc dist (rs n t) p ≤ dist (rs n t) (rs n a) + dist (rs n a) p := dist_triangle _ _ _
      _ ≤ Real.sqrt (C * (b - a)) + R := add_le_add (d.trans sq) (start n)
      _ = R' := add_comm _ _
  have modTend : Tendsto (fun d : ℝ => Real.sqrt (C * d)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun d : ℝ => Real.sqrt (C * d) :=
      (continuous_const.mul continuous_id).sqrt
    simpa using this.tendsto 0
  have H : Equicontinuous ((↑) : range F → Icc a b → Coord) := by
    refine Metric.equicontinuous_of_continuity_modulus _ modTend _ fun x y i => ?_
    obtain ⟨f, n, rfl⟩ := i
    exact close n x x.2 y y.2
  have cpt := arzela_ascoli (Metric.closedBall p R') (isCompact_closedBall p R') (range F)
    in_s H
  obtain ⟨g, -, φ, hφ, lim⟩ := cpt.tendsto_subseq (x := F) fun n => subset_closure ⟨n, rfl⟩
  refine ⟨φ, hφ, fun t => g (projIcc a b hab t), g.continuous.comp continuous_projIcc, ?_⟩
  have unif := tendsto_iff_tendstoUniformly.1 lim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 unif ε hε] with n hn t ht
  have := hn ⟨t, ht⟩
  rwa [projIcc_of_mem hab ht]

/-- **X1, compactness.** Admissible paths on `[a, b]` in `K`, for `G` elliptic on `K` and
`a ≤ b`, with actions at most `E` and starts within sup distance `R` of `p`, have a subsequence
converging uniformly on `[a, b]` to a continuous path with nondecreasing coordinates on `[a, b]`
and states on `[a, b]` in the closure of `K`. -/
theorem compactness (hG : Elliptic G K lam Lam) {a b : ℝ} (hab : a ≤ b) {rs : ℕ → ℝ → Coord}
    (adm : ∀ n, Admissible G K a b (rs n)) {E : ℝ} (bound : ∀ n, G.action (rs n) a b ≤ E)
    {p : Coord} {R : ℝ} (start : ∀ n, dist (rs n a) p ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℝ → Coord, Continuous r ∧
      TendstoUniformlyOn (fun n => rs (φ n)) r atTop (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → (r s).1 ≤ (r t).1 ∧ (r s).2 ≤ (r t).2) ∧
      ∀ t ∈ Icc a b, r t ∈ closure K := by
  obtain ⟨φ, hφ, r, hr, unif⟩ := exists_uniform_subseq hG hab adm bound start
  have lim : ∀ t ∈ Icc a b, Tendsto (fun n => rs (φ n) t) atTop (𝓝 (r t)) :=
    fun t ht => unif.tendsto_at ht
  refine ⟨φ, hφ, r, hr, unif, monotone_of_tendsto (fun n s hs t ht hst =>
    admissible_monotone (adm (φ n)) hs.1 hst ht.2) lim, fun t ht => ?_⟩
  exact mem_closure_of_tendsto (lim t ht) (Eventually.of_forall fun n => (adm (φ n)).mem t ht)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
