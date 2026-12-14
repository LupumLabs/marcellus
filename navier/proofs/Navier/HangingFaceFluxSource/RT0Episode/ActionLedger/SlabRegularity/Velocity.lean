import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Chord

/-! # Lipschitz velocity of slab minimizers

Let `a < b`, `K` convex, `G` elliptic and `L`-Lipschitz on `K`, `L ≥ 0`, and `|r'| ≤ V` almost
everywhere on `[a, b]`, `V ≥ 0`. The chord comparison gives the oscillation hypothesis of
`pair_lipschitz_of_oscillation` for every constant above `(1/√2 + 1/√3) L V² / λ`: the mean of `r'`
on `[s, s + h]` is the chord velocity, and the chord constant tends to `(1/√2 + 1/√3) L V² / λ` as
`h → 0`. So the velocity of a slab minimizer has a representative of Lipschitz constant
`2 √3 (1/√2 + 1/√3) L V² / λ = (2 + √6) L V² / λ`, and the path is its primitive: `C¹` on the
closed slab, one-sided at the ends. The report's `24 √2 L V² / λ` follows, and its chord constant
`6 L V² / λ` at `4 L V h ≤ λ` improves to `2 L V² / λ`. The metric `(2 - x₁²) I` meets the metric
hypotheses on the unit square while `x ↦ f(x, (1, 0))` is not convex there.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm pair_lipschitz_of_oscillation)

noncomputable section

section Velocity

variable {G : SlabMetric} {K : Set Coord} {lam Lam LG : ℝ} {r : ℝ → Coord} {a b : ℝ}

private theorem sqrt_identity :
    2 * Real.sqrt 3 * (1 / Real.sqrt 2 + 1 / Real.sqrt 3) = 2 + Real.sqrt 6 := by
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have s3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have s6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [s6]
  field_simp
  nlinarith [h2, h3]

/-- For convex `K`, an elliptic metric `L`-Lipschitz on `K` with `L ≥ 0`, and `|r'| ≤ V` almost
everywhere on `[a, b]` with `V ≥ 0`, the velocity of a slab minimizer meets the oscillation
hypothesis of `pair_lipschitz_of_oscillation` on `[a, b]`: for every `C'` above
`(1/√2 + 1/√3) L V² / λ` there is `h₀ > 0` such that on every `[s, s + h] ⊆ [a, b]` with
`0 < h ≤ h₀` the summed squared deviations of the two rate components from their means are at most
`C'² h³`. -/
theorem Minimizer.oscillation (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2) :
    ∀ C' > (1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2 / lam, ∃ h₀ > 0, ∀ s h,
      0 < h → h ≤ h₀ → a ≤ s → s + h ≤ b →
      (∫ t in s..s + h, ((rate r t).1 - (∫ u in s..s + h, (rate r u).1) / h) ^ 2) +
        (∫ t in s..s + h, ((rate r t).2 - (∫ u in s..s + h, (rate r u).2) / h) ^ 2) ≤
          C' ^ 2 * h ^ 3 := by
  intro C' hC'
  set K₀ := (1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2
  have K0 : 0 ≤ K₀ := by positivity
  set f : ℝ → ℝ := fun h => K₀ / (lam - Real.sqrt 2 * LG * V * h)
  have fc : ContinuousAt f 0 := by
    refine continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul
      continuousAt_id)) ?_
    simp only [mul_zero, sub_zero]
    exact hG.pos.ne'
  have f0 : f 0 = K₀ / lam := by simp [f]
  have ev1 : ∀ᶠ h in 𝓝 (0 : ℝ), f h < C' := by
    refine fc.eventually (gt_mem_nhds ?_)
    rw [f0]
    exact hC'
  have ev2 : ∀ᶠ h in 𝓝 (0 : ℝ), Real.sqrt 2 * LG * V * h < lam := by
    have : ContinuousAt (fun h : ℝ => Real.sqrt 2 * LG * V * h) 0 :=
      continuousAt_const.mul continuousAt_id
    refine this.eventually (gt_mem_nhds ?_)
    simp only [mul_zero]
    exact hG.pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  refine ⟨δ / 2, by positivity, fun s h hh hhδ hs hsb => ?_⟩
  have hin : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh]
    linarith
  obtain ⟨lt, small⟩ := hball hin
  have cmp := hr.chord_comparison hG hK hLip hLG hV hspeed hh hs hsb small
  have adm := hr.admissible
  have hsh : s < s + h := by linarith
  have admS := adm.sub hs hsh.le hsb
  obtain ⟨sq₁, sq₂⟩ := admS.rate_sq hG hsh.le
  have d₁ := admS.ac.first.intervalIntegrable_deriv
  have d₂ := admS.ac.second.intervalIntegrable_deriv
  have m₁ : (∫ u in s..s + h, (rate r u).1) / h = ((1 / h) • (r (s + h) - r s)).1 := by
    have : ∫ u in s..s + h, (rate r u).1 = (r (s + h)).1 - (r s).1 :=
      admS.ac.first.integral_deriv_eq_sub
    rw [this]
    simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    ring
  have m₂ : (∫ u in s..s + h, (rate r u).2) / h = ((1 / h) • (r (s + h) - r s)).2 := by
    have : ∫ u in s..s + h, (rate r u).2 = (r (s + h)).2 - (r s).2 :=
      admS.ac.second.integral_deriv_eq_sub
    rw [this]
    simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring
  set c := (1 / h) • (r (s + h) - r s)
  have i₁ : IntervalIntegrable (fun t => ((rate r t).1 - c.1) ^ 2) volume s (s + h) := by
    have e : (fun t => ((rate r t).1 - c.1) ^ 2) =
        fun t => (rate r t).1 ^ 2 - 2 * c.1 * (rate r t).1 + c.1 ^ 2 := by
      funext t
      ring
    rw [e]
    exact (sq₁.sub (d₁.const_mul _)).add intervalIntegrable_const
  have i₂ : IntervalIntegrable (fun t => ((rate r t).2 - c.2) ^ 2) volume s (s + h) := by
    have e : (fun t => ((rate r t).2 - c.2) ^ 2) =
        fun t => (rate r t).2 ^ 2 - 2 * c.2 * (rate r t).2 + c.2 ^ 2 := by
      funext t
      ring
    rw [e]
    exact (sq₂.sub (d₂.const_mul _)).add intervalIntegrable_const
  rw [m₁, m₂, ← intervalIntegral.integral_add i₁ i₂]
  have fn : 0 ≤ f h := div_nonneg K0 (by linarith)
  calc ∫ t in s..s + h, (((rate r t).1 - c.1) ^ 2 + ((rate r t).2 - c.2) ^ 2)
      = ∫ t in s..s + h, sqNorm (rate r t - c) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
    _ ≤ f h ^ 2 * h ^ 3 := cmp
    _ ≤ C' ^ 2 * h ^ 3 := by
        gcongr

/-- **R4, slab regularity.** Let `a < b` and let `r` be a slab minimizer on `[a, b]` in a convex
`K`, with `G` elliptic on `K` and `L`-Lipschitz there in operator norm, `L ≥ 0`, and `|r'| ≤ V`
almost everywhere on `[a, b]`, `V ≥ 0`. Then `r` is `C¹` on `[a, b]`, one-sided at the ends, with a
velocity `v` that agrees with `r'` almost everywhere on `[a, b]` and is Lipschitz with constant
`(2 + √6) L V² / λ`. Convexity of `f` in the state is not assumed. -/
theorem Minimizer.velocity_lipschitz (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2) :
    ∃ v : ℝ → Coord, Continuous v ∧
      (∀ s t, sqNorm (v s - v t) ≤ ((2 + Real.sqrt 6) * LG * V ^ 2 / lam) ^ 2 * (s - t) ^ 2) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt r (v t) (Icc a b) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), rate r t = v t := by
  have adm := hr.admissible
  obtain ⟨sq₁, sq₂⟩ := adm.rate_sq hG hab.le
  have d₁ := adm.ac.first.intervalIntegrable_deriv
  have d₂ := adm.ac.second.intervalIntegrable_deriv
  set C := (1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2 / lam
  have hC : 0 ≤ C := by have := hG.pos; positivity
  obtain ⟨u, hu, eq⟩ := pair_lipschitz_of_oscillation (g := rate r) hab d₁ d₂ sq₁ sq₂ hC
    (hr.oscillation hG hK hLip hLG hV hspeed)
  have const : 2 * Real.sqrt 3 * C = (2 + Real.sqrt 6) * LG * V ^ 2 / lam := by
    simp only [C]
    rw [← sqrt_identity]
    ring
  rw [const] at hu
  set Kc := (2 + Real.sqrt 6) * LG * V ^ 2 / lam
  have hK0 : 0 ≤ Kc := by have := hG.pos; positivity
  -- Clamp to the slab.
  set cl : ℝ → ℝ := fun t => max a (min t b)
  have clmem : ∀ t, cl t ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have clid : ∀ t ∈ Icc a b, cl t = t := fun t ht => by
    simp only [cl, min_eq_left ht.2, max_eq_right ht.1]
  have cllip : ∀ s t, (cl s - cl t) ^ 2 ≤ (s - t) ^ 2 := by
    intro s t
    have h1 : |min s b - min t b| ≤ |s - t| := abs_min_sub_min_le_max s b t b |>.trans
      (by simp)
    have h2 : |cl s - cl t| ≤ |min s b - min t b| :=
      (abs_max_sub_max_le_max a (min s b) a (min t b)).trans (by simp)
    rw [← sq_abs, ← sq_abs (s - t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h1) 2
  have ucont : ContinuousOn u (Icc a b) := by
    have c₁ : ContinuousOn (fun t => (u t).1) (Icc a b) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Kc)
        fun s hs t ht => ?_).continuousOn
      have := hu s hs t ht
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hK0 (abs_nonneg _))
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg ((u s).2 - (u t).2)]
    have c₂ : ContinuousOn (fun t => (u t).2) (Icc a b) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Kc)
        fun s hs t ht => ?_).continuousOn
      have := hu s hs t ht
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hK0 (abs_nonneg _))
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg ((u s).1 - (u t).1)]
    exact c₁.prodMk c₂
  set v : ℝ → Coord := fun t => u (cl t)
  have clcont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have vcont : Continuous v := ucont.comp_continuous clcont clmem
  have vlip : ∀ s t, sqNorm (v s - v t) ≤ Kc ^ 2 * (s - t) ^ 2 := fun s t =>
    (hu _ (clmem s) _ (clmem t)).trans (mul_le_mul_of_nonneg_left (cllip s t) (sq_nonneg _))
  have veq : ∀ t ∈ Icc a b, v t = u t := fun t ht => by simp only [v, clid t ht]
  have rate_eq : ∀ᵐ t ∂volume.restrict (Icc a b), rate r t = v t := by
    rw [ae_restrict_iff' measurableSet_Icc] at eq ⊢
    filter_upwards [eq] with t ht hI
    rw [ht hI, veq t hI]
  refine ⟨v, vcont, vlip, ?_, rate_eq⟩
  -- `r` is the primitive of `v` on the slab.
  intro t ht
  have prim (x : ℝ) (hx : x ∈ Icc a b) :
      (r x).1 = (r a).1 + ∫ y in a..x, (v y).1 ∧ (r x).2 = (r a).2 + ∫ y in a..x, (v y).2 := by
    have sub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hx.2
    have ae : ∀ᵐ y ∂volume, y ∈ Ι a x → rate r y = v y := by
      rw [ae_restrict_iff' measurableSet_Icc] at rate_eq
      filter_upwards [rate_eq] with y hy hyI
      rw [uIoc_of_le hx.1] at hyI
      exact hy ⟨hyI.1.le, hyI.2.trans hx.2⟩
    have e₁ : ∫ y in a..x, (v y).1 = ∫ y in a..x, (rate r y).1 :=
      intervalIntegral.integral_congr_ae (ae.mono fun y hy hyI => by rw [hy hyI])
    have e₂ : ∫ y in a..x, (v y).2 = ∫ y in a..x, (rate r y).2 :=
      intervalIntegral.integral_congr_ae (ae.mono fun y hy hyI => by rw [hy hyI])
    have f₁ : ∫ y in a..x, (rate r y).1 = (r x).1 - (r a).1 :=
      (adm.ac.first.mono sub).integral_deriv_eq_sub
    have f₂ : ∫ y in a..x, (rate r y).2 = (r x).2 - (r a).2 :=
      (adm.ac.second.mono sub).integral_deriv_eq_sub
    constructor <;> linarith
  have v₁ : Continuous fun y => (v y).1 := continuous_fst.comp vcont
  have v₂ : Continuous fun y => (v y).2 := continuous_snd.comp vcont
  have D₁ : HasDerivWithinAt (fun x => (r x).1) (v t).1 (Icc a b) t := by
    have := ((v₁.integral_hasStrictDerivAt a t).hasDerivAt.const_add (r a).1).hasDerivWithinAt
      (s := Icc a b)
    exact this.congr (fun x hx => (prim x hx).1) (prim t ht).1
  have D₂ : HasDerivWithinAt (fun x => (r x).2) (v t).2 (Icc a b) t := by
    have := ((v₂.integral_hasStrictDerivAt a t).hasDerivAt.const_add (r a).2).hasDerivWithinAt
      (s := Icc a b)
    exact this.congr (fun x hx => (prim x hx).2) (prim t ht).2
  exact D₁.prodMk D₂

/-- **R4 with the speed bound of R1.** Let `a < b` and let `r` be a slab minimizer on `[a, b]` in a
convex `K` inside the unit square, with `G` elliptic and `L`-Lipschitz on `K`, `L ≥ 0`. Then `r` is
`C¹` on `[a, b]`, one-sided at the ends, with a velocity that agrees with `r'` almost everywhere on
`[a, b]` and is Lipschitz with constant `(2 + √6) L V² / λ`, `V = √(2Λ/λ) / (b - a)`. -/
theorem Minimizer.velocity_lipschitz_unit (hab : a < b) (hG : Elliptic G K lam Lam)
    (hK : Convex ℝ K) (hunit : K ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) :
    ∃ v : ℝ → Coord, Continuous v ∧
      (∀ s t, sqNorm (v s - v t) ≤ ((2 + Real.sqrt 6) * LG *
        (Real.sqrt (2 * Lam / lam) / (b - a)) ^ 2 / lam) ^ 2 * (s - t) ^ 2) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt r (v t) (Icc a b) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), rate r t = v t :=
  hr.velocity_lipschitz hab hG hK hLip hLG (by positivity) (hr.speed_le_unit hab hG hK hunit)

/-- Under the hypotheses of `velocity_lipschitz` the report's constant `24 √2 L V² / λ` holds; it is
at least `(2 + √6) L V² / λ`. -/
theorem Minimizer.velocity_lipschitz_report (hab : a < b) (hG : Elliptic G K lam Lam)
    (hK : Convex ℝ K) (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r)
    {V : ℝ} (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2) :
    ∃ v : ℝ → Coord, Continuous v ∧
      (∀ s t, sqNorm (v s - v t) ≤ (24 * Real.sqrt 2 * LG * V ^ 2 / lam) ^ 2 * (s - t) ^ 2) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt r (v t) (Icc a b) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), rate r t = v t := by
  obtain ⟨v, vc, vl, vd, ve⟩ := hr.velocity_lipschitz hab hG hK hLip hLG hV hspeed
  refine ⟨v, vc, fun s t => (vl s t).trans ?_, vd, ve⟩
  have h6 : Real.sqrt 6 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hl := hG.pos
  have le : (2 + Real.sqrt 6) * LG * V ^ 2 / lam ≤ 24 * Real.sqrt 2 * LG * V ^ 2 / lam := by
    gcongr
    nlinarith
  gcongr

/-- Under the hypotheses of `chord_comparison` with `√2 L V h < λ` replaced by the report's scale
`4 L V h ≤ λ`, the deviation bound holds with the constant `2 L V² / λ`, a third of the report's
`6 L V² / λ`. -/
theorem Minimizer.chord_comparison_report (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2)
    {s h : ℝ} (hh : 0 < h) (hs : a ≤ s) (hsb : s + h ≤ b) (scale : 4 * LG * V * h ≤ lam) :
    ∫ t in s..s + h, sqNorm (rate r t - (1 / h) • (r (s + h) - r s)) ≤
      (2 * LG * V ^ 2 / lam) ^ 2 * h ^ 3 := by
  have hl := hG.pos
  have s2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have s3 : 1.732 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have s2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have prod : 0 ≤ LG * V * h := by positivity
  have small : Real.sqrt 2 * LG * V * h < lam := by
    have : Real.sqrt 2 * (LG * V * h) ≤ 1.4143 * (LG * V * h) :=
      mul_le_mul_of_nonneg_right s2.le prod
    nlinarith
  refine (hr.chord_comparison hG hK hLip hLG hV hspeed hh hs hsb small).trans ?_
  have den : 0 < lam - Real.sqrt 2 * LG * V * h := by linarith
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (by positivity) den.le) ?_ 2)
    (by positivity)
  rw [div_le_div_iff₀ den hl]
  have inv3 : 1 / Real.sqrt 3 < 0.5774 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have inv2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have k : 1 / Real.sqrt 2 + 1 / Real.sqrt 3 ≤ 2 - Real.sqrt 2 / 2 := by
    rw [inv2]
    linarith
  have q : 0 ≤ LG * V ^ 2 := by positivity
  have hs2 : Real.sqrt 2 * LG * V * h ≤ Real.sqrt 2 * lam / 4 := by
    have := mul_le_mul_of_nonneg_left scale s2p.le
    linarith
  calc (1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2 * lam
      ≤ (2 - Real.sqrt 2 / 2) * LG * V ^ 2 * lam := by
        have := mul_le_mul_of_nonneg_right k (mul_nonneg q hl.le)
        linarith [show (1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2 * lam =
          (1 / Real.sqrt 2 + 1 / Real.sqrt 3) * (LG * V ^ 2 * lam) by ring,
          show (2 - Real.sqrt 2 / 2) * LG * V ^ 2 * lam =
          (2 - Real.sqrt 2 / 2) * (LG * V ^ 2 * lam) by ring]
    _ = 2 * LG * V ^ 2 * (lam - Real.sqrt 2 * lam / 4) := by ring
    _ ≤ 2 * LG * V ^ 2 * (lam - Real.sqrt 2 * LG * V * h) := by
        have := mul_le_mul_of_nonneg_left (by linarith : lam - Real.sqrt 2 * lam / 4 ≤
          lam - Real.sqrt 2 * LG * V * h) (by positivity : (0 : ℝ) ≤ 2 * LG * V ^ 2)
        linarith

end Velocity

/-! ## A metric that is not convex in the state -/

/-- `G(x) = (2 - x₁²) I`, elliptic and Lipschitz on the unit square (`concaveMetric_hypotheses`). -/
def concaveMetric : SlabMetric := ⟨fun x => 2 - x.1 ^ 2, fun _ => 0, fun x => 2 - x.1 ^ 2⟩

/-- The closed unit square. -/
def unitSquare : Set Coord := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem abs_dot_le (u v : Coord) : |u.1 * v.1 + u.2 * v.2| ≤ norm2 u * norm2 v := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm2_nonneg u) (norm2_nonneg v))
  rw [mul_pow, norm2_sq, norm2_sq]
  simp only [sqNorm]
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

/-- **R9.** The metric `(2 - x₁²) I` is elliptic on the unit square with `λ = 1`, `Λ = 2` and has
Lipschitz constant `L = 2` there, the metric hypotheses of `velocity_lipschitz`, while
`f(·, (1, 0))` is not convex there: joint convexity is not needed. -/
theorem concaveMetric_hypotheses :
    Elliptic concaveMetric unitSquare 1 2 ∧ LipschitzMetric concaveMetric unitSquare 2 ∧
      ¬ ConvexOn ℝ unitSquare (fun x => concaveMetric.energy x (1, 0)) := by
  refine ⟨⟨one_pos, fun x hx v => ?_, fun x hx v => ?_, by fun_prop, by fun_prop,
    by fun_prop⟩, fun x hx y hy u v => ?_, fun hconv => ?_⟩
  · have e : concaveMetric.energy x v = (2 - x.1 ^ 2) * sqNorm v := by
      simp only [concaveMetric, SlabMetric.energy, SlabMetric.form, sqNorm]
      ring
    have x1 : x.1 ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 x1) (sqNorm_nonneg v)]
  · have e : concaveMetric.energy x v = (2 - x.1 ^ 2) * sqNorm v := by
      simp only [concaveMetric, SlabMetric.energy, SlabMetric.form, sqNorm]
      ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg x.1) (sqNorm_nonneg v)]
  · have e : concaveMetric.form x u v - concaveMetric.form y u v =
        (y.1 - x.1) * (y.1 + x.1) * (u.1 * v.1 + u.2 * v.2) := by
      simp only [concaveMetric, SlabMetric.form]
      ring
    rw [e, abs_mul, abs_mul]
    have h1 : |y.1 - x.1| ≤ norm2 (x - y) := by
      rw [abs_sub_comm]
      refine abs_le_of_sq_le_sq ?_ (norm2_nonneg _)
      rw [norm2_sq]
      simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (x.2 - y.2)]
    have h2 : |y.1 + x.1| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
    have h3 := abs_dot_le u v
    have n := norm2_nonneg (x - y)
    calc |y.1 - x.1| * |y.1 + x.1| * |u.1 * v.1 + u.2 * v.2|
        ≤ norm2 (x - y) * 2 * (norm2 u * norm2 v) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) n) h3 (abs_nonneg _) (by positivity)
      _ = 2 * norm2 (x - y) * norm2 u * norm2 v := by ring
  · have m0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have m1 : ((1 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
    have m := hconv.2 m0 m1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [concaveMetric, SlabMetric.energy, SlabMetric.form, smul_eq_mul, Prod.smul_mk,
      Prod.mk_add_mk] at m
    norm_num at m

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity
