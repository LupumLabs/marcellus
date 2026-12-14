import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Gap

/-! # Strict first contact: same infimum, no minimizer

The landed action is jointly convex in state and rate on wet states (`action_convex`): at the
mixed state and rate the per-cell inequality is an equality for the read-off test, and it is an
inequality at each end. Hence a convex combination of a weakly allowed route and a strictly
allowed one, with positive weight on the latter, is strictly allowed and costs at most the
combination of the costs (`mix_strict`). If the weak problem has a unique minimizer that meets
the guard before the contact time, mixing toward a strict route shows that the strict infimum
equals the weak minimum, and uniqueness shows that no strict route attains it
(`strict_unattained`). Uniqueness of the weak minimizer and the early touch are hypotheses; the
report's instance `G = diag(100, 1)/(1 + y)` is not formalized here.
-/

open MeasureTheory Set Filter

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained

open PotentialLower (Coord dot Cell action Potential Verified rate AC)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem mass_combo (K : Cell) (x y : Coord) {a b : ℝ} (hab : a + b = 1) :
    K.mass (a • x + b • y) = a * K.mass x + b * K.mass y := by
  rw [mass_shift K x (a • x + b • y), mass_shift K x y]
  have : a • x + b • y - x = b • (y - x) := by
    rw [show a = 1 - b by linarith]
    ext <;> simp <;> ring
  rw [this, dot_smul_right]
  linear_combination (-K.mass x) * hab

/-- Joint convexity of the landed action on wet states. -/
theorem action_convex (cells : ι → Cell) {x y : Coord} (hx : ∀ i, 0 < (cells i).mass x)
    (hy : ∀ i, 0 < (cells i).mass y) (v w : Coord) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    action cells (a • x + b • y) (a • v + b • w) ≤ a * action cells x v + b * action cells y w := by
  simp only [action, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set K := cells i
  have hM : 0 < K.mass (a • x + b • y) := by
    rw [mass_combo K x y hab]
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0] at hab ⊢
      simp only [zero_add] at hab
      rw [hab]
      simpa using hy i
    · have := hx i
      have := hy i
      positivity
  set M := K.mass (a • x + b • y) with hMdef
  have hMc : M = a * K.mass x + b * K.mass y := mass_combo K x y hab
  set z := M⁻¹ • (a • v + b • w)
  have e : dot (K.tangent z) (a • v + b • w) - M * K.quadratic z =
      K.quadratic (a • v + b • w) / M :=
    tangent_readOff K hM (a • v + b • w)
  have lv := K.tangent_le z v (hx i)
  have lw := K.tangent_le z w (hy i)
  have lin : dot (K.tangent z) (a • v + b • w) =
      a * dot (K.tangent z) v + b * dot (K.tangent z) w := by
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have key : K.quadratic (a • v + b • w) / M =
      a * (dot (K.tangent z) v - K.mass x * K.quadratic z) +
        b * (dot (K.tangent z) w - K.mass y * K.quadratic z) := by
    rw [← e, lin, hMc]
    ring
  rw [key]
  exact add_le_add (mul_le_mul_of_nonneg_left lv ha) (mul_le_mul_of_nonneg_left lw hb)

theorem action_nonneg (cells : ι → Cell) {x : Coord} (hx : ∀ i, 0 < (cells i).mass x) (v : Coord) :
    0 ≤ action cells x v :=
  Finset.sum_nonneg fun i _ => div_nonneg ((cells i).quadratic_nonneg v) (hx i).le

theorem action_measurable (cells : ι → Cell) :
    Measurable (fun p : Coord × Coord => action cells p.1 p.2) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have hq : Continuous (cells i).quadratic := by
    unfold Cell.quadratic PhaseLift.cellQuadratic Faces.meanSq Cell.faces
    fun_prop
  have hm : Continuous (cells i).mass := by
    unfold Cell.mass Cell.faces Faces.net
    fun_prop
  exact (hq.comp continuous_snd).measurable.div (hm.comp continuous_fst).measurable

theorem rate_combo {r s : ℝ → Coord} (a b : ℝ) {t : ℝ}
    (hr₁ : DifferentiableAt ℝ (fun u => (r u).1) t) (hr₂ : DifferentiableAt ℝ (fun u => (r u).2) t)
    (hs₁ : DifferentiableAt ℝ (fun u => (s u).1) t)
    (hs₂ : DifferentiableAt ℝ (fun u => (s u).2) t) :
    rate (fun u => a • r u + b • s u) t = a • rate r t + b • rate s t := by
  have e₁ : (fun u => (a • r u + b • s u).1) = fun u => a * (r u).1 + b * (s u).1 := by
    funext u; simp
  have e₂ : (fun u => (a • r u + b • s u).2) = fun u => a * (r u).2 + b * (s u).2 := by
    funext u; simp
  have d₁ : deriv (fun u => a * (r u).1 + b * (s u).1) t =
      a * deriv (fun u => (r u).1) t + b * deriv (fun u => (s u).1) t :=
    ((hr₁.hasDerivAt.const_mul a).add (hs₁.hasDerivAt.const_mul b)).deriv
  have d₂ : deriv (fun u => a * (r u).2 + b * (s u).2) t =
      a * deriv (fun u => (r u).2) t + b * deriv (fun u => (s u).2) t :=
    ((hr₂.hasDerivAt.const_mul a).add (hs₂.hasDerivAt.const_mul b)).deriv
  simp only [rate, e₁, e₂, d₁, d₂, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]

/-- The weak timed class on `[0, T]`: contact time `τ ∈ [0, T]`, states in `D`, forward rates,
guard `g·x ≤ θ` before `τ` and `g·x = θ` at `τ`, endpoints `(0, 0)` and `(1, 1)`, integrable
action. -/
structure Weak (cells : ι → Cell) (D : Set Coord) (g : Coord) (θ τ T : ℝ) (r : ℝ → Coord) :
    Prop where
  ac : AC r 0 T
  start : r 0 = (0, 0)
  finish : r T = (1, 1)
  states : ∀ t ∈ Icc 0 T, r t ∈ D
  forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2
  hit : dot g (r τ) = θ
  before : ∀ t ∈ Ico 0 τ, dot g (r t) ≤ θ
  finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc 0 T)
  contact : τ ∈ Icc 0 T

/-- The strict timed class: strict guard before `τ`. -/
def Strict (cells : ι → Cell) (D : Set Coord) (g : Coord) (θ τ T : ℝ) (r : ℝ → Coord) : Prop :=
  Weak cells D g θ τ T r ∧ ∀ t ∈ Ico 0 τ, dot g (r t) < θ

/-- The mixing lemma: a weak route mixed with positive weight toward a strict route is strict
and costs at most the combination of the two costs. -/
theorem mix_strict {cells : ι → Cell} {D : Set Coord} {g : Coord} {θ τ T : ℝ}
    (convex : Convex ℝ D) (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x) (hT : 0 ≤ T)
    {r s : ℝ → Coord} (hr : Weak cells D g θ τ T r) (hs : Strict cells D g θ τ T s)
    {κ : ℝ} (hl : 0 < κ) (hl1 : κ ≤ 1) :
    Strict cells D g θ τ T (fun t => (1 - κ) • r t + κ • s t) ∧
      ∫ t in (0 : ℝ)..T, action cells ((1 - κ) • r t + κ • s t)
        (rate (fun u => (1 - κ) • r u + κ • s u) t) ≤
      (1 - κ) * (∫ t in (0 : ℝ)..T, action cells (r t) (rate r t)) +
        κ * ∫ t in (0 : ℝ)..T, action cells (s t) (rate s t) := by
  set m := fun t => (1 - κ) • r t + κ • s t
  have ha : 0 ≤ 1 - κ := by linarith
  have hab : (1 - κ) + κ = 1 := by ring
  have hw := hs.1
  have diff : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      rate m t = (1 - κ) • rate r t + κ • rate s t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hr.ac.first.ae_differentiableAt, hr.ac.second.ae_differentiableAt,
      hw.ac.first.ae_differentiableAt, hw.ac.second.ae_differentiableAt] with t h₁ h₂ h₃ h₄ ht
    have hi : t ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ Ioc_subset_Icc_self ht
    exact rate_combo _ _ (h₁ hi) (h₂ hi) (h₃ hi) (h₄ hi)
  have inside : ∀ t ∈ Icc 0 T, m t ∈ D := fun t ht =>
    convex (hr.states t ht) (hw.states t ht) ha hl.le hab
  have bound : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      action cells (m t) (rate m t) ≤
        (1 - κ) * action cells (r t) (rate r t) + κ * action cells (s t) (rate s t) := by
    filter_upwards [diff, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
      with t hd ht
    rw [hd]
    exact action_convex cells (wet _ (hr.states t (Ioc_subset_Icc_self ht)))
      (wet _ (hw.states t (Ioc_subset_Icc_self ht))) _ _ ha hl.le hab
  have mac : AC m 0 T := by
    have e₁ : (fun t => (m t).1) = fun t => (1 - κ) * (r t).1 + κ * (s t).1 := by
      funext t; simp [m]
    have e₂ : (fun t => (m t).2) = fun t => (1 - κ) * (r t).2 + κ * (s t).2 := by
      funext t; simp [m]
    exact ⟨e₁ ▸ (hr.ac.first.const_mul _).add (hw.ac.first.const_mul _),
      e₂ ▸ (hr.ac.second.const_mul _).add (hw.ac.second.const_mul _)⟩
  have meas : AEStronglyMeasurable (fun t => action cells (m t) (rate m t))
      (volume.restrict (Ioc 0 T)) := by
    have cont : ContinuousOn m (Icc 0 T) := by
      have := mac.first.continuousOn.prodMk mac.second.continuousOn
      rwa [uIcc_of_le hT] at this
    have route : AEMeasurable m (volume.restrict (Ioc 0 T)) :=
      (cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have hrate : Measurable (rate m) :=
      (measurable_deriv (fun t => (m t).1)).prodMk (measurable_deriv (fun t => (m t).2))
    exact ((action_measurable cells).comp_aemeasurable
      (route.prodMk hrate.aemeasurable)).aestronglyMeasurable
  have combo : IntegrableOn (fun t => (1 - κ) * action cells (r t) (rate r t) +
      κ * action cells (s t) (rate s t)) (Ioc 0 T) :=
    (hr.finite.const_mul _).add (hw.finite.const_mul _)
  have mfin : IntegrableOn (fun t => action cells (m t) (rate m t)) (Ioc 0 T) := by
    refine Integrable.mono' combo meas ?_
    filter_upwards [bound,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
      with t hb ht
    rw [Real.norm_of_nonneg (action_nonneg cells (wet _ (inside t (Ioc_subset_Icc_self ht))) _)]
    exact hb
  refine ⟨⟨⟨mac, ?_, ?_, inside, ?_, ?_, ?_, mfin, hr.contact⟩, fun t ht => ?_⟩, ?_⟩
  · simp [m, hr.start, hw.start]
  · simp only [m, hr.finish, hw.finish, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk]
    ring_nf
  · filter_upwards [diff, hr.forward, hw.forward] with t hd h₁ h₂
    rw [hd]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hl.le h₂.1),
      add_nonneg (mul_nonneg ha h₁.2) (mul_nonneg hl.le h₂.2)⟩
  · simp only [m, dot_add_right_aux, dot_smul_right, hr.hit, hw.hit]
    ring
  · intro t ht
    simp only [m, dot_add_right_aux, dot_smul_right]
    nlinarith [hr.before t ht, hw.before t ht]
  · simp only [m, dot_add_right_aux, dot_smul_right]
    nlinarith [hr.before t ht, hs.2 t ht]
  · rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le hT]
    have e : ∫ t in Ioc 0 T, ((1 - κ) * action cells (r t) (rate r t) +
        κ * action cells (s t) (rate s t)) =
          (1 - κ) * (∫ t in Ioc 0 T, action cells (r t) (rate r t)) +
          κ * ∫ t in Ioc 0 T, action cells (s t) (rate s t) := by
      rw [integral_add (hr.finite.const_mul _) (hw.finite.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [← e]
    exact integral_mono_ae mfin combo bound
where
  dot_add_right_aux (p v w : Coord) : dot p (v + w) = dot p v + dot p w := by
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring

/-- E8, weak target. In a convex wet state set, if the weak problem has a minimizer `r⋆` that is
unique (every weak route costing no more agrees with it on `[0, T]`) and meets the guard at some
time before `τ`, and a strict route exists, then strict routes come arbitrarily close to the weak
minimum and every strict route costs strictly more: the strict problem has the weak minimum as
infimum and no minimizer. -/
theorem strict_unattained {cells : ι → Cell} {D : Set Coord} {g : Coord} {θ τ T : ℝ}
    (convex : Convex ℝ D) (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x) (hT : 0 ≤ T)
    {r : ℝ → Coord} (hr : Weak cells D g θ τ T r)
    (minimal : ∀ q, Weak cells D g θ τ T q →
      ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) ≤
        ∫ t in (0 : ℝ)..T, action cells (q t) (rate q t))
    (unique : ∀ q, Weak cells D g θ τ T q →
      ∫ t in (0 : ℝ)..T, action cells (q t) (rate q t) ≤
        ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) →
      ∀ t ∈ Icc 0 T, q t = r t)
    (touch : ∃ t ∈ Ico 0 τ, dot g (r t) = θ)
    {s : ℝ → Coord} (hs : Strict cells D g θ τ T s) :
    (∀ ε > 0, ∃ q, Strict cells D g θ τ T q ∧
      ∫ t in (0 : ℝ)..T, action cells (q t) (rate q t) <
        (∫ t in (0 : ℝ)..T, action cells (r t) (rate r t)) + ε) ∧
    ∀ q, Strict cells D g θ τ T q →
      ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) <
        ∫ t in (0 : ℝ)..T, action cells (q t) (rate q t) := by
  obtain ⟨A, hA⟩ : ∃ A, ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, ∫ t in (0 : ℝ)..T, action cells (s t) (rate s t) = B := ⟨_, rfl⟩
  refine ⟨fun ε hε => ?_, fun q hq => ?_⟩
  · set κ := min 1 (ε / (2 * (|B - A| + 1)))
    have hpos : 0 < κ := lt_min one_pos (by positivity)
    have hle : κ ≤ 1 := min_le_left _ _
    obtain ⟨strict, cost⟩ := mix_strict convex wet hT hr hs hpos hle
    rw [hA, hB] at cost
    refine ⟨_, strict, cost.trans_lt ?_⟩
    rw [hA]
    have hsmall : κ * (|B - A| + 1) ≤ ε / 2 := by
      have := min_le_right 1 (ε / (2 * (|B - A| + 1)))
      calc κ * (|B - A| + 1) ≤ ε / (2 * (|B - A| + 1)) * (|B - A| + 1) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (B - A)) hpos.le]
  · refine lt_of_le_of_ne (minimal q hq.1) fun heq => ?_
    have same := unique q hq.1 heq.ge
    obtain ⟨t, ht, hit⟩ := touch
    have hlt := hq.2 t ht
    rw [same t ⟨ht.1, ht.2.le.trans hr.contact.2⟩, hit] at hlt
    exact lt_irrefl _ hlt

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained
