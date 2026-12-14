import Mathlib.Analysis.Convex.Deriv

/-! # Supporting slopes of a convex function on the unit interval (L19)

`φ` convex and Lipschitz on `[0, 1]`. Its one-sided derivatives exist at every point where they
make sense, including the ends. Supporting slopes at points approaching `s₀` from one side
converge to the one-sided derivative at `s₀`. At a minimizer of `φ₁ + φ₂` on `[0, 1]` the
one-sided derivative sums straddle zero; in the interior two supporting slopes cancel.
Right and left derivatives are `derivWithin φ (Ioi s) s` and `derivWithin φ (Iio s) s`.
-/

open Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

/-- `ξ` is a supporting slope of `φ` at `s` relative to `[0, 1]`. -/
def Subgradient (φ : ℝ → ℝ) (s ξ : ℝ) : Prop := ∀ u ∈ Icc (0 : ℝ) 1, φ s + ξ * (u - s) ≤ φ u

section Scalar

variable {φ : ℝ → ℝ} {K : ℝ≥0}

private theorem slope_ge (hL : LipschitzOnWith K φ (Icc 0 1)) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hsu : s ≠ u) : -(K : ℝ) ≤ slope φ s u ∧ slope φ s u ≤ K := by
  have h := hL.dist_le_mul u hu s hs
  rw [Real.dist_eq, Real.dist_eq] at h
  have hne : u - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsu)
  rw [slope_def_field]
  have habs : |(φ u - φ s) / (u - s)| ≤ K := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
    exact h
  exact abs_le.mp habs

/-- The right derivative of a convex Lipschitz function exists on `[0, 1)`. -/
theorem hasDerivWithinAt_Ioi (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt φ (derivWithin φ (Ioi s) s) (Ioi s) s := by
  have sub : Ioo s 1 ⊆ {y | y ∈ Icc (0 : ℝ) 1 ∧ s < y} :=
    fun u hu => ⟨⟨hs.1.trans hu.1.le, hu.2.le⟩, hu.1⟩
  have mono := (hφ.monotoneOn_slope_gt ⟨hs.1, hs.2.le⟩).mono sub
  have bdd : BddBelow (slope φ s '' Ioo s 1) := by
    refine ⟨-(K : ℝ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (slope_ge hL ⟨hs.1, hs.2.le⟩ (sub hu).1 hu.1.ne).1
  have lim := mono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hs.2) bdd
  have d : HasDerivWithinAt φ (sInf (slope φ s '' Ioo s 1)) (Ioi s) s :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr lim
  exact d.differentiableWithinAt.hasDerivWithinAt

/-- The left derivative of a convex Lipschitz function exists on `(0, 1]`. -/
theorem hasDerivWithinAt_Iio (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt φ (derivWithin φ (Iio s) s) (Iio s) s := by
  have sub : Ioo 0 s ⊆ {y | y ∈ Icc (0 : ℝ) 1 ∧ y < s} :=
    fun u hu => ⟨⟨hu.1.le, hu.2.le.trans hs.2⟩, hu.2⟩
  have mono := (hφ.monotoneOn_slope_lt ⟨hs.1.le, hs.2⟩).mono sub
  have bdd : BddAbove (slope φ s '' Ioo 0 s) := by
    refine ⟨(K : ℝ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (slope_ge hL ⟨hs.1.le, hs.2⟩ (sub hu).1 hu.2.ne').2
  have lim := mono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hs.1) bdd
  have d : HasDerivWithinAt φ (sSup (slope φ s '' Ioo 0 s)) (Iio s) s :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mpr lim
  exact d.differentiableWithinAt.hasDerivWithinAt

private theorem slope_right_tendsto (hφ : ConvexOn ℝ (Icc 0 1) φ)
    (hL : LipschitzOnWith K φ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (slope φ s) (𝓝[>] s) (𝓝 (derivWithin φ (Ioi s) s)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hasDerivWithinAt_Ioi hφ hL hs)

private theorem slope_left_tendsto (hφ : ConvexOn ℝ (Icc 0 1) φ)
    (hL : LipschitzOnWith K φ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Tendsto (slope φ s) (𝓝[<] s) (𝓝 (derivWithin φ (Iio s) s)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp (hasDerivWithinAt_Iio hφ hL hs)

private theorem le_slope_of_subgradient {s ξ u : ℝ} (h : Subgradient φ s ξ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hsu : s < u) : ξ ≤ slope φ s u := by
  have := h u hu
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hsu)]
  linarith

private theorem slope_le_of_subgradient {s ξ u : ℝ} (h : Subgradient φ s ξ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hus : u < s) : slope φ s u ≤ ξ := by
  have := h u hu
  rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.mpr hus)]
  linarith

/-- A supporting slope at `s < 1` is at most the right derivative. -/
theorem Subgradient.le_right (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    {s ξ : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h : Subgradient φ s ξ) :
    ξ ≤ derivWithin φ (Ioi s) s := by
  refine ge_of_tendsto (slope_right_tendsto hφ hL hs) ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with u hu
  exact le_slope_of_subgradient h ⟨hs.1.trans hu.1.le, hu.2.le⟩ hu.1

/-- A supporting slope at `s > 0` is at least the left derivative. -/
theorem Subgradient.left_le (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    {s ξ : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (h : Subgradient φ s ξ) :
    derivWithin φ (Iio s) s ≤ ξ := by
  refine le_of_tendsto (slope_left_tendsto hφ hL hs) ?_
  filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu
  exact slope_le_of_subgradient h ⟨hu.1.le, hu.2.le.trans hs.2⟩ hu.2

/-- Every slope between the one-sided derivatives supports `φ`. At the ends the missing side is
unconstrained. -/
theorem subgradient_of_between (hφ : ConvexOn ℝ (Icc 0 1) φ) (hL : LipschitzOnWith K φ (Icc 0 1))
    {s ξ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : s < 1 → ξ ≤ derivWithin φ (Ioi s) s)
    (hl : 0 < s → derivWithin φ (Iio s) s ≤ ξ) : Subgradient φ s ξ := by
  intro u hu
  rcases lt_trichotomy s u with hsu | rfl | hus
  · have hR := hr (hsu.trans_le hu.2)
    have hd := (hasDerivWithinAt_Ioi hφ hL ⟨hs.1, hsu.trans_le hu.2⟩).differentiableWithinAt
    have := (hR.trans (hφ.rightDeriv_le_slope hs hu hsu hd))
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hsu)] at this
    linarith
  · simp
  · have hLe := hl (hu.1.trans_lt hus)
    have hd := (hasDerivWithinAt_Iio hφ hL ⟨hu.1.trans_lt hus, hs.2⟩).differentiableWithinAt
    have := (hφ.slope_le_leftDeriv hu hs hus hd).trans hLe
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hus)] at this
    nlinarith

/-- G3, right side: supporting slopes at points approaching `s₀` from the right converge to the
right derivative at `s₀`. -/
theorem tendsto_right_derivative (hφ : ConvexOn ℝ (Icc 0 1) φ)
    (hL : LipschitzOnWith K φ (Icc 0 1)) {s₀ : ℝ} (h₀ : 0 ≤ s₀) {s ξ : ℕ → ℝ}
    (hs : ∀ k, s k ∈ Ioc s₀ 1) (hlim : Tendsto s atTop (𝓝 s₀))
    (hξ : ∀ k, Subgradient φ (s k) (ξ k)) :
    Tendsto ξ atTop (𝓝 (derivWithin φ (Ioi s₀) s₀)) := by
  have hs₁ : s₀ < 1 := (hs 0).1.trans_le (hs 0).2
  have mem : ∀ k, s k ∈ Icc (0 : ℝ) 1 := fun k => ⟨h₀.trans (hs k).1.le, (hs k).2⟩
  have within : Tendsto s atTop (𝓝[>] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun k => (hs k).1⟩
  have toR := (slope_right_tendsto hφ hL ⟨h₀, hs₁⟩).comp within
  have cont : Tendsto (fun k => φ (s k)) atTop (𝓝 (φ s₀)) :=
    ((hL.continuousOn s₀ ⟨h₀, hs₁.le⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall mem⟩)
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun m hm => ?_⟩
  · filter_upwards [(tendsto_order.mp toR).1 l hl] with k hk
    have hle : slope φ (s k) s₀ ≤ ξ k :=
      slope_le_of_subgradient (hξ k) ⟨h₀, hs₁.le⟩ (hs k).1
    rw [slope_comm] at hle
    exact hk.trans_le hle
  · obtain ⟨u, hu, hum⟩ : ∃ u ∈ Ioo s₀ 1, slope φ s₀ u < m := by
      have ev := (tendsto_order.mp (slope_right_tendsto hφ hL ⟨h₀, hs₁⟩)).2 m hm
      obtain ⟨u, hu₁, hu₂⟩ := (ev.and (Ioo_mem_nhdsGT hs₁)).exists
      exact ⟨u, hu₂, hu₁⟩
    have huk : Tendsto (fun k => slope φ (s k) u) atTop (𝓝 (slope φ s₀ u)) := by
      simp only [slope_def_field]
      exact ((tendsto_const_nhds.sub cont).div (tendsto_const_nhds.sub hlim)
        (sub_ne_zero.mpr hu.1.ne'))
    filter_upwards [(tendsto_order.mp huk).2 m hum, (tendsto_order.mp hlim).2 u hu.1]
      with k hk hku
    exact (le_slope_of_subgradient (hξ k) ⟨h₀.trans hu.1.le, hu.2.le⟩ hku).trans_lt hk

/-- G3, left side: supporting slopes at points approaching `s₀` from the left converge to the
left derivative at `s₀`. -/
theorem tendsto_left_derivative (hφ : ConvexOn ℝ (Icc 0 1) φ)
    (hL : LipschitzOnWith K φ (Icc 0 1)) {s₀ : ℝ} (h₁ : s₀ ≤ 1) {s ξ : ℕ → ℝ}
    (hs : ∀ k, s k ∈ Ico 0 s₀) (hlim : Tendsto s atTop (𝓝 s₀))
    (hξ : ∀ k, Subgradient φ (s k) (ξ k)) :
    Tendsto ξ atTop (𝓝 (derivWithin φ (Iio s₀) s₀)) := by
  have hs₀ : 0 < s₀ := (hs 0).1.trans_lt (hs 0).2
  have mem : ∀ k, s k ∈ Icc (0 : ℝ) 1 := fun k => ⟨(hs k).1, (hs k).2.le.trans h₁⟩
  have within : Tendsto s atTop (𝓝[<] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun k => (hs k).2⟩
  have toL := (slope_left_tendsto hφ hL ⟨hs₀, h₁⟩).comp within
  have cont : Tendsto (fun k => φ (s k)) atTop (𝓝 (φ s₀)) :=
    ((hL.continuousOn s₀ ⟨hs₀.le, h₁⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall mem⟩)
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun m hm => ?_⟩
  · obtain ⟨u, hu, hul⟩ : ∃ u ∈ Ioo 0 s₀, l < slope φ s₀ u := by
      have ev := (tendsto_order.mp (slope_left_tendsto hφ hL ⟨hs₀, h₁⟩)).1 l hl
      obtain ⟨u, hu₁, hu₂⟩ := (ev.and (Ioo_mem_nhdsLT hs₀)).exists
      exact ⟨u, hu₂, hu₁⟩
    have huk : Tendsto (fun k => slope φ (s k) u) atTop (𝓝 (slope φ s₀ u)) := by
      simp only [slope_def_field]
      exact ((tendsto_const_nhds.sub cont).div (tendsto_const_nhds.sub hlim)
        (sub_ne_zero.mpr hu.2.ne))
    filter_upwards [(tendsto_order.mp huk).1 l hul, (tendsto_order.mp hlim).1 u hu.2]
      with k hk hku
    exact hk.trans_le (slope_le_of_subgradient (hξ k) ⟨hu.1.le, hu.2.le.trans h₁⟩ hku)
  · filter_upwards [(tendsto_order.mp toL).2 m hm] with k hk
    have hle : ξ k ≤ slope φ (s k) s₀ :=
      le_slope_of_subgradient (hξ k) ⟨hs₀.le, h₁⟩ (hs k).2
    rw [slope_comm] at hle
    exact hle.trans_lt hk

private theorem sum_right (hφ₁ : ConvexOn ℝ (Icc 0 1) φ) {ψ : ℝ → ℝ} {K' : ℝ≥0}
    (hψ : ConvexOn ℝ (Icc 0 1) ψ) (hL₁ : LipschitzOnWith K φ (Icc 0 1))
    (hL₂ : LipschitzOnWith K' ψ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => φ u + ψ u)
      (derivWithin φ (Ioi s) s + derivWithin ψ (Ioi s) s) (Ioi s) s :=
  (hasDerivWithinAt_Ioi hφ₁ hL₁ hs).add (hasDerivWithinAt_Ioi hψ hL₂ hs)

private theorem sum_left (hφ₁ : ConvexOn ℝ (Icc 0 1) φ) {ψ : ℝ → ℝ} {K' : ℝ≥0}
    (hψ : ConvexOn ℝ (Icc 0 1) ψ) (hL₁ : LipschitzOnWith K φ (Icc 0 1))
    (hL₂ : LipschitzOnWith K' ψ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => φ u + ψ u)
      (derivWithin φ (Iio s) s + derivWithin ψ (Iio s) s) (Iio s) s :=
  (hasDerivWithinAt_Iio hφ₁ hL₁ hs).add (hasDerivWithinAt_Iio hψ hL₂ hs)

/-- At a minimizer of `φ + ψ` on `[0, 1]` below `1`, the right derivatives sum to at least `0`. -/
theorem IsMinOn.right_nonneg (hφ : ConvexOn ℝ (Icc 0 1) φ) {ψ : ℝ → ℝ} {K' : ℝ≥0}
    (hψ : ConvexOn ℝ (Icc 0 1) ψ) (hL₁ : LipschitzOnWith K φ (Icc 0 1))
    (hL₂ : LipschitzOnWith K' ψ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hmin : IsMinOn (fun u => φ u + ψ u) (Icc 0 1) s) :
    0 ≤ derivWithin φ (Ioi s) s + derivWithin ψ (Ioi s) s := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (sum_right hφ hψ hL₁ hL₂ hs)
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with u hu
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin ⟨hs.1.trans hu.1.le, hu.2.le⟩))
    (sub_pos.mpr hu.1).le

/-- At a minimizer of `φ + ψ` on `[0, 1]` above `0`, the left derivatives sum to at most `0`. -/
theorem IsMinOn.left_nonpos (hφ : ConvexOn ℝ (Icc 0 1) φ) {ψ : ℝ → ℝ} {K' : ℝ≥0}
    (hψ : ConvexOn ℝ (Icc 0 1) ψ) (hL₁ : LipschitzOnWith K φ (Icc 0 1))
    (hL₂ : LipschitzOnWith K' ψ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hmin : IsMinOn (fun u => φ u + ψ u) (Icc 0 1) s) :
    derivWithin φ (Iio s) s + derivWithin ψ (Iio s) s ≤ 0 := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (sum_left hφ hψ hL₁ hL₂ hs)
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨hu.1.le, hu.2.le.trans hs.2⟩))
    (sub_neg.mpr hu.2).le

/-- Two intervals whose sum contains `0` contain two cancelling points. -/
theorem exists_cancel {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hl : a₁ + a₂ ≤ 0)
    (hr : 0 ≤ b₁ + b₂) : ∃ ξ₁ ∈ Icc a₁ b₁, ∃ ξ₂ ∈ Icc a₂ b₂, ξ₁ + ξ₂ = 0 := by
  refine ⟨max a₁ (-b₂), ⟨le_max_left _ _, max_le h₁ (by linarith)⟩, -max a₁ (-b₂), ⟨?_, ?_⟩,
    by ring⟩
  · exact le_neg.mpr (max_le (by linarith) (by linarith))
  · exact neg_le.mpr (le_max_right _ _)

/-- G3 at an interior minimizer of `φ + ψ`: the one-sided derivative sums straddle `0` and two
supporting slopes cancel. -/
theorem IsMinOn.interior_slopes (hφ : ConvexOn ℝ (Icc 0 1) φ) {ψ : ℝ → ℝ} {K' : ℝ≥0}
    (hψ : ConvexOn ℝ (Icc 0 1) ψ) (hL₁ : LipschitzOnWith K φ (Icc 0 1))
    (hL₂ : LipschitzOnWith K' ψ (Icc 0 1)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (fun u => φ u + ψ u) (Icc 0 1) s) :
    derivWithin φ (Iio s) s + derivWithin ψ (Iio s) s ≤ 0 ∧
      0 ≤ derivWithin φ (Ioi s) s + derivWithin ψ (Ioi s) s ∧
      ∃ ξ₁ ξ₂, Subgradient φ s ξ₁ ∧ Subgradient ψ s ξ₂ ∧ ξ₁ + ξ₂ = 0 := by
  have hl := IsMinOn.left_nonpos hφ hψ hL₁ hL₂ ⟨hs.1, hs.2.le⟩ hmin
  have hr := IsMinOn.right_nonneg hφ hψ hL₁ hL₂ ⟨hs.1.le, hs.2⟩ hmin
  have i : s ∈ interior (Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  obtain ⟨ξ₁, m₁, ξ₂, m₂, h⟩ := exists_cancel (hφ.leftDeriv_le_rightDeriv_of_mem_interior i)
    (hψ.leftDeriv_le_rightDeriv_of_mem_interior i) hl hr
  exact ⟨hl, hr, ξ₁, ξ₂,
    subgradient_of_between hφ hL₁ ⟨hs.1.le, hs.2.le⟩ (fun _ => m₁.2) (fun _ => m₁.1),
    subgradient_of_between hψ hL₂ ⟨hs.1.le, hs.2.le⟩ (fun _ => m₂.2) (fun _ => m₂.1), h⟩

end Scalar

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
