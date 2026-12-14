import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Variation
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.TwoCellCount

/-! # Transfer of rate mass from minimality among graphs (J1)

Progress `s`, ordinate `y`, slope `y' = deriv y`, integrand `F (s, y) w`. A competitor on
`[a, b]`, `a ≤ b`, in a state set `W` (`GraphAdmissible`) is Lipschitz on `[a, b]`, has slope in
`[0, 1]` almost everywhere on `(a, b)`, states `(s, Y s) ∈ W` on `[a, b]` and integrable
action. The class is Lipschitz rather than `C¹` because the blend below has corners at `α` and
`β`.
`GraphMinimal`: least `graphAction` among competitors with the same end values.

`transfer_of_graphMinimal` derives the `transfer` hypothesis of `Threshold.clamped_momentum`
for a graph minimizer in an open state set, differentiable on `(a, b)` with continuous slope
there, whose route `(s, y s, y' s)` lies in an open set where `(s, y, w) ↦ F (s, y) w` is `C¹`,
and any `Φ` with `Φ' = F_y` along the route. For `[α, β] ⊆ (a, b)` and `z` with the mass of
`y'` on `[α, β]`, the competitor is the blend `y + ε ∫ u in α..clamp s, (z u - y' u)`,
`clamp s = max α (min s β)`: it equals `y` off `[α, β]` because the masses agree, its slope is
`y' + ε (z - y')` on `(α, β)`, and for small `ε ≥ 0` it is admissible. Only `ε > 0` is used.
`Threshold.slope_transfer_of_blend_minimality` turns the one-sided comparison into the
inequality.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open JunctionCount (slopeDeriv stateDeriv)
open Threshold (primitive_bound perturbation_mem slope_transfer_of_blend_minimality)

/-- A competitor graph on `[a, b]`, `a ≤ b`, in the state set `W`. -/
structure GraphAdmissible (F : ℝ × ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ)) (a b : ℝ) (Y : ℝ → ℝ) :
    Prop where
  lipschitz : ∃ K, LipschitzOnWith K Y (Icc a b)
  slope : ∀ᵐ s ∂volume.restrict (Ioo a b), deriv Y s ∈ Icc (0 : ℝ) 1
  mem : ∀ s ∈ Icc a b, (s, Y s) ∈ W
  finite : IntervalIntegrable (fun s => F (s, Y s) (deriv Y s)) volume a b
  ordered : a ≤ b

/-- `∫ s in a..b, F (s, Y s) (deriv Y s)`. -/
noncomputable def graphAction (F : ℝ × ℝ → ℝ → ℝ) (a b : ℝ) (Y : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, F (s, Y s) (deriv Y s)

/-- Least graph action among competitors in `W` with the same end values. -/
structure GraphMinimal (F : ℝ × ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ)) (a b : ℝ) (y : ℝ → ℝ) :
    Prop where
  admissible : GraphAdmissible F W a b y
  minimal : ∀ Y, GraphAdmissible F W a b Y → Y a = y a → Y b = y b →
    graphAction F a b y ≤ graphAction F a b Y

/-! ## Partial derivatives of the uncurried integrand -/

section Partials

variable {F : ℝ × ℝ → ℝ → ℝ} {s y w : ℝ}

theorem hasDerivAt_slope_of_uncurry
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w)) :
    HasDerivAt (F (s, y))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w) (0, 0, 1)) w := by
  have hl : HasDerivAt (fun u : ℝ => ((s, y, u) : ℝ × ℝ × ℝ)) (0, 0, 1) w :=
    (hasDerivAt_const w s).prodMk ((hasDerivAt_const w y).prodMk (hasDerivAt_id w))
  exact h.hasFDerivAt.comp_hasDerivAt w hl

theorem hasDerivAt_state_of_uncurry
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w)) :
    HasDerivAt (fun y' => F (s, y') w)
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w) (0, 1, 0)) y := by
  have hl : HasDerivAt (fun v : ℝ => ((s, v, w) : ℝ × ℝ × ℝ)) (0, 1, 0) y :=
    (hasDerivAt_const y s).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y w))
  exact h.hasFDerivAt.comp_hasDerivAt y hl

theorem fderiv_slope_eq
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w)) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w) (0, 0, 1) =
      slopeDeriv F (s, y) w :=
  (hasDerivAt_slope_of_uncurry h).deriv.symm

theorem fderiv_state_eq
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w)) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) (s, y, w) (0, 1, 0) =
      stateDeriv F (s, y) w :=
  (hasDerivAt_state_of_uncurry h).deriv.symm

end Partials

/-! ## The blend -/

section Bump

variable {w z : ℝ → ℝ} {α β s : ℝ}

/-- `∫ u in α..clamp s, (z u - w u)` with `clamp s = max α (min s β)`. -/
noncomputable def bump (w z : ℝ → ℝ) (α β s : ℝ) : ℝ := ∫ u in α..max α (min s β), (z u - w u)

theorem bump_of_mem (h : s ∈ Icc α β) : bump w z α β s = ∫ u in α..s, (z u - w u) := by
  rw [bump, min_eq_left h.2, max_eq_right h.1]

theorem bump_of_le (hαβ : α ≤ β) (h : s ≤ α) : bump w z α β s = 0 := by
  rw [bump, min_eq_left (h.trans hαβ), max_eq_left h, intervalIntegral.integral_same]

theorem bump_of_ge (hαβ : α ≤ β) (h : β ≤ s) (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc α β)) (hmass : ∫ u in α..β, z u = ∫ u in α..β, w u) :
    bump w z α β s = 0 := by
  rw [bump, min_eq_right h, max_eq_right hαβ, intervalIntegral.integral_sub
    (hz.intervalIntegrable_of_Icc hαβ) (hw.intervalIntegrable_of_Icc hαβ), hmass, sub_self]

theorem bump_hasDerivAt (hz : ContinuousOn z (Icc α β)) (hw : ContinuousOn w (Icc α β))
    (hs : s ∈ Ioo α β) : HasDerivAt (bump w z α β) (z s - w s) s := by
  have hd : ContinuousOn (fun u => z u - w u) (Icc α β) := hz.sub hw
  have ftc : HasDerivAt (fun t => ∫ u in α..t, (z u - w u)) (z s - w s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hd.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hd.mono Ioo_subset_Icc_self) s hs)
      (hd.continuousAt (Icc_mem_nhds hs.1 hs.2))
  refine ftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact bump_of_mem (Ioo_subset_Icc_self ht)

/-- Off `[α, β]` the bump vanishes near `s`. -/
theorem bump_eventually_zero (hαβ : α ≤ β) (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc α β)) (hmass : ∫ u in α..β, z u = ∫ u in α..β, w u)
    (hs : s ∉ Icc α β) : bump w z α β =ᶠ[𝓝 s] fun _ => 0 := by
  rcases not_and_or.1 hs with h | h
  · filter_upwards [Iio_mem_nhds (not_le.1 h)] with t ht
    exact bump_of_le hαβ (le_of_lt ht)
  · filter_upwards [Ioi_mem_nhds (not_le.1 h)] with t ht
    exact bump_of_ge hαβ (le_of_lt ht) hz hw hmass

/-- `|bump s - bump t| ≤ Z |s - t|` when `|z - w| ≤ Z` on `[α, β]`. -/
theorem bump_lipschitz (hαβ : α ≤ β) (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc α β)) {Z : ℝ} (hZ : ∀ u ∈ Icc α β, |z u - w u| ≤ Z) (s t : ℝ) :
    |bump w z α β s - bump w z α β t| ≤ Z * |s - t| := by
  have hd : ContinuousOn (fun u => z u - w u) (Icc α β) := hz.sub hw
  set c : ℝ → ℝ := fun x => max α (min x β)
  have cmem : ∀ x, c x ∈ Icc α β := fun x =>
    ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩
  have int : ∀ x, IntervalIntegrable (fun u => z u - w u) volume α (c x) := fun x =>
    (hd.mono (Icc_subset_Icc le_rfl (cmem x).2)).intervalIntegrable_of_Icc (cmem x).1
  have e : bump w z α β s - bump w z α β t = ∫ u in c t..c s, (z u - w u) := by
    simp only [bump]
    exact intervalIntegral.integral_interval_sub_left (int s) (int t)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := c t) (b := c s)
    (f := fun u => z u - w u) (C := Z) fun u hu => by
      rw [Real.norm_eq_abs]
      refine hZ u ⟨?_, ?_⟩
      · rcases le_total (c t) (c s) with h | h
        · rw [uIoc_of_le h] at hu; exact (cmem t).1.trans hu.1.le
        · rw [uIoc_of_ge h] at hu; exact (cmem s).1.trans hu.1.le
      · rcases le_total (c t) (c s) with h | h
        · rw [uIoc_of_le h] at hu; exact hu.2.trans (cmem s).2
        · rw [uIoc_of_ge h] at hu; exact hu.2.trans (cmem t).2
  have hc : |c s - c t| ≤ |s - t| := by
    have h1 : |min s β - min t β| ≤ |s - t| :=
      (abs_min_sub_min_le_max s β t β).trans (by simp)
    exact (abs_max_sub_max_le_max α (min s β) α (min t β)).trans (by simpa using h1)
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans (hZ α ⟨le_rfl, hαβ⟩)
  rw [e, ← Real.norm_eq_abs]
  refine hb.trans ?_
  rw [abs_sub_comm (c s)] at hc
  exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hc) Z0

theorem bump_continuous (hαβ : α ≤ β) (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc α β)) : Continuous (bump w z α β) := by
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.sub hw)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |Z|) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg Z)]
  exact bump_lipschitz hαβ hz hw (fun u hu => (hZ u hu).trans (le_abs_self Z)) s t

end Bump

/-! ## The transfer from minimality -/

/-- Splitting a graph action at `α ≤ β` inside `[a, b]`. -/
theorem integral_split {f : ℝ → ℝ} {a b α β : ℝ} (haα : a ≤ α) (hαβ : α ≤ β) (hβb : β ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ∫ s in a..b, f s = (∫ s in a..α, f s) + (∫ s in α..β, f s) + ∫ s in β..b, f s := by
  have sub : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y := by
    intro x y hx hxy hy
    refine hf.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le (hx.trans (hxy.trans hy))]
    exact Icc_subset_Icc hx hy
  rw [← intervalIntegral.integral_add_adjacent_intervals (sub a α le_rfl haα (hαβ.trans hβb))
      (sub α b haα (hαβ.trans hβb) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (sub α β haα hαβ hβb)
      (sub β b (haα.trans hαβ) hβb le_rfl)]
  ring

/-- **J1.** Transfer of rate mass from minimality among graphs. Let `y` minimize the graph
action in an open state set `W`, be differentiable on `(a, b)` with continuous slope there, and
let `(s, y s, deriv y s)` lie in an open `U` on which `(s, y, w) ↦ F (s, y) w` is `C¹`. For `Φ`
with `Φ' = F_y` along the route on `(a, b)`, the `transfer` hypothesis of
`Threshold.clamped_momentum` holds with `w = deriv y` and `Fw s = F_w (s, y s, deriv y s)`. -/
theorem transfer_of_graphMinimal {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) U) {a b : ℝ} {y : ℝ → ℝ}
    (hmin : GraphMinimal F W a b y) (hy : ∀ s ∈ Ioo a b, DifferentiableAt ℝ y s)
    (hw : ContinuousOn (deriv y) (Ioo a b)) (hU' : ∀ s ∈ Ioo a b, (s, y s, deriv y s) ∈ U)
    {Φ : ℝ → ℝ} (hΦ : ∀ s ∈ Ioo a b, HasDerivAt Φ (stateDeriv F (s, y s) (deriv y s)) s) :
    ∀ α β, α < β → Icc α β ⊆ Ioo a b → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ s ∈ Icc α β, 0 ≤ z s ∧ z s ≤ 1) → ∫ s in α..β, z s = ∫ s in α..β, deriv y s →
      0 ≤ ∫ s in α..β, (slopeDeriv F (s, y s) (deriv y s) - Φ s) * (z s - deriv y s) := by
  intro α β hαβ hsub z hz hz01 hmass
  set w : ℝ → ℝ := deriv y with hwdef
  set Fu : ℝ × ℝ × ℝ → ℝ := fun p => F (p.1, p.2.1) p.2.2 with hFu
  have haα : a < α := (hsub ⟨le_rfl, hαβ.le⟩).1
  have hβb : β < b := (hsub ⟨hαβ.le, le_rfl⟩).2
  have hwc : ContinuousOn w (Icc α β) := hw.mono hsub
  have hyc : ContinuousOn y (Icc α β) := fun s hs =>
    (hy s (hsub hs)).continuousAt.continuousWithinAt
  have diffU : ∀ s ∈ Ioo a b, DifferentiableAt ℝ Fu (s, y s, w s) := fun s hs =>
    ((hF.differentiableOn one_ne_zero) _ (hU' s hs)).differentiableAt (hU.mem_nhds (hU' s hs))
  have hΦ' : ∀ s ∈ Icc α β, HasDerivAt Φ (fderiv ℝ Fu (s, y s, w s) (0, 1, 0)) s := by
    intro s hs
    rw [fderiv_state_eq (diffU s (hsub hs))]
    exact hΦ s (hsub hs)
  -- The blend and its derivative.
  set B : ℝ → ℝ := bump w z α β with hB
  set Y : ℝ → ℝ → ℝ := fun ε s => y s + ε * B s with hY
  have dmid : ∀ ε, ∀ s ∈ Ioo α β, HasDerivAt (Y ε) (w s + ε * (z s - w s)) s := fun ε s hs =>
    (hy s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt.add
      ((bump_hasDerivAt hz hwc hs).const_mul ε)
  have Beq : ∀ s ∉ Icc α β, B =ᶠ[𝓝 s] fun _ => 0 := fun s hs =>
    bump_eventually_zero hαβ.le hz hwc hmass hs
  have dout : ∀ ε, ∀ s ∈ Ioo a b, s ∉ Icc α β → HasDerivAt (Y ε) (w s) s := by
    intro ε s hs hn
    refine (hy s hs).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Beq s hn] with t ht
    simp only [Y, ht, mul_zero, add_zero]
  have Bout : ∀ s ∉ Icc α β, B s = 0 := fun s hs => (Beq s hs).self_of_nhds
  -- Bounds for small blends.
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.sub hwc)
  have hZ' : ∀ s ∈ Icc α β, |z s - w s| ≤ Z := fun s hs => by
    have := hZ s hs; rwa [Real.norm_eq_abs] at this
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans (hZ' α ⟨le_rfl, hαβ.le⟩)
  have Bbd : ∀ s ∈ Icc α β, |B s| ≤ Z * (β - α) := fun s hs => by
    rw [hB, bump_of_mem hs]; exact primitive_bound hs hZ'
  obtain ⟨δW, δWpos, hδW⟩ := perturbation_mem (r := fun s => ((s, y s) : ℝ × ℝ)) hW
    (continuousOn_id.prodMk hyc)
    (fun s hs => hmin.admissible.mem s ⟨haα.le.trans hs.1, hs.2.trans hβb.le⟩)
  obtain ⟨δU, δUpos, hδU⟩ := perturbation_mem (r := fun s => ((s, y s, w s) : ℝ × ℝ × ℝ)) hU
    (continuousOn_id.prodMk (hyc.prodMk hwc)) (fun s hs => hU' s (hsub hs))
  set M := Z * (β - α) + Z + 1 with hM
  have Mpos : 0 < M := by have := sub_pos.2 hαβ; positivity
  set ε₁ := min 1 (min δW δU / M) with hε₁
  have ε₁pos : 0 < ε₁ := lt_min one_pos (div_pos (lt_min δWpos δUpos) Mpos)
  have small : ∀ ε ∈ Icc 0 ε₁, ε * M ≤ min δW δU := fun ε hε => by
    have := hε.2.trans (min_le_right _ _)
    rwa [le_div_iff₀ Mpos] at this
  have inW : ∀ ε ∈ Icc 0 ε₁, ∀ s ∈ Icc a b, (s, Y ε s) ∈ W := by
    intro ε hε s hs
    by_cases hm : s ∈ Icc α β
    · have h := hδW s hm ((0 : ℝ), ε * B s) (by
        rw [norm_prod_le_iff]
        refine ⟨by simpa using δWpos.le, ?_⟩
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hε.1]
        have h0 := mul_nonneg Z0 (sub_nonneg.2 hαβ.le)
        calc ε * |B s| ≤ ε * M := mul_le_mul_of_nonneg_left (by linarith [Bbd s hm]) hε.1
          _ ≤ min δW δU := small ε hε
          _ ≤ δW := min_le_left _ _)
      simpa [Y] using h
    · simpa [Y, Bout s hm] using hmin.admissible.mem s hs
  have inU : ∀ ε ∈ Icc 0 ε₁, ∀ s ∈ Icc α β,
      (s, y s, w s) + ε • ((0 : ℝ), B s, z s - w s) ∈ U := by
    intro ε hε s hs
    refine hδU s hs _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1]
    have hn : ‖((0 : ℝ), B s, z s - w s)‖ ≤ M := by
      rw [norm_prod_le_iff, norm_prod_le_iff]
      have h0 := mul_nonneg Z0 (sub_nonneg.2 hαβ.le)
      refine ⟨by simpa using Mpos.le, ?_, ?_⟩
      · simp only [Real.norm_eq_abs]; linarith [Bbd s hs]
      · simp only [Real.norm_eq_abs]; linarith [hZ' s hs]
    calc ε * ‖((0 : ℝ), B s, z s - w s)‖ ≤ ε * M := mul_le_mul_of_nonneg_left hn hε.1
      _ ≤ min δW δU := small ε hε
      _ ≤ δU := min_le_right _ _
  -- The middle integrand along the blend is continuous on `[α, β]`.
  have hBc : Continuous B := bump_continuous hαβ.le hz hwc
  have midc : ∀ ε ∈ Icc 0 ε₁, ContinuousOn
      (fun s => Fu ((s, y s, w s) + ε • ((0 : ℝ), B s, z s - w s))) (Icc α β) := by
    intro ε hε
    refine hF.continuousOn.comp ?_ (fun s hs => inU ε hε s hs)
    exact (continuousOn_id.prodMk (hyc.prodMk hwc)).add
      (continuousOn_const.smul (continuousOn_const.prodMk (hBc.continuousOn.prodMk
        (hz.sub hwc))))
  have midEq : ∀ ε, EqOn (fun s => F (s, Y ε s) (deriv (Y ε) s))
      (fun s => Fu ((s, y s, w s) + ε • ((0 : ℝ), B s, z s - w s))) (Ioo α β) := by
    intro ε s hs
    simp only [(dmid ε s hs).deriv, Fu, Y, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
      add_zero]
  have outEq : ∀ ε, ∀ s ∈ Ioo a b, s ∉ Icc α β →
      F (s, Y ε s) (deriv (Y ε) s) = F (s, y s) (deriv y s) := by
    intro ε s hs hn
    rw [(dout ε s hs hn).deriv]
    simp only [Y, Bout s hn, mul_zero, add_zero, w]
  have fin := hmin.admissible.finite
  have finSub : ∀ x x', a ≤ x → x ≤ x' → x' ≤ b →
      IntervalIntegrable (fun s => F (s, y s) (deriv y s)) volume x x' := by
    intro x x' hx hxx hx'
    refine fin.mono_set ?_
    rw [uIcc_of_le hxx, uIcc_of_le (hx.trans (hxx.trans hx'))]
    exact Icc_subset_Icc hx hx'
  have leftInt : ∀ ε, IntervalIntegrable (fun s => F (s, Y ε s) (deriv (Y ε) s)) volume a α :=
    fun ε => (finSub a α le_rfl haα.le (hαβ.le.trans hβb.le)).congr_uIoo fun s hs => by
      rw [uIoo_of_le haα.le] at hs
      exact (outEq ε s ⟨hs.1, hs.2.trans (hαβ.trans hβb)⟩ fun h => absurd h.1 (not_le.2 hs.2)).symm
  have rightInt : ∀ ε, IntervalIntegrable (fun s => F (s, Y ε s) (deriv (Y ε) s)) volume β b :=
    fun ε => (finSub β b (haα.le.trans hαβ.le) hβb.le le_rfl).congr_uIoo fun s hs => by
      rw [uIoo_of_le hβb.le] at hs
      exact (outEq ε s ⟨haα.trans (hαβ.trans hs.1), hs.2⟩
        fun h => absurd h.2 (not_le.2 hs.1)).symm
  have midInt : ∀ ε ∈ Icc 0 ε₁,
      IntervalIntegrable (fun s => F (s, Y ε s) (deriv (Y ε) s)) volume α β := fun ε hε =>
    ((midc ε hε).intervalIntegrable_of_Icc hαβ.le).congr_uIoo fun s hs => by
      rw [uIoo_of_le hαβ.le] at hs
      exact (midEq ε hs).symm
  -- Admissibility of small blends.
  obtain ⟨Ky, hKy⟩ := hmin.admissible.lipschitz
  have adm : ∀ ε ∈ Icc 0 ε₁, GraphAdmissible F W a b (Y ε) := by
    intro ε hε
    have ε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
    refine ⟨⟨Ky + Real.toNNReal (ε * Z), ?_⟩, ?_, inW ε hε, ?_, hmin.admissible.ordered⟩
    · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hε.1 Z0)]
      have h1 := hKy.dist_le_mul s hs t ht
      rw [Real.dist_eq, Real.dist_eq] at h1
      have h2 := bump_lipschitz hαβ.le hz hwc hZ' s t
      have e : Y ε s - Y ε t = (y s - y t) + ε * (B s - B t) := by simp only [Y]; ring
      rw [e]
      calc |(y s - y t) + ε * (B s - B t)| ≤ |y s - y t| + |ε * (B s - B t)| :=
            abs_add_le _ _
        _ = |y s - y t| + ε * |B s - B t| := by rw [abs_mul, abs_of_nonneg hε.1]
        _ ≤ Ky * |s - t| + ε * (Z * |s - t|) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 hε.1)
        _ = (Ky + ε * Z) * |s - t| := by ring
    · have hs := hmin.admissible.slope
      rw [ae_restrict_iff' measurableSet_Ioo] at hs ⊢
      filter_upwards [hs, (volume : Measure ℝ).ae_ne α, (volume : Measure ℝ).ae_ne β]
        with s h1 h2 h3 hsab
      have hw01 := h1 hsab
      by_cases hm : s ∈ Icc α β
      · have hs' : s ∈ Ioo α β := ⟨lt_of_le_of_ne hm.1 (Ne.symm h2), lt_of_le_of_ne hm.2 h3⟩
        rw [(dmid ε s hs').deriv]
        obtain ⟨z0, z1⟩ := hz01 s hm
        obtain ⟨w0, w1⟩ := hw01
        constructor <;> nlinarith [hε.1]
      · rw [(dout ε s hsab hm).deriv]; exact hw01
    · exact ((leftInt ε).trans (midInt ε hε)).trans (rightInt ε)
  -- The one-sided comparison on `[α, β]`.
  have hmin' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ s in α..β, Fu (s, y s, w s) ≤
      ∫ s in α..β, Fu ((s, y s, w s) + ε • ((0 : ℝ), ∫ u in α..s, (z u - w u), z s - w s)) := by
    filter_upwards [Ioc_mem_nhdsGT ε₁pos] with ε hε
    have hε' : ε ∈ Icc 0 ε₁ := ⟨hε.1.le, hε.2⟩
    have ya : Y ε a = y a := by simp only [Y, bump_of_le hαβ.le haα.le, B, mul_zero, add_zero]
    have yb : Y ε b = y b := by
      simp only [Y, B, bump_of_ge hαβ.le hβb.le hz hwc hmass, mul_zero, add_zero]
    have cmp := hmin.minimal _ (adm ε hε') ya yb
    simp only [graphAction] at cmp
    rw [integral_split haα.le hαβ.le hβb.le fin,
      integral_split haα.le hαβ.le hβb.le (adm ε hε').finite] at cmp
    have eL : ∫ s in a..α, F (s, Y ε s) (deriv (Y ε) s) = ∫ s in a..α, F (s, y s) (deriv y s) :=
      intervalIntegral.integral_congr_uIoo fun s hs => by
        rw [uIoo_of_le haα.le] at hs
        exact outEq ε s ⟨hs.1, hs.2.trans (hαβ.trans hβb)⟩ fun h => absurd h.1 (not_le.2 hs.2)
    have eR : ∫ s in β..b, F (s, Y ε s) (deriv (Y ε) s) = ∫ s in β..b, F (s, y s) (deriv y s) :=
      intervalIntegral.integral_congr_uIoo fun s hs => by
        rw [uIoo_of_le hβb.le] at hs
        exact outEq ε s ⟨haα.trans (hαβ.trans hs.1), hs.2⟩ fun h => absurd h.2 (not_le.2 hs.1)
    have eM : ∫ s in α..β, F (s, Y ε s) (deriv (Y ε) s) =
        ∫ s in α..β, Fu ((s, y s, w s) + ε • ((0 : ℝ), ∫ u in α..s, (z u - w u), z s - w s)) :=
      intervalIntegral.integral_congr_uIoo fun s hs => by
        rw [uIoo_of_le hαβ.le] at hs
        have h := midEq ε hs
        simp only at h
        rw [h]
        simp only [B, bump_of_mem (Ioo_subset_Icc_self hs)]
    rw [eL, eR, eM] at cmp
    have e0 : ∫ s in α..β, Fu (s, y s, w s) = ∫ s in α..β, F (s, y s) (deriv y s) := rfl
    rw [e0]
    linarith
  have key := slope_transfer_of_blend_minimality hU hF hαβ hyc hwc (fun s hs => hU' s (hsub hs))
    hz hΦ' hmass hmin'
  refine key.trans_eq (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le hαβ.le] at hs
  have h := fderiv_slope_eq (diffU s (hsub hs))
  simp only [w] at h
  rw [h]

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
