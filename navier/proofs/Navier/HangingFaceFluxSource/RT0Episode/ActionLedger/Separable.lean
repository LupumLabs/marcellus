import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Unique

/-! # Flattening separable diagonal actions

For `a`, `c` continuous and positive on `[0, 1]` put `F_a(x) = ∫₀ˣ √a` and `F_c(y) = ∫₀ʸ √c`. Along
an absolutely continuous path `r` in the unit square the flattened path `w = (F_a(x₁), F_c(x₂))` is
absolutely continuous with `w' = (√a(x₁) x₁', √c(x₂) x₂')` almost everywhere. So the action
`a(x₁) x₁'² + c(x₂) x₂'²` of `r` is the Euclidean action of `w`, forward rates correspond, and the
integrals agree. Conversely every absolutely continuous path in `[0, F_a(1)] × [0, F_c(1)]` is the
flattening of one in the unit square. A region `L(x₁) ≤ x₂ ≤ U(x₁)` flattens to the region between
the graphs `F_c ∘ L ∘ F_a⁻¹` and `F_c ∘ U ∘ F_a⁻¹`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord rate AC)

noncomputable section

/-! ## Primitives of positive functions frozen outside an interval -/

/-- `g` frozen outside `[p, q]`. -/
def freeze (p q : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max p (min q x))

theorem clamp_mem {p q : ℝ} (hpq : p ≤ q) (x : ℝ) : max p (min q x) ∈ Icc p q :=
  ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩

theorem freeze_eq {p q : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc p q) : freeze p q g x = g x := by
  simp [freeze, min_eq_right hx.2, max_eq_right hx.1]

theorem freeze_continuous {p q : ℝ} (hpq : p ≤ q) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc p q)) :
    Continuous (freeze p q g) :=
  hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (clamp_mem hpq)

/-- `∫ₚˣ g` with `g` frozen outside `[p, q]`. -/
def prim (p q : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in p..x, freeze p q g y

theorem prim_self (p q : ℝ) (g : ℝ → ℝ) : prim p q g p = 0 := intervalIntegral.integral_same

theorem prim_eq {p q : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc p q) :
    prim p q g x = ∫ y in p..x, g y := by
  refine intervalIntegral.integral_congr fun y hy => freeze_eq ?_
  rw [uIcc_of_le hx.1] at hy
  exact ⟨hy.1, hy.2.trans hx.2⟩

/-- `p ≤ q` and `g` continuous and positive on `[p, q]`. -/
structure Positive (p q : ℝ) (g : ℝ → ℝ) : Prop where
  le : p ≤ q
  cont : ContinuousOn g (Icc p q)
  pos : ∀ x ∈ Icc p q, 0 < g x

namespace Positive

variable {p q : ℝ} {g : ℝ → ℝ}

theorem freeze_pos (h : Positive p q g) (x : ℝ) : 0 < freeze p q g x :=
  h.pos _ (clamp_mem h.le x)

theorem hasDerivAt (h : Positive p q g) (x : ℝ) : HasDerivAt (prim p q g) (freeze p q g x) x :=
  ((freeze_continuous h.le h.cont).integral_hasStrictDerivAt p x).hasDerivAt

theorem continuous (h : Positive p q g) : Continuous (prim p q g) :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt x).continuousAt

theorem strictMono (h : Positive p q g) : StrictMono (prim p q g) :=
  strictMono_of_hasDerivAt_pos h.hasDerivAt h.freeze_pos

/-- A positive floor of the frozen integrand. -/
theorem floor (h : Positive p q g) : ∃ m > 0, ∀ x, m ≤ freeze p q g x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.le) h.cont
  exact ⟨g x₀, h.pos _ hx₀, fun x => hmin (clamp_mem h.le x)⟩

/-- A bound of the frozen integrand. -/
theorem ceiling (h : Positive p q g) : ∃ M, ∀ x, ‖freeze p q g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  exact ⟨M, fun x => hM _ (clamp_mem h.le x)⟩

theorem gap (h : Positive p q g) {m : ℝ} (hm : ∀ x, m ≤ freeze p q g x) {x y : ℝ}
    (hxy : x ≤ y) : m * (y - x) ≤ prim p q g y - prim p q g x := by
  have mono : Monotone fun x => prim p q g x - m * x :=
    monotone_of_hasDerivAt_nonneg (fun x => (h.hasDerivAt x).sub ((hasDerivAt_id' x).const_mul m))
      fun x => by
        simp only [Pi.zero_apply, mul_one]
        linarith [hm x]
  have := mono hxy
  simp only at this
  linarith

theorem surjective (h : Positive p q g) : Function.Surjective (prim p q g) := by
  obtain ⟨m, hm, floor⟩ := h.floor
  refine h.continuous.surjective ?_ ?_
  · refine tendsto_atTop_atTop.2 fun b => ⟨max p (p + b / m), fun x hx => ?_⟩
    have g := h.gap floor ((le_max_left _ _).trans hx)
    rw [prim_self] at g
    have : b / m ≤ x - p := by linarith [(le_max_right p (p + b / m)).trans hx]
    have := mul_le_mul_of_nonneg_left this hm.le
    rw [mul_div_cancel₀ _ hm.ne'] at this
    linarith
  · refine tendsto_atBot_atBot.2 fun b => ⟨min p (p + b / m), fun x hx => ?_⟩
    have g := h.gap floor (hx.trans (min_le_left _ _))
    rw [prim_self] at g
    have : x - p ≤ b / m := by linarith [hx.trans (min_le_right p (p + b / m))]
    have := mul_le_mul_of_nonneg_left this hm.le
    rw [mul_div_cancel₀ _ hm.ne'] at this
    linarith

/-- The primitive as an order isomorphism of `ℝ`. -/
def iso (h : Positive p q g) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ h.strictMono h.surjective

theorem iso_apply (h : Positive p q g) (x : ℝ) : h.iso x = prim p q g x := rfl

theorem symm_prim (h : Positive p q g) (x : ℝ) : h.iso.symm (prim p q g x) = x :=
  StrictMono.orderIsoOfSurjective_symm_apply_self _ h.strictMono h.surjective x

theorem prim_symm (h : Positive p q g) (y : ℝ) : prim p q g (h.iso.symm y) = y :=
  StrictMono.orderIsoOfSurjective_self_symm_apply _ h.strictMono h.surjective y

theorem symm_hasDerivAt (h : Positive p q g) (y : ℝ) :
    HasDerivAt h.iso.symm (freeze p q g (h.iso.symm y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse h.iso.symm.continuous.continuousAt (h.hasDerivAt _)
    (h.freeze_pos _).ne' (Eventually.of_forall fun y => h.prim_symm y)

theorem lipschitz (h : Positive p q g) : ∃ K : ℝ≥0, LipschitzWith K (prim p q g) := by
  obtain ⟨M, hM⟩ := h.ceiling
  refine ⟨M.toNNReal, lipschitzWith_of_nnnorm_deriv_le (fun x => (h.hasDerivAt x).differentiableAt)
    fun x => ?_⟩
  rw [(h.hasDerivAt x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hM x).trans (le_max_left _ _)

theorem symm_lipschitz (h : Positive p q g) : ∃ K : ℝ≥0, LipschitzWith K h.iso.symm := by
  obtain ⟨m, hm, floor⟩ := h.floor
  refine ⟨(m⁻¹).toNNReal, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hm.le), Real.dist_eq, Real.dist_eq]
  have key (y y' : ℝ) (hyy : h.iso.symm y ≤ h.iso.symm y') :
      |h.iso.symm y - h.iso.symm y'| ≤ m⁻¹ * |y - y'| := by
    have gp := h.gap floor hyy
    rw [h.prim_symm, h.prim_symm] at gp
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyy), abs_sub_comm,
      abs_of_nonneg (by nlinarith [sub_nonneg.2 hyy])]
    rw [le_inv_mul_iff₀ hm]
    linarith
  rcases le_total (h.iso.symm y) (h.iso.symm y') with hyy | hyy
  · exact key y y' hyy
  · rw [abs_sub_comm, abs_sub_comm y]
    exact key y' y hyy

/-- Along an absolutely continuous `f`, `prim ∘ f` is absolutely continuous with derivative
`g(f) f'` almost everywhere where `f` stays in `[p, q]`. -/
theorem chain (h : Positive p q g) {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : AbsolutelyContinuousOnInterval f t₀ t₁) :
    AbsolutelyContinuousOnInterval (fun t => prim p q g (f t)) t₀ t₁ ∧
      ∀ᵐ t, t ∈ uIcc t₀ t₁ → f t ∈ Icc p q →
        HasDerivAt (fun t => prim p q g (f t)) (g (f t) * deriv f t) t := by
  obtain ⟨K, hK⟩ := h.lipschitz
  refine ⟨StopCalibration.ac_comp_lipschitz hK hf, ?_⟩
  filter_upwards [hf.ae_differentiableAt] with t ht hmem hrange
  rw [← freeze_eq (g := g) hrange]
  exact (h.hasDerivAt (f t)).comp t (ht hmem).hasDerivAt

end Positive

/-! ## The flattening -/

/-- `F_g(x) = ∫₀ˣ √g`, with `√g` frozen outside `[0, 1]`. -/
def flat (g : ℝ → ℝ) : ℝ → ℝ := prim 0 1 fun x => Real.sqrt (g x)

theorem positive_sqrt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) : Positive 0 1 fun x => Real.sqrt (g x) :=
  ⟨zero_le_one, Real.continuous_sqrt.comp_continuousOn hg, fun x hx => Real.sqrt_pos.2 (pos x hx)⟩

theorem flat_eq {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    flat g x = ∫ y in (0 : ℝ)..x, Real.sqrt (g y) :=
  prim_eq hx

/-- The flattened path. -/
def flatPath (a c : ℝ → ℝ) (r : ℝ → Coord) (t : ℝ) : Coord := (flat a (r t).1, flat c (r t).2)

private theorem rate_congr {w w' : ℝ → Coord} {t₀ t₁ t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (h : ∀ s ∈ Icc t₀ t₁, w s = w' s) : rate w t = rate w' t := by
  have ev : w =ᶠ[𝓝 t] w' :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => h s ⟨hs.1.le, hs.2.le⟩
  have e₁ : (fun u => (w u).1) =ᶠ[𝓝 t] fun u => (w' u).1 :=
    ev.mono fun s hs => congrArg Prod.fst hs
  have e₂ : (fun u => (w u).2) =ᶠ[𝓝 t] fun u => (w' u).2 :=
    ev.mono fun s hs => congrArg Prod.snd hs
  simp only [rate]
  rw [e₁.deriv_eq, e₂.deriv_eq]

theorem ac_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ x ∈ uIcc a b, f x = g x) : AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE' hlen => ?_⟩
  have := hE E hE' hlen
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi => ?_) this
  rw [h _ (hE'.1 i hi).1, h _ (hE'.1 i hi).2]

/-- Headline (flattening). For `a`, `c` continuous and positive on `[0, 1]` and an absolutely
continuous path `r` in the unit square, the path `w` with `w = (∫₀^{x₁} √a, ∫₀^{x₂} √c)` on
`[t₀, t₁]` is absolutely continuous, `w' = (√a(x₁) x₁', √c(x₂) x₂')` almost everywhere, each rate of
`w` is nonnegative exactly when the matching rate of `r` is, and the action
`a(x₁) x₁'² + c(x₂) x₂'²` is integrable exactly when the Euclidean action of `w` is, with the same
integral. -/
theorem flatten_action {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {r w : ℝ → Coord} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hr : AC r t₀ t₁) (states : ∀ t ∈ Icc t₀ t₁, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hw : ∀ t ∈ Icc t₀ t₁, w t =
      ((∫ y in (0 : ℝ)..(r t).1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..(r t).2, Real.sqrt (c y))) :
    AC w t₀ t₁ ∧
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁),
        rate w t = (Real.sqrt (a (r t).1) * (rate r t).1, Real.sqrt (c (r t).2) * (rate r t).2) ∧
        (0 ≤ (rate w t).1 ↔ 0 ≤ (rate r t).1) ∧ (0 ≤ (rate w t).2 ↔ 0 ≤ (rate r t).2) ∧
        a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2 =
          (rate w t).1 ^ 2 + (rate w t).2 ^ 2) ∧
      (IntegrableOn (fun t => a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2)
          (Ioc t₀ t₁) ↔
        IntegrableOn (fun t => (rate w t).1 ^ 2 + (rate w t).2 ^ 2) (Ioc t₀ t₁)) ∧
      ∫ t in t₀..t₁, (a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2) =
        ∫ t in t₀..t₁, ((rate w t).1 ^ 2 + (rate w t).2 ^ 2) := by
  have Pa := positive_sqrt ha pa
  have Pc := positive_sqrt hc pc
  have eqw : ∀ t ∈ Icc t₀ t₁, w t = flatPath a c r t := fun t ht' => by
    rw [hw t ht', flatPath, flat_eq (states t ht').1, flat_eq (states t ht').2]
  obtain ⟨ac₁, d₁⟩ := Pa.chain hr.first
  obtain ⟨ac₂, d₂⟩ := Pc.chain hr.second
  have acw : AC w t₀ t₁ := by
    have sub := uIcc_of_le ht
    refine ⟨ac_congr ac₁ fun t hmem => ?_, ac_congr ac₂ fun t hmem => ?_⟩
    · rw [eqw t (sub ▸ hmem)]
      rfl
    · rw [eqw t (sub ▸ hmem)]
      rfl
  -- The rate formula off the endpoint `t₁`.
  have hrate : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁),
      rate w t = (Real.sqrt (a (r t).1) * (rate r t).1, Real.sqrt (c (r t).2) * (rate r t).2) := by
    have d₁' := (ae_restrict_iff' measurableSet_Ioc).2 (d₁.mono fun t h' hmem =>
      h' (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hmem))
    have d₂' := (ae_restrict_iff' measurableSet_Ioc).2 (d₂.mono fun t h' hmem =>
      h' (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hmem))
    filter_upwards [d₁', d₂', ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne t₁)] with t h₁ h₂ hmem hne
    have hs := states t (Ioc_subset_Icc_self hmem)
    have hIoo : t ∈ Ioo t₀ t₁ := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [rate_congr hIoo eqw]
    simp only [rate, flatPath, flat]
    rw [(h₁ hs.1).deriv, (h₂ hs.2).deriv]
  have pointwise : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁),
      rate w t = (Real.sqrt (a (r t).1) * (rate r t).1, Real.sqrt (c (r t).2) * (rate r t).2) ∧
        (0 ≤ (rate w t).1 ↔ 0 ≤ (rate r t).1) ∧ (0 ≤ (rate w t).2 ↔ 0 ≤ (rate r t).2) ∧
        a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2 =
          (rate w t).1 ^ 2 + (rate w t).2 ^ 2 := by
    filter_upwards [hrate, ae_restrict_mem measurableSet_Ioc] with t h hmem
    have hs := states t (Ioc_subset_Icc_self hmem)
    have sa := Real.sqrt_pos.2 (pa _ hs.1)
    have sc := Real.sqrt_pos.2 (pc _ hs.2)
    rw [h]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · exact mul_nonneg_iff_of_pos_left sa
    · exact mul_nonneg_iff_of_pos_left sc
    · simp only [mul_pow, Real.sq_sqrt (pa _ hs.1).le, Real.sq_sqrt (pc _ hs.2).le]
  have ae_eq : (fun t => a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2)
      =ᵐ[volume.restrict (Ioc t₀ t₁)] fun t => (rate w t).1 ^ 2 + (rate w t).2 ^ 2 :=
    pointwise.mono fun t h => h.2.2.2
  refine ⟨acw, pointwise, ⟨fun h => h.congr_fun_ae ae_eq, fun h => h.congr_fun_ae ae_eq.symm⟩, ?_⟩
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact integral_congr_ae ae_eq

theorem symm_mem {g : ℝ → ℝ} (P : Positive 0 1 fun x => Real.sqrt (g x)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (flat g 1)) : P.iso.symm u ∈ Icc (0 : ℝ) 1 := by
  have h0 := P.symm_prim 0
  rw [prim_self] at h0
  have h1 : P.iso.symm (flat g 1) = 1 := P.symm_prim 1
  exact ⟨(le_of_eq h0.symm).trans (P.iso.symm.monotone hu.1),
    (P.iso.symm.monotone hu.2).trans (le_of_eq h1)⟩

/-- Headline (pullback). Every absolutely continuous path in `[0, F_a(1)] × [0, F_c(1)]` is on the
interval between `t₀` and `t₁` the flattening of an absolutely continuous path in the unit square.
-/
theorem unflatten_path {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {w : ℝ → Coord} {t₀ t₁ : ℝ} (hw : AC w t₀ t₁)
    (box : ∀ t ∈ uIcc t₀ t₁, w t ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
      Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y))) :
    ∃ r : ℝ → Coord, AC r t₀ t₁ ∧ (∀ t ∈ uIcc t₀ t₁, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ uIcc t₀ t₁, w t =
        ((∫ y in (0 : ℝ)..(r t).1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..(r t).2, Real.sqrt (c y)) := by
  have Pa := positive_sqrt ha pa
  have Pc := positive_sqrt hc pc
  obtain ⟨Ka, hKa⟩ := Pa.symm_lipschitz
  obtain ⟨Kc, hKc⟩ := Pc.symm_lipschitz
  refine ⟨fun t => (Pa.iso.symm (w t).1, Pc.iso.symm (w t).2),
    ⟨StopCalibration.ac_comp_lipschitz hKa hw.first,
      StopCalibration.ac_comp_lipschitz hKc hw.second⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hb := box t ht
    have one_a : flat a 1 = ∫ y in (0 : ℝ)..1, Real.sqrt (a y) := flat_eq ⟨zero_le_one, le_rfl⟩
    have one_c : flat c 1 = ∫ y in (0 : ℝ)..1, Real.sqrt (c y) := flat_eq ⟨zero_le_one, le_rfl⟩
    exact ⟨symm_mem Pa (by rw [one_a]; exact hb.1), symm_mem Pc (by rw [one_c]; exact hb.2)⟩
  · have hb := box t ht
    have inv (g : ℝ → ℝ) (P : Positive 0 1 fun x => Real.sqrt (g x)) (u : ℝ)
        (hu : u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (g y))) :
        (∫ y in (0 : ℝ)..P.iso.symm u, Real.sqrt (g y)) = u := by
      have m : P.iso.symm u ∈ Icc (0 : ℝ) 1 := by
        rw [← flat_eq ⟨zero_le_one, le_rfl⟩] at hu
        exact symm_mem P hu
      rw [← flat_eq m]
      exact P.prim_symm u
    simp only
    rw [inv a Pa _ hb.1, inv c Pc _ hb.2]

/-- The inverse of `F_a` on `[0, F_a(1)]` exists. -/
theorem flatten_inverse {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x) :
    ∃ ψ : ℝ → ℝ, ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u := by
  have Pa := positive_sqrt ha pa
  refine ⟨Pa.iso.symm, fun u hu => ?_⟩
  rw [← flat_eq ⟨zero_le_one, le_rfl⟩] at hu
  have m := symm_mem Pa hu
  exact ⟨m, by rw [← flat_eq m]; exact Pa.prim_symm u⟩

/-- Headline (flattened region). Let `L`, `U` map `[0, 1]` into itself and let `ψ` invert
`F_a = ∫₀ √a` on `[0, F_a(1)]`. The flattening `x ↦ (F_a(x₁), F_c(x₂))` maps the part of the unit
square with `L(x₁) ≤ x₂ ≤ U(x₁)` onto the points of `[0, F_a(1)] × [0, F_c(1)]` between the graphs
`F_c ∘ L ∘ ψ` and `F_c ∘ U ∘ ψ`. -/
theorem flatten_region {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {L U : ℝ → ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, L x ∈ Icc (0 : ℝ) 1) (hU : ∀ x ∈ Icc (0 : ℝ) 1, U x ∈ Icc (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u) :
    (fun x : Coord =>
        ((∫ y in (0 : ℝ)..x.1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..x.2, Real.sqrt (c y)))
        '' {x | x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ L x.1 ≤ x.2 ∧ x.2 ≤ U x.1} =
      {w | w ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
          Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y)) ∧
        (∫ y in (0 : ℝ)..L (ψ w.1), Real.sqrt (c y)) ≤ w.2 ∧
        w.2 ≤ ∫ y in (0 : ℝ)..U (ψ w.1), Real.sqrt (c y)} := by
  have Pa := positive_sqrt ha pa
  have Pc := positive_sqrt hc pc
  have one_a : flat a 1 = ∫ y in (0 : ℝ)..1, Real.sqrt (a y) := flat_eq ⟨zero_le_one, le_rfl⟩
  have one_c : flat c 1 = ∫ y in (0 : ℝ)..1, Real.sqrt (c y) := flat_eq ⟨zero_le_one, le_rfl⟩
  have box {g : ℝ → ℝ} (P : Positive 0 1 fun x => Real.sqrt (g x)) {x : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) : flat g x ∈ Icc (0 : ℝ) (flat g 1) := by
    have z : flat g 0 = 0 := prim_self _ _ _
    exact ⟨z ▸ P.strictMono.monotone hx.1, P.strictMono.monotone hx.2⟩
  ext w
  constructor
  · rintro ⟨x, ⟨hx, lo, hi⟩, rfl⟩
    have e₁ := flat_eq (g := a) hx.1
    have e₂ := flat_eq (g := c) hx.2
    have bx := box Pa hx.1
    rw [one_a, e₁] at bx
    obtain ⟨hψm, hψe⟩ := hψ _ bx
    -- `ψ` returns `x₁`: both lie in `[0, 1]` with the same flattening.
    have back : ψ (∫ y in (0 : ℝ)..x.1, Real.sqrt (a y)) = x.1 := by
      apply Pa.strictMono.injective
      change flat a _ = flat a _
      rw [flat_eq hψm, hψe, e₁]
    refine ⟨⟨bx, ?_⟩, ?_, ?_⟩
    · have := box Pc hx.2
      rwa [one_c, e₂] at this
    · simp only
      rw [back, ← flat_eq (hL _ hx.1), ← e₂]
      exact Pc.strictMono.monotone lo
    · simp only
      rw [back, ← flat_eq (hU _ hx.1), ← e₂]
      exact Pc.strictMono.monotone hi
  · rintro ⟨⟨h₁, h₂⟩, lo, hi⟩
    obtain ⟨hψm, hψe⟩ := hψ _ h₁
    rw [← one_c] at h₂
    have m₂ := symm_mem Pc h₂
    have f₂ : flat c (Pc.iso.symm w.2) = w.2 := Pc.prim_symm w.2
    refine ⟨(ψ w.1, Pc.iso.symm w.2), ⟨⟨hψm, m₂⟩, ?_, ?_⟩, ?_⟩
    · simp only
      rw [← flat_eq (hL _ hψm)] at lo
      rw [← f₂] at lo
      exact Pc.strictMono.le_iff_le.1 lo
    · simp only
      rw [← flat_eq (hU _ hψm)] at hi
      rw [← f₂] at hi
      exact Pc.strictMono.le_iff_le.1 hi
    · simp only
      rw [hψe, ← flat_eq m₂, f₂]

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.flatten_action'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatten_action

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.unflatten_path'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unflatten_path

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.flatten_region'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatten_region

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
