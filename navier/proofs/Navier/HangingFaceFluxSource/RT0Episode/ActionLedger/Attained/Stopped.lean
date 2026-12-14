import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Gap

/-! # A closed bracket with rational polynomial evidence and a stop

Two cells `S₁ = diag(1, 0)`, `m₁ = 1 + x₂` and `S₂ = diag(0, 1)`, `m₂ = 1`: density
`v₁²/(1 + x₂) + v₂²`, one slab of duration `1` from `(0, 0)` to `(1, ε²)`, `0 < ε ≤ 1/4`,
`k(1 + ε²) = 1 + (2/3)ε³`, stop time `t⋆ = 2ε/k`. The first cell's form vanishes on `e₂` while its
mass moves along `x₂`, which a landed RT₀ cell cannot display, so the per-cell rule is applied
through `density_lower`: the argument of `Verified.lower` for any density bounded below by the
time-only potential. The per-cell tests are `z₁ = (k, 0)` and `z₂ = (0, w)`, `w = (kε - k²t/2)⁺`;
the slope is `(2k, 2kε - k²t)` on the whole slab and the offset is a cubic before `t⋆` and affine
after, so the evidence is a rational polynomial on each side of the rational cut `t⋆` when `ε` is
rational. Before the cut both per-cell inequalities are tight along the route; after it the
second coordinate rests and the rate test holds on forward rates because `2kε - k²t ≤ 0`. The
price is `k²(1 + ε²)`, the action of the route `x₂ = kεt - k²t²/4`,
`x₁ = kt + k²εt²/2 - k³t³/12` until `t⋆`, then `x₂ = ε²`, `x₁' = k(1 + ε²)`. At `ε = 1/8`:
`k = 769/780`, `t⋆ = 195/769`, price and minimum `591361/599040`.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained

open PotentialLower (Coord dot Potential rate AC)

noncomputable section

/-- The time-only bound for any density bounded below pointwise by the potential. This is the
landed `Verified.lower` with the cell sum replaced by `f`. -/
theorem density_lower {f : Coord → Coord → ℝ} {states rates : Set Coord} {P : Potential}
    {r : ℝ → Coord} {a b : ℝ} (reg : P.RegularOn a b) (hab : a ≤ b) (hr : AC r a b)
    (pointwise : ∀ t ∈ Icc a b, ∀ x ∈ states, ∀ v ∈ rates,
      P.timePart t x + dot (P.slope t) v ≤ f x v)
    (allowed : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ states ∧ rate r t ∈ rates)
    (finite : IntegrableOn (fun t => f (r t) (rate r t)) (Ioc a b)) :
    P.eval b (r b) - P.eval a (r a) ≤ ∫ t in a..b, f (r t) (rate r t) := by
  obtain ⟨ac, chain⟩ := Potential.chain reg hr hab
  rw [← ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  apply integral_mono_ae ac.intervalIntegrable_deriv.1 finite
  filter_upwards [chain, allowed,
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t hd hv ht
  rw [hd]
  exact pointwise t (Ioc_subset_Icc_self ht) _ hv.1 _ hv.2

/-- Zero gap along a route: if the bound is an equality almost everywhere along it, the price is
its action, which is integrable. -/
theorem density_exact {f : Coord → Coord → ℝ} {P : Potential} {r : ℝ → Coord} {a b : ℝ}
    (reg : P.RegularOn a b) (hab : a ≤ b) (hr : AC r a b)
    (along : ∀ᵐ t ∂volume.restrict (Ioc a b),
      P.timePart t (r t) + dot (P.slope t) (rate r t) = f (r t) (rate r t)) :
    IntegrableOn (fun t => f (r t) (rate r t)) (Ioc a b) ∧
      P.eval b (r b) - P.eval a (r a) = ∫ t in a..b, f (r t) (rate r t) := by
  obtain ⟨ac, chain⟩ := Potential.chain reg hr hab
  have same : ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv (fun s => P.eval s (r s)) t = f (r t) (rate r t) := by
    filter_upwards [chain, along] with t hd ha
    rw [hd, ha]
  refine ⟨ac.intervalIntegrable_deriv.1.congr_fun_ae same, ?_⟩
  rw [← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hab]
  exact (ae_restrict_iff' measurableSet_Ioc).mp same

namespace Stopped

/-- `v₁²/(1 + x₂) + v₂²`: cells `diag(1, 0)` with mass `1 + x₂` and `diag(0, 1)` with mass `1`. -/
def density (x v : Coord) : ℝ := v.1 ^ 2 / (1 + x.2) + v.2 ^ 2

def stop (ε k : ℝ) : ℝ := 2 * ε / k

/-- Before the cut: offset `-(k² + k²ε²)t + (k³ε/2)t² - (k⁴/12)t³`. -/
def early (ε k : ℝ) : Potential :=
  ⟨fun t => -(k ^ 2 + k ^ 2 * ε ^ 2) * t + k ^ 3 * ε / 2 * t ^ 2 - k ^ 4 / 12 * t ^ 3,
    fun _ => 2 * k, fun t => 2 * k * ε - k ^ 2 * t⟩

/-- After the cut: offset `-k²t - (2/3)kε³`. -/
def late (ε k : ℝ) : Potential :=
  ⟨fun t => -k ^ 2 * t - 2 / 3 * k * ε ^ 3, fun _ => 2 * k, fun t => 2 * k * ε - k ^ 2 * t⟩

private theorem poly_ac {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨_, hl⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc a b)
    isCompact_uIcc
  exact hl.absolutelyContinuousOnInterval

theorem early_regular (ε k a b : ℝ) : (early ε k).RegularOn a b :=
  ⟨poly_ac (by unfold early; fun_prop) a b, poly_ac (by unfold early; fun_prop) a b,
    poly_ac (by unfold early; fun_prop) a b⟩

theorem late_regular (ε k a b : ℝ) : (late ε k).RegularOn a b :=
  ⟨poly_ac (by unfold late; fun_prop) a b, poly_ac (by unfold late; fun_prop) a b,
    poly_ac (by unfold late; fun_prop) a b⟩

theorem early_timePart (ε k t : ℝ) (x : Coord) :
    (early ε k).timePart t x = -k ^ 2 * (1 + x.2) - (k * ε - k ^ 2 * t / 2) ^ 2 := by
  have d₀ : HasDerivAt (early ε k).offset
      (-(k ^ 2 + k ^ 2 * ε ^ 2) + k ^ 3 * ε / 2 * (2 * t) - k ^ 4 / 12 * (3 * t ^ 2)) t := by
    have := ((((hasDerivAt_id' t).const_mul (-(k ^ 2 + k ^ 2 * ε ^ 2))).add
      ((hasDerivAt_pow 2 t).const_mul (k ^ 3 * ε / 2))).sub
      ((hasDerivAt_pow 3 t).const_mul (k ^ 4 / 12)))
    refine this.congr_deriv ?_
    norm_num
  have d₂ : HasDerivAt (early ε k).second (-k ^ 2) t := by
    have := ((hasDerivAt_id' t).const_mul (k ^ 2)).const_sub (2 * k * ε)
    refine this.congr_deriv ?_
    ring
  have d₁ : deriv (early ε k).first t = 0 := deriv_const t _
  simp only [Potential.timePart, d₀.deriv, d₁, d₂.deriv, dot]
  ring

theorem late_timePart (ε k t : ℝ) (x : Coord) :
    (late ε k).timePart t x = -k ^ 2 * (1 + x.2) := by
  have d₀ : HasDerivAt (late ε k).offset (-k ^ 2) t := by
    have := ((hasDerivAt_id' t).const_mul (-k ^ 2)).sub_const (2 / 3 * k * ε ^ 3)
    refine this.congr_deriv ?_
    ring
  have d₂ : HasDerivAt (late ε k).second (-k ^ 2) t := by
    have := ((hasDerivAt_id' t).const_mul (k ^ 2)).const_sub (2 * k * ε)
    refine this.congr_deriv ?_
    ring
  have d₁ : deriv (late ε k).first t = 0 := deriv_const t _
  simp only [Potential.timePart, d₀.deriv, d₁, d₂.deriv, dot]
  ring

/-- Per-cell form of the bound before the cut: the gap is the sum of the two perspective
defects. -/
theorem early_gap (ε k t : ℝ) {x : Coord} (hx : 0 ≤ x.2) (v : Coord) :
    density x v - ((early ε k).timePart t x + dot ((early ε k).slope t) v) =
      (v.1 - k * (1 + x.2)) ^ 2 / (1 + x.2) + (v.2 - (k * ε - k ^ 2 * t / 2)) ^ 2 := by
  have hm : (1 + x.2) ≠ 0 := by linarith
  rw [early_timePart]
  simp only [density, early, Potential.slope, dot]
  field_simp
  ring

theorem late_gap (ε k t : ℝ) {x : Coord} (hx : 0 ≤ x.2) (v : Coord) :
    density x v - ((late ε k).timePart t x + dot ((late ε k).slope t) v) =
      (v.1 - k * (1 + x.2)) ^ 2 / (1 + x.2) + v.2 ^ 2 - (2 * k * ε - k ^ 2 * t) * v.2 := by
  have hm : (1 + x.2) ≠ 0 := by linarith
  rw [late_timePart]
  simp only [density, late, Potential.slope, dot]
  field_simp
  ring

theorem cut_eq {ε k : ℝ} (hk : 0 < k) (x : Coord) :
    (early ε k).eval (stop ε k) x = (late ε k).eval (stop ε k) x := by
  simp only [Potential.eval, early, late, Potential.slope, dot, stop]
  field_simp
  ring

theorem k_bounds {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) : 16 / 17 ≤ k ∧ k ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg ε, pow_pos hε 3, mul_pos hε hε]

theorem stop_mem {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) : 0 < stop ε k ∧ stop ε k ≤ 1 := by
  obtain ⟨k0, -⟩ := k_bounds hε hε' hk
  have hk0 : 0 < k := by linarith
  refine ⟨by unfold stop; positivity, ?_⟩
  rw [stop, div_le_one hk0]
  linarith

/-- The price of the two pieces from `(0, 0)` to `(1, ε²)`. -/
theorem price {ε k : ℝ} (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) :
    (late ε k).eval 1 (1, ε ^ 2) - (early ε k).eval 0 (0, 0) = k ^ 2 * (1 + ε ^ 2) := by
  simp only [Potential.eval, early, late, Potential.slope, dot]
  linear_combination (-2 * k) * hk

/-- Every absolutely continuous route from `(0, 0)` to `(1, ε²)` on the unit slab with `x₂ ≥ 0`,
forward second rate and integrable density costs at least `k²(1 + ε²)`. -/
theorem lower {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, ε ^ 2))
    (states : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (r t).2)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => density (r t) (rate r t)) (Ioc 0 1)) :
    k ^ 2 * (1 + ε ^ 2) ≤ ∫ t in (0 : ℝ)..1, density (r t) (rate r t) := by
  obtain ⟨s0, s1⟩ := stop_mem hε hε' hk
  have hk0 : 0 < k := by linarith [(k_bounds hε hε' hk).1]
  set c := stop ε k
  have i₁ := finite.mono_set (Ioc_subset_Ioc le_rfl s1)
  have i₂ := finite.mono_set (Ioc_subset_Ioc s0.le le_rfl)
  have half : {x : Coord | 0 ≤ x.2} = {x | 0 ≤ x.2} := rfl
  have adm (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) : ∀ᵐ t ∂volume.restrict (Ioc a b),
      r t ∈ {x : Coord | 0 ≤ x.2} ∧ rate r t ∈ {v : Coord | 0 ≤ v.2} := by
    have sub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb) forward
    filter_upwards [sub, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
      with t hv ht
    exact ⟨states t ⟨ha.trans ht.1.le, ht.2.trans hb⟩, hv⟩
  have e := density_lower (early_regular ε k 0 c) s0.le (hr.mono (by
      rw [uIcc_of_le s0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl s1))
    (fun t _ x hx v _ => by
      have g := early_gap ε k t hx v
      have : 0 ≤ (v.1 - k * (1 + x.2)) ^ 2 / (1 + x.2) + (v.2 - (k * ε - k ^ 2 * t / 2)) ^ 2 := by
        have : 0 < 1 + x.2 := by linarith [show (0 : ℝ) ≤ x.2 from hx]
        positivity
      linarith)
    (adm 0 c le_rfl s1) i₁
  have l := density_lower (late_regular ε k c 1) s1 (hr.mono (by
      rw [uIcc_of_le s1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc s0.le le_rfl))
    (fun t ht x hx v hv => by
      have g := late_gap ε k t hx v
      have hneg : 2 * k * ε - k ^ 2 * t ≤ 0 := by
        have := ht.1
        simp only [c, stop] at this
        rw [div_le_iff₀ hk0] at this
        nlinarith
      have : 0 ≤ (v.1 - k * (1 + x.2)) ^ 2 / (1 + x.2) + v.2 ^ 2 -
          (2 * k * ε - k ^ 2 * t) * v.2 := by
        have : 0 < 1 + x.2 := by linarith [show (0 : ℝ) ≤ x.2 from hx]
        have h1 : 0 ≤ (v.1 - k * (1 + x.2)) ^ 2 / (1 + x.2) := by positivity
        nlinarith [mul_nonneg (neg_nonneg.mpr hneg) (show (0 : ℝ) ≤ v.2 from hv), sq_nonneg v.2]
      linarith)
    (adm c 1 s0.le le_rfl) i₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le s0.le).2 i₁)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le s1).2 i₂), ← price hk, ← start, ← finish]
  have := cut_eq (ε := ε) hk0 (r c)
  linarith

/-! ## The route -/

/-- `x₁` before the cut, as a function of physical time. -/
def first (ε k s : ℝ) : ℝ := k * s + k ^ 2 * ε / 2 * s ^ 2 - k ^ 3 / 12 * s ^ 3

def second (ε k s : ℝ) : ℝ := k * ε * s - k ^ 2 / 4 * s ^ 2

/-- The optimal route: free until the cut, then the second coordinate rests. -/
def route (ε k t : ℝ) : Coord :=
  (first ε k (min t (stop ε k)) + k * (1 + ε ^ 2) * (t - min t (stop ε k)),
    second ε k (min t (stop ε k)))

theorem route_left {ε k t : ℝ} (ht : t ≤ stop ε k) : route ε k t = (first ε k t, second ε k t) := by
  simp [route, min_eq_left ht]

theorem route_right {ε k t : ℝ} (ht : stop ε k ≤ t) :
    route ε k t = (first ε k (stop ε k) + k * (1 + ε ^ 2) * (t - stop ε k),
      second ε k (stop ε k)) := by
  simp [route, min_eq_right ht]

theorem second_stop {ε k : ℝ} (hk : 0 < k) : second ε k (stop ε k) = ε ^ 2 := by
  simp only [second, stop]
  field_simp
  ring

theorem first_stop {ε k : ℝ} (hk : 0 < k) : first ε k (stop ε k) = 2 * ε + 4 / 3 * ε ^ 3 := by
  simp only [first, stop]
  field_simp
  ring

theorem route_ac (ε k a b : ℝ) : AC (route ε k) a b := by
  have m : AbsolutelyContinuousOnInterval (fun t : ℝ => min t (stop ε k)) a b :=
    (LipschitzWith.id.min_const (stop ε k)).lipschitzOnWith.absolutelyContinuousOnInterval
  have id : AbsolutelyContinuousOnInterval (fun t : ℝ => t) a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have e₁ : (fun t => (route ε k t).1) = fun t => k * min t (stop ε k) +
      k ^ 2 * ε / 2 * (min t (stop ε k) * min t (stop ε k)) -
      k ^ 3 / 12 * (min t (stop ε k) * min t (stop ε k) * min t (stop ε k)) +
      k * (1 + ε ^ 2) * (t - min t (stop ε k)) := by
    funext t; simp only [route, first]; ring
  have e₂ : (fun t => (route ε k t).2) = fun t => k * ε * min t (stop ε k) -
      k ^ 2 / 4 * (min t (stop ε k) * min t (stop ε k)) := by
    funext t; simp only [route, second]; ring
  refine ⟨?_, ?_⟩
  · rw [e₁]
    exact (((m.const_mul _).add ((m.fun_mul m).const_mul _)).sub
      (((m.fun_mul m).fun_mul m).const_mul _)).add ((id.sub m).const_mul _)
  · rw [e₂]
    exact (m.const_mul _).sub ((m.fun_mul m).const_mul _)

theorem rate_left {ε k t : ℝ} (ht : t < stop ε k) :
    rate (route ε k) t = (k + k ^ 2 * ε * t - k ^ 3 / 4 * t ^ 2, k * ε - k ^ 2 / 2 * t) := by
  have close := (gt_mem_nhds ht).mono fun u hu => route_left (ε := ε) (k := k) hu.le
  have h₁ : (fun u => (route ε k u).1) =ᶠ[nhds t] first ε k :=
    close.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun u => (route ε k u).2) =ᶠ[nhds t] second ε k :=
    close.mono fun _ h => congrArg Prod.snd h
  have d₁ : HasDerivAt (first ε k) (k + k ^ 2 * ε * t - k ^ 3 / 4 * t ^ 2) t := by
    have := ((((hasDerivAt_id' t).const_mul k).add
      ((hasDerivAt_pow 2 t).const_mul (k ^ 2 * ε / 2))).sub
      ((hasDerivAt_pow 3 t).const_mul (k ^ 3 / 12)))
    refine this.congr_deriv ?_
    norm_num
    ring
  have d₂ : HasDerivAt (second ε k) (k * ε - k ^ 2 / 2 * t) t := by
    have := (((hasDerivAt_id' t).const_mul (k * ε)).sub
      ((hasDerivAt_pow 2 t).const_mul (k ^ 2 / 4)))
    refine this.congr_deriv ?_
    norm_num
    ring
  simp only [rate, h₁.deriv_eq, h₂.deriv_eq, d₁.deriv, d₂.deriv]

theorem rate_right {ε k t : ℝ} (ht : stop ε k < t) :
    rate (route ε k) t = (k * (1 + ε ^ 2), 0) := by
  have close := (lt_mem_nhds ht).mono fun u hu => route_right (ε := ε) (k := k) hu.le
  have h₁ : (fun u => (route ε k u).1) =ᶠ[nhds t]
      fun u => first ε k (stop ε k) + k * (1 + ε ^ 2) * (u - stop ε k) :=
    close.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun u => (route ε k u).2) =ᶠ[nhds t] fun _ => second ε k (stop ε k) :=
    close.mono fun _ h => congrArg Prod.snd h
  have d₁ := (((hasDerivAt_id' t).sub_const (stop ε k)).const_mul (k * (1 + ε ^ 2))).const_add
    (first ε k (stop ε k))
  simp only [rate, h₁.deriv_eq, h₂.deriv_eq, d₁.deriv, deriv_const, mul_one]

/-- For physical times `s ∈ [0, t⋆]`, so `ks ∈ [0, 2ε]`, the free piece stays in the unit
square. -/
theorem free_bounds {ε k s : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hk : 0 < k) (hs : 0 ≤ s)
    (hs' : s ≤ stop ε k) :
    0 ≤ second ε k s ∧ second ε k s ≤ ε ^ 2 ∧ 0 ≤ first ε k s ∧ first ε k s ≤ 1 := by
  have hu : k * s ≤ 2 * ε := by
    have := hs'
    rw [stop, le_div_iff₀ hk] at this
    linarith
  have hu0 : 0 ≤ k * s := mul_nonneg hk.le hs
  have e₂ : second ε k s = ε * (k * s) - (k * s) ^ 2 / 4 := by simp only [second]; ring
  have e₁ : first ε k s = k * s + ε / 2 * (k * s) ^ 2 - (k * s) ^ 3 / 12 := by
    simp only [first]; ring
  rw [e₁, e₂]
  set u := k * s
  refine ⟨by nlinarith, by nlinarith [sq_nonneg (ε - u / 2)], by nlinarith [pow_nonneg hu0 3],
    by nlinarith [pow_nonneg hu0 3]⟩

theorem route_mem {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    route ε k t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨k0, -⟩ := k_bounds hε hε' hk
  have hk0 : 0 < k := by linarith
  obtain ⟨s0, s1⟩ := stop_mem hε hε' hk
  have e2 : ε ^ 2 ≤ 1 := by nlinarith
  rcases le_total t (stop ε k) with hl | hl
  · rw [route_left hl]
    obtain ⟨a, b, c, d⟩ := free_bounds hε hε' hk0 ht.1 hl
    exact ⟨⟨c, d⟩, ⟨a, b.trans e2⟩⟩
  · rw [route_right hl, second_stop hk0, first_stop hk0]
    have hstop : k * (1 + ε ^ 2) * stop ε k = 2 * ε * (1 + ε ^ 2) := by
      simp only [stop]; field_simp
    have hpos : 0 ≤ k * (1 + ε ^ 2) * (t - stop ε k) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hl)
    have hle : k * (1 + ε ^ 2) * (t - stop ε k) ≤ k * (1 + ε ^ 2) * (1 - stop ε k) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    have hexp : k * (1 + ε ^ 2) * (1 - stop ε k) =
        k * (1 + ε ^ 2) - k * (1 + ε ^ 2) * stop ε k := by ring
    refine ⟨⟨?_, ?_⟩, ⟨sq_nonneg ε, e2⟩⟩
    · show 0 ≤ 2 * ε + 4 / 3 * ε ^ 3 + k * (1 + ε ^ 2) * (t - stop ε k)
      nlinarith [pow_pos hε 3]
    · show 2 * ε + 4 / 3 * ε ^ 3 + k * (1 + ε ^ 2) * (t - stop ε k) ≤ 1
      nlinarith [pow_pos hε 3]

theorem route_ends {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) :
    route ε k 0 = (0, 0) ∧ route ε k 1 = (1, ε ^ 2) := by
  obtain ⟨k0, -⟩ := k_bounds hε hε' hk
  have hk0 : 0 < k := by linarith
  obtain ⟨s0, s1⟩ := stop_mem hε hε' hk
  refine ⟨by rw [route_left s0.le]; simp [first, second], ?_⟩
  rw [route_right s1, second_stop hk0, first_stop hk0]
  have hs : k * (1 + ε ^ 2) * (1 - stop ε k) = k * (1 + ε ^ 2) - 2 * ε * (1 + ε ^ 2) := by
    simp only [stop]; field_simp
  simp only [Prod.mk.injEq, and_true]
  rw [hs]
  linear_combination hk

theorem route_forward {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ (rate (route ε k) t).1 ∧ 0 ≤ (rate (route ε k) t).2 := by
  obtain ⟨k0, k1⟩ := k_bounds hε hε' hk
  have hk0 : 0 < k := by linarith
  filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (stop ε k)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t hn ht
  rcases lt_or_gt_of_ne hn with hl | hl
  · rw [rate_left hl]
    have hu : k * t ≤ 2 * ε := by
      have := hl.le
      rw [stop, le_div_iff₀ hk0] at this
      linarith
    have hu0 : 0 ≤ k * t := mul_nonneg hk0.le ht.1.le
    constructor
    · nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 hε.le]
    · nlinarith
  · rw [rate_right hl]
    exact ⟨by positivity, le_rfl⟩

/-- The route costs `k²(1 + ε²)`: every per-cell inequality is tight along it. -/
theorem attained {ε k : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : k * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3) :
    IntegrableOn (fun t => density (route ε k t) (rate (route ε k) t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, density (route ε k t) (rate (route ε k) t) = k ^ 2 * (1 + ε ^ 2) := by
  obtain ⟨k0, -⟩ := k_bounds hε hε' hk
  have hk0 : 0 < k := by linarith
  obtain ⟨s0, s1⟩ := stop_mem hε hε' hk
  set c := stop ε k
  obtain ⟨i₁, e₁⟩ := density_exact (f := density) (early_regular ε k 0 c) s0.le
    (route_ac ε k 0 c) (by
      filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne c),
        ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := c))] with t hn ht
      have hl := lt_of_le_of_ne ht.2 hn
      have hx : 0 ≤ (route ε k t).2 := by
        rw [route_left hl.le]; exact (free_bounds hε hε' hk0 ht.1.le hl.le).1
      have g := early_gap ε k t hx (rate (route ε k) t)
      rw [rate_left hl, route_left hl.le] at g
      rw [rate_left hl, route_left hl.le]
      have z : (k + k ^ 2 * ε * t - k ^ 3 / 4 * t ^ 2 - k * (1 + second ε k t)) ^ 2 /
          (1 + second ε k t) + (k * ε - k ^ 2 / 2 * t - (k * ε - k ^ 2 * t / 2)) ^ 2 = 0 := by
        simp only [second]; ring_nf
      linarith)
  obtain ⟨i₂, e₂⟩ := density_exact (f := density) (late_regular ε k c 1) s1
    (route_ac ε k c 1) (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := c) (b := 1))]
        with t ht
      have hx : 0 ≤ (route ε k t).2 := by
        rw [route_right ht.1.le, second_stop hk0]; positivity
      have g := late_gap ε k t hx (rate (route ε k) t)
      rw [rate_right ht.1, route_right ht.1.le, second_stop hk0] at g
      rw [rate_right ht.1, route_right ht.1.le, second_stop hk0]
      have z : (k * (1 + ε ^ 2) - k * (1 + ε ^ 2)) ^ 2 / (1 + ε ^ 2) + 0 ^ 2 -
          (2 * k * ε - k ^ 2 * t) * 0 = 0 := by simp
      linarith)
  have hu : Ioc (0 : ℝ) 1 = Ioc 0 c ∪ Ioc c 1 := (Ioc_union_Ioc_eq_Ioc s0.le s1).symm
  refine ⟨hu ▸ i₁.union i₂, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le s0.le).2 i₁)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le s1).2 i₂), ← e₁, ← e₂, ← price hk,
    ← (route_ends hε hε' hk).1, ← (route_ends hε hε' hk).2]
  have := cut_eq (ε := ε) hk0 (route ε k c)
  linarith

/-! ## `ε = 1/8` -/

theorem eighth : (769 / 780 : ℝ) * (1 + (1 / 8) ^ 2) = 1 + 2 / 3 * (1 / 8) ^ 3 ∧
    stop (1 / 8) (769 / 780) = 195 / 769 ∧
    (769 / 780 : ℝ) ^ 2 * (1 + (1 / 8) ^ 2) = 591361 / 599040 := by
  norm_num [stop]

/-- E9 at `ε = 1/8`, in plain terms: every absolutely continuous route from `(0, 0)` to
`(1, 1/64)` on the unit slab with `x₂ ≥ 0`, forward second rate and integrable action
`∫ x₁'²/(1 + x₂) + x₂'²` costs at least `591361/599040`, and the route that runs
`x₁ = (769/780)t + (769/780)²t²/16 - (769/780)³t³/12`, `x₂ = (769/6240)t - (769/780)²t²/4` until
`t = 195/769`, then rests in `x₂`, lies in the unit square and costs exactly that (its forward
rates are `route_forward`). The lower bound comes from rational polynomial evidence on
`[0, 195/769]` and on `[195/769, 1]` (`early`, `late`). -/
theorem eighth_bracket :
    (∀ r : ℝ → ℝ × ℝ, AbsolutelyContinuousOnInterval (fun t => (r t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (r t).2) 0 1 →
      r 0 = (0, 0) → r 1 = (1, 1 / 64) → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (r t).2) →
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ deriv (fun u => (r u).2) t) →
      IntegrableOn (fun t => (deriv (fun u => (r u).1) t) ^ 2 / (1 + (r t).2) +
        (deriv (fun u => (r u).2) t) ^ 2) (Ioc 0 1) →
      591361 / 599040 ≤ ∫ t in (0 : ℝ)..1, (deriv (fun u => (r u).1) t) ^ 2 / (1 + (r t).2) +
        (deriv (fun u => (r u).2) t) ^ 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, route (1 / 8) (769 / 780) t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    route (1 / 8) (769 / 780) 0 = (0, 0) ∧ route (1 / 8) (769 / 780) 1 = (1, 1 / 64) ∧
    (∀ t ∈ Icc (0 : ℝ) (195 / 769), route (1 / 8) (769 / 780) t =
      (769 / 780 * t + (769 / 780) ^ 2 / 16 * t ^ 2 - (769 / 780) ^ 3 / 12 * t ^ 3,
        769 / 6240 * t - (769 / 780) ^ 2 / 4 * t ^ 2)) ∧
    (∀ t ∈ Icc (195 / 769 : ℝ) 1, (route (1 / 8) (769 / 780) t).2 = 1 / 64) ∧
    ∫ t in (0 : ℝ)..1, density (route (1 / 8) (769 / 780) t) (rate (route (1 / 8) (769 / 780)) t) =
      591361 / 599040 := by
  obtain ⟨hk, hstop, hval⟩ := eighth
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hε' : (1 / 8 : ℝ) ≤ 1 / 4 := by norm_num
  have e64 : ((1 : ℝ) / 8) ^ 2 = 1 / 64 := by norm_num
  refine ⟨fun r h1 h2 start finish states fwd finite => ?_, fun t ht => route_mem hε hε' hk ht,
    (route_ends hε hε' hk).1, by rw [(route_ends hε hε' hk).2, e64], fun t ht => ?_,
    fun t ht => ?_, by rw [(attained hε hε' hk).2, hval]⟩
  · have h := lower hε hε' hk ⟨h1, h2⟩ start (by rw [finish, e64]) states fwd finite
    rw [hval] at h
    exact h
  · rw [route_left (by rw [hstop]; exact ht.2)]
    simp only [first, second, Prod.mk.injEq]
    constructor <;> ring
  · rw [route_right (by rw [hstop]; exact ht.1), second_stop (by norm_num), e64]

end Stopped

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained
