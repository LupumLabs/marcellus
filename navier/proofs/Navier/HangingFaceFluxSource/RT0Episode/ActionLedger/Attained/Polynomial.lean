import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal

/-! # Polynomial evidence is never exact on the diagonal instances

Let a certificate pass the landed rule on the first slab with the diagonal route allowed.
If its price reached the minimum `4h²/c²`, `exact_ae` along the route would force, for almost
every `t` in the open slab, `z = r'/m` and a tight rate test at the positive rate `r'`; on the
diagonal that reads `(1 + 2ht)(P₁ + P₂)(t) = 8h/c`. A polynomial `P₁ + P₂` cannot satisfy this
on a set of positive measure: the polynomial `(1 + 2hX)p - 8h/c` would vanish, and its value at
`-1/(2h)` is `-8h/c`. So the first-slab price is strictly below the minimum, whatever the test
vectors and the offset; so is the full price with a verified second slab allowing the rest at
`e` and a seam jump at most the prefix minus the suffix potential at `e`. The state test is
needed for the certificate to be verified;
the contradiction itself uses only the perspective and rate equalities.

Exact evidence in any class has zero state slack on the whole square at almost every time of
the open slab: the slack is affine, nonnegative on the square and zero at the interior route
state. A regime list cannot be read off the state test of exact evidence.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal

open PotentialLower (Coord dot Cell action Potential Verified rate AC)

noncomputable section

/-- A real polynomial vanishing almost everywhere on a nondegenerate interval is zero. -/
theorem polynomial_eq_zero_of_ae {q : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), q.eval t = 0) : q = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  intro hfin
  have null : volume {x | q.IsRoot x} = 0 := hfin.measure_zero volume
  have off : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∉ {x | q.IsRoot x} :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp null)
  have bad : ∀ᵐ t ∂volume.restrict (Ioc a b), False := by
    filter_upwards [h, off] with t h1 h2
    exact h2 h1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
    Real.volume_Ioc, ENNReal.ofReal_eq_zero] at bad
  linarith

theorem route_allowed {c h : ℝ} {states rates : Set Coord}
    (hs : ∀ t ∈ Icc (0 : ℝ) (1 / 2), route c h t ∈ states)
    (hv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), velocity c h t ∈ rates) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (1 / 2)),
      route c h t ∈ states ∧ rate (route c h) t ∈ rates := by
  filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1 / 2))] with t hn ht
  have hl := lt_of_le_of_ne ht.2 hn
  exact ⟨hs t (Ioc_subset_Icc_self ht), (rate_left hl).symm ▸ hv t ⟨ht.1, hl⟩⟩

/-- E3 on the diagonal instances: a verified first-slab certificate whose slope sum agrees with
a real polynomial on the open slab prices strictly below the minimum `4h²/c²`. -/
theorem polynomial_gap {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c)
    {states rates : Set Coord} {P : Potential} {z : ℝ → Fin 1 → Coord}
    (V : Verified (cells c) states rates P z 0 (1 / 2))
    (hs : ∀ t ∈ Icc (0 : ℝ) (1 / 2), route c h t ∈ states)
    (hv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), velocity c h t ∈ rates)
    (p : Polynomial ℝ) (poly : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), P.first t + P.second t = p.eval t) :
    P.eval (1 / 2) (1, 1) - P.eval 0 (0, 0) < 4 * h ^ 2 / c ^ 2 := by
  obtain ⟨fin, value⟩ := first_slab hc hh hch
  have adm := route_allowed hs hv
  have ends : route c h (1 / 2) = (1, 1) ∧ route c h 0 = (0, 0) :=
    ⟨route_right hc hch le_rfl, by rw [route_left (by norm_num), progress_zero]⟩
  have low := V.lower (by norm_num) (route_ac c h 0 (1 / 2)) adm fin
  rw [ends.1, ends.2, value] at low
  refine lt_of_le_of_ne low fun heq => ?_
  have reach : ∫ t in (0 : ℝ)..1 / 2, action (cells c) (route c h t) (rate (route c h) t) ≤
      P.eval (1 / 2) (route c h (1 / 2)) - P.eval 0 (route c h 0) := by
    rw [value, ends.1, ends.2, heq]
  have tight := exact_ae V (by norm_num) (route_ac c h 0 (1 / 2)) adm fin reach
  set q : Polynomial ℝ := p * (Polynomial.C 1 + Polynomial.C (2 * h) * Polynomial.X) -
    Polynomial.C (8 * h / c)
  have roots : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (1 / 2)), q.eval t = 0 := by
    filter_upwards [tight, ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2)),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1 / 2))]
      with t htt hn ht
    obtain ⟨hq, hr, -⟩ := htt
    have hl := lt_of_le_of_ne ht.2 hn
    have hd := denominator_pos hh.le ht.1.le
    have hm := mass_route (h := h) hc hl.le
    have hsp : 0 < speed c h t := by simp only [speed]; positivity
    have hq0 : 3 / c ^ 2 * ((speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).1) ^ 2 +
        (speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).2) ^ 2) = 0 := by
      have := hq 0
      simp only [cells, rate_left hl, hm, quadratic_eq, velocity, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
      linear_combination this
    have hr0 : 6 / c ^ 2 * (z t 0).1 * speed c h t + 6 / c ^ 2 * (z t 0).2 * speed c h t -
        (P.first t * speed c h t + P.second t * speed c h t) = 0 := by
      have := hr
      simp only [rateSlack, Fin.sum_univ_one, cells, tangent_eq, rate_left hl, velocity, dot,
        Potential.slope] at this
      linear_combination this
    have hsum := (mul_eq_zero.mp hq0).resolve_left (by positivity)
    have a0 : speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).1 = 0 := by
      apply (pow_eq_zero_iff two_ne_zero).mp
      nlinarith [sq_nonneg (speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).1),
        sq_nonneg (speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).2)]
    have b0 : speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).2 = 0 := by
      apply (pow_eq_zero_iff two_ne_zero).mp
      nlinarith [sq_nonneg (speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).1),
        sq_nonneg (speed c h t - 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 * (z t 0).2)]
    have key : speed c h t * ((3 / c ^ 2 * (1 + 2 * h * t) ^ 2) * (P.first t + P.second t) -
        12 / c ^ 2 * speed c h t) = 0 := by
      linear_combination (-(3 / c ^ 2 * (1 + 2 * h * t) ^ 2)) * hr0 +
        (-(6 / c ^ 2) * speed c h t) * a0 + (-(6 / c ^ 2) * speed c h t) * b0
    have key2 := (mul_eq_zero.mp key).resolve_left hsp.ne'
    have hp := poly t ⟨ht.1, hl⟩
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, ← hp]
    have hfac : (3 / c ^ 2 * (1 + 2 * h * t)) *
        ((P.first t + P.second t) * (1 + 2 * h * t) - 8 * h / c) = 0 := by
      simp only [speed] at key2
      linear_combination key2
    exact (mul_eq_zero.mp hfac).resolve_left (by positivity)
  have zero := polynomial_eq_zero_of_ae (by norm_num) roots
  have at_pole := congrArg (Polynomial.eval (-1 / (2 * h))) zero
  simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at at_pole
  have : (1 : ℝ) + 2 * h * (-1 / (2 * h)) = 0 := by field_simp; ring
  rw [this, mul_zero, zero_sub, neg_eq_zero] at at_pole
  exact (by positivity : (0 : ℝ) < 8 * h / c).ne' at_pole

/-- The rest at `e` prices nothing on the second slab. -/
theorem rest_price {ι : Type*} [Fintype ι] {cells : ι → Cell} {post postRates : Set Coord}
    {Q : Potential} {w : ℝ → ι → Coord} (W : Verified cells post postRates Q w (1 / 2) 1)
    {x : Coord} (hx : x ∈ post) (h0 : (0 : Coord) ∈ postRates) :
    Q.eval 1 x - Q.eval (1 / 2) x ≤ 0 := by
  have const : AC (fun _ => x) (1 / 2) 1 :=
    ⟨(LipschitzWith.const x.1).lipschitzOnWith.absolutelyContinuousOnInterval,
     (LipschitzWith.const x.2).lipschitzOnWith.absolutelyContinuousOnInterval⟩
  have hrate (t : ℝ) : rate (fun _ => x) t = 0 := by simp [rate]
  have h := W.lower (by norm_num) const
    (.of_forall fun t => ⟨hx, (hrate t).symm ▸ h0⟩)
    (by simp only [hrate, action, quadratic_zero, zero_div, Finset.sum_const_zero]
        exact integrableOn_zero)
  simpa only [hrate, action, quadratic_zero, zero_div, Finset.sum_const_zero,
    intervalIntegral.integral_zero] using h

/-- E3, two slabs: with any verified second slab allowing the rest at `e` and a seam jump at most
the prefix potential minus the suffix potential at `e`, the certificate prices strictly below
the minimum. -/
theorem polynomial_certificate_gap {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hch : (1 + h) ^ 2 = 1 + 2 * c) {pre preRates post postRates : Set Coord}
    {P Q : Potential} {z w : ℝ → Fin 1 → Coord} {jump : ℝ}
    (V : Verified (cells c) pre preRates P z 0 (1 / 2))
    (W : Verified (cells c) post postRates Q w (1 / 2) 1)
    (hs : ∀ t ∈ Icc (0 : ℝ) (1 / 2), route c h t ∈ pre)
    (hv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), velocity c h t ∈ preRates)
    (hpost : ((1, 1) : Coord) ∈ post) (h0 : (0 : Coord) ∈ postRates)
    (seam : jump ≤ P.eval (1 / 2) (1, 1) - Q.eval (1 / 2) (1, 1))
    (p : Polynomial ℝ) (poly : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), P.first t + P.second t = p.eval t) :
    Q.eval 1 (1, 1) - P.eval 0 (0, 0) + jump < 4 * h ^ 2 / c ^ 2 := by
  have g := polynomial_gap hc hh hch V hs hv p poly
  have r := rest_price W hpost h0
  linarith

/-- E5 for every exact certificate: if a verified first-slab certificate on the square, whose
rates contain the optimizer's, reaches the minimum, then at almost every time of the slab its
state slack is zero on the whole square. -/
theorem exact_flat {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c)
    {rates : Set Coord} {P : Potential} {z : ℝ → Fin 1 → Coord}
    (V : Verified (cells c) square rates P z 0 (1 / 2))
    (hv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), velocity c h t ∈ rates)
    (reach : 4 * h ^ 2 / c ^ 2 ≤ P.eval (1 / 2) (1, 1) - P.eval 0 (0, 0)) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (1 / 2)),
      ∀ x ∈ square, stateSlack (cells c) P z t x = 0 := by
  obtain ⟨fin, value⟩ := first_slab hc hh hch
  have adm := route_allowed (fun t ht => route_mem hc hh hch ht.1) hv
  have ends : route c h (1 / 2) = (1, 1) ∧ route c h 0 = (0, 0) :=
    ⟨route_right hc hch le_rfl, by rw [route_left (by norm_num), progress_zero]⟩
  have tight := exact_ae V (by norm_num) (route_ac c h 0 (1 / 2)) adm fin
    (by rw [value, ends.1, ends.2]; exact reach)
  filter_upwards [tight, ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1 / 2))]
    with t htt hn ht x hx
  obtain ⟨-, -, hzero⟩ := htt
  have hl := lt_of_le_of_ne ht.2 hn
  obtain ⟨ρ0, ρ1⟩ := progress_interior hc hh hch ⟨ht.1, hl⟩
  set ρ := progress c h t
  have hε : 0 < min ρ (1 - ρ) := lt_min ρ0 (by linarith)
  have e1 := min_le_left ρ (1 - ρ)
  have e2 := min_le_right ρ (1 - ρ)
  refine zero_of_beyond (stateSlack_line (cells c) P z t)
    (fun y hy => stateSlack_nonneg V ⟨ht.1.le, ht.2⟩ hy) hzero hx hε ?_
  rw [route_left hl.le]
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hx
  set ε := min ρ (1 - ρ)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;>
    nlinarith [mul_le_mul_of_nonneg_right e1 (by linarith : (0 : ℝ) ≤ 1 - ρ),
      mul_le_mul_of_nonneg_right e2 ρ0.le, mul_nonneg hε.le a0, mul_nonneg hε.le b0,
      mul_le_mul_of_nonneg_left a1 hε.le, mul_le_mul_of_nonneg_left b1 hε.le]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal
