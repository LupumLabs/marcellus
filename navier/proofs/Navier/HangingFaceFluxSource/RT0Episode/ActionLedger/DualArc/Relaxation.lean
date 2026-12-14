import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Obstruction

/-! # The rate-constrained dual against its relaxation

A free certificate (`P = 2∑ Sᵢzᵢ` on every piece) is the `H`-only form of the language: its
envelopes cover every rate, so it prices every path of the rate-relaxed class from below
(`Certificate.Valid.le_relaxed`); the forward class is contained in the relaxed one.

D1. A stopped coordinate does not force a gap. For `G = I` on the unit square with the guard
`x₁ = 1` at `τ`, rational `0 < τ < T`, the free certificate with constant costates `(2/τ, 2/T)` and
`(0, 2/T)` has price `1/τ + 1/T`; the two chords attain it, so it is the least action of the
forward class and of the rate-relaxed class, while that route keeps `x₁` stopped on `(τ, T)`.

D2. The relaxation can lower the value. In the rate obstruction model the least forward action is
`4` (`Obstruction.rate_isLeast`), the non-monotone route that bends `x₁` back by `u(1 - u)/10` on
the second slab lies in the rate-relaxed class and costs at most `1987/500`, so every free valid
certificate has price at most `1987/500 < 4`. The forward certificate of price `4` is not free.
-/

open MeasureTheory Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Relaxation

open PotentialLower (Coord dot rate AC)
open Certificate Obstruction

noncomputable section

/-! ## D1: `G = I` with a stopped coordinate -/

/-- One term `S = I` with mass `1`. -/
def unitTerms : Fin 1 → RatTerm := ![⟨1, 0, 1, 1, (0, 0)⟩]

/-- The unit square, contact `x₁ = 1` at `τ` (the right edge), horizon `T`. -/
def unitModel (τ T : ℚ) : Model (Fin 1) :=
  ⟨unitTerms, (0, 0), (1, 1), τ, T, square, square, [(1, 0), (1, 1)]⟩

theorem unit_integrand (τ T : ℚ) (x v : Coord) :
    (unitModel τ T).integrand x v = v.1 ^ 2 + v.2 ^ 2 := by
  simp [Model.integrand, integrand, unitModel, unitTerms, RatTerm.real, Form.eval, Term.mass,
    dot]

/-- `|P|²/4`. -/
def quarter (a b : ℚ) : ℚ := (a ^ 2 + b ^ 2) / 4

/-- Constant costates `(2/τ, 2/T)` and `(0, 2/T)`, tests `P/2`, envelopes `|P|²/4`. -/
def stopCert (τ T : ℚ) : Certificate (Fin 1) :=
  ⟨[⟨τ, (C (2 / τ), C (2 / T)), ![(C (1 / τ), C (1 / T))], C (quarter (2 / τ) (2 / T))⟩,
    ⟨T, (0, C (2 / T)), ![(0, C (1 / T))], C (quarter 0 (2 / T))⟩], 1⟩

theorem stopCert_free (τ T : ℚ) : (stopCert τ T).Free (unitModel τ T) := by
  intro j hj
  simp only [stopCert, length, List.length_cons, List.length_nil] at hj
  interval_cases j <;> refine Prod.ext ?_ ?_ <;> refine Polynomial.funext fun u => ?_ <;>
    simp [Piece.rateTest, RatTerm.apply, unitModel, unitTerms, Certificate.piece, stopCert] <;>
    ring

theorem stopCert_valid {τ T : ℚ} (hτ : 0 < τ) (hT : τ < T) :
    (stopCert τ T).Valid (unitModel τ T) where
  psd i := by fin_cases i; norm_num [unitModel, unitTerms, RatTerm.PosSemidef]
  mass_pos w hw i := by
    fin_cases i
    norm_num [unitModel, unitTerms, RatTerm.mass, dotQ]
  cut_pos := by norm_num [stopCert]
  cut_lt := by norm_num [stopCert, length]
  steps j hj := by
    simp only [stopCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> simpa [time, Certificate.piece, stopCert]
  at_contact := by simp [time, Certificate.piece, stopCert, unitModel]
  at_horizon := by simp [time, Certificate.piece, stopCert, unitModel, length]
  rate_tests j hj := by
    rw [stopCert_free τ T j hj]
    exact ⟨fun u _ => by simp, fun u _ => by simp⟩
  vertex_tests j hj w hw u hu := by
    simp only [stopCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;>
      simp [Piece.vertexTest, RatTerm.quad, RatTerm.mass, dotQ, unitModel, unitTerms,
        Certificate.piece, stopCert, duration, time, quarter] <;> exact le_of_eq (by ring)

theorem stopCert_price {τ T : ℚ} (hτ : 0 < τ) (hT : τ < T) :
    (stopCert τ T).price (unitModel τ T) = 1 / τ + 1 / T := by
  have hT0 : T ≠ 0 := (hτ.trans hT).ne'
  simp [price, stopCert, unitModel, length, Certificate.piece, time, duration, evalPair, dotQ,
    support, jump, cutSet, Finset.sum_range_succ, quarter]
  field_simp
  ring

/-- `x₁ = t/τ` then stopped at `1`; `x₂ = t/T` throughout. -/
def stopRoute (τ T : ℝ) : ℝ → Coord :=
  ActiveControls.glue τ (fun t => (τ⁻¹ * t + 0, T⁻¹ * t + 0)) (fun t => (0 * t + 1, T⁻¹ * t + 0))

theorem stopRoute_admissible {τ T : ℚ} (hτ : 0 < τ) (hT : τ < T) :
    (unitModel τ T).Admissible (stopRoute τ T) ∧
      (unitModel τ T).action (stopRoute τ T) = 1 / τ + 1 / T ∧
      ∀ t ∈ Ioo (τ : ℝ) T, (rate (stopRoute τ T) t).1 = 0 := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hT' : (τ : ℝ) < T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := hτ'.trans hT'
  have left {t : ℝ} (h : t ≤ τ) : stopRoute τ T t = (t / τ, t / T) := by
    rw [stopRoute, ActiveControls.glue_left h]
    ext <;> simp [div_eq_inv_mul]
  have right {t : ℝ} (h : (τ : ℝ) ≤ t) : stopRoute τ T t = (1, t / T) := by
    rcases h.lt_or_eq with h | h
    · rw [stopRoute, ActiveControls.glue_right h]
      ext <;> simp [div_eq_inv_mul]
    · subst h
      rw [left le_rfl]
      ext <;> simp [hτ'.ne']
  have rateL {t : ℝ} (h : t < τ) : rate (stopRoute τ T) t = ((τ : ℝ)⁻¹, (T : ℝ)⁻¹) := by
    rw [stopRoute, ActiveControls.rate_glue_left h, rate_affine]
  have rateR {t : ℝ} (h : (τ : ℝ) < t) : rate (stopRoute τ T) t = ((0 : ℝ), (T : ℝ)⁻¹) := by
    rw [stopRoute, ActiveControls.rate_glue_right h, rate_affine]
  obtain ⟨iL, vL⟩ := const_integral (f := fun t => (unitModel τ T).integrand (stopRoute τ T t)
      (rate (stopRoute τ T) t)) (c := (τ : ℝ)⁻¹ ^ 2 + (T : ℝ)⁻¹ ^ 2) hτ'.le fun t ht => by
    rw [unit_integrand, rateL ht.2]
  obtain ⟨iR, vR⟩ := const_integral (f := fun t => (unitModel τ T).integrand (stopRoute τ T t)
      (rate (stopRoute τ T) t)) (c := (0 : ℝ) ^ 2 + (T : ℝ)⁻¹ ^ 2) hT'.le fun t ht => by
    rw [unit_integrand, rateR ht.1]
  have hH : (((unitModel τ T).horizon : ℚ) : ℝ) = T := rfl
  have hC : (((unitModel τ T).contact : ℚ) : ℝ) = τ := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hτ, hT⟩⟩, ?_, fun t ht => by rw [rateR ht.1]⟩
  · rw [hH]
    exact ActiveControls.Lipschitz.ac (ActiveControls.Lipschitz.glue
      (lipschitz_affine _ _ _ _ _ _) (lipschitz_affine _ _ _ _ _ _) (by ext <;> simp
        [hτ'.ne'])) hT0.le
  · rw [left hτ'.le]
    simp [unitModel, toCoord]
  · rw [hH, right hT'.le]
    simp [unitModel, toCoord, hT0.ne']
  · intro t ht
    rw [hC] at ht
    rw [left ht.2]
    exact box_mem ⟨⟨div_nonneg ht.1 hτ'.le, (div_le_one hτ').2 ht.2⟩,
      ⟨div_nonneg ht.1 hT0.le, (div_le_one hT0).2 (ht.2.trans hT'.le)⟩⟩
  · intro t ht
    rw [hC, hH] at ht
    rw [right ht.1]
    exact box_mem ⟨⟨zero_le_one, le_rfl⟩,
      ⟨div_nonneg (hτ'.le.trans ht.1) hT0.le, (div_le_one hT0).2 ht.2⟩⟩
  · rw [hC, left le_rfl, div_self hτ'.ne']
    refine mem_hull_of_weights ![(1, 0), (1, 1)] (fun i => by fin_cases i <;> simp [unitModel])
      ![1 - τ / T, τ / T] (fun i => by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sub_nonneg]
          exact (div_le_one hT0).2 hT'.le
        · simpa using div_nonneg hτ'.le hT0.le) (by simp) ?_
    ext <;> simp [toCoord]
  · rw [hH]
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (τ : ℝ))] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [rateL h]
      exact ⟨inv_nonneg.2 hτ'.le, inv_nonneg.2 hT0.le⟩
    · rw [rateR h]
      exact ⟨le_rfl, inv_nonneg.2 hT0.le⟩
  · rw [hH]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).1 (iL.trans iR)
  · rw [Model.action, hH, ← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    field_simp
    ring

/-- D1 refuted: the free certificate prices the least action of the forward and of the rate-relaxed
class for `G = I`, and `stopRoute`, which attains it (`stopRoute_admissible`), stops `x₁` on the
whole second slab. -/
theorem stopped_no_gap {τ T : ℚ} (hτ : 0 < τ) (hT : τ < T) :
    (stopCert τ T).Valid (unitModel τ T) ∧ (stopCert τ T).Free (unitModel τ T) ∧
      (stopCert τ T).price (unitModel τ T) = 1 / τ + 1 / T ∧
      IsLeast (unitModel τ T).actions (1 / τ + 1 / T) ∧
      IsLeast (unitModel τ T).relaxedActions (1 / τ + 1 / T) ∧
      ∀ t ∈ Ioo (τ : ℝ) T, (rate (stopRoute τ T) t).1 = 0 := by
  obtain ⟨adm, cost, stop⟩ := stopRoute_admissible hτ hT
  have hv := stopCert_valid hτ hT
  have hp : ((stopCert τ T).price (unitModel τ T) : ℝ) = 1 / τ + 1 / T := by
    rw [stopCert_price hτ hT]
    push_cast
    ring
  refine ⟨hv, stopCert_free τ T, stopCert_price hτ hT, ⟨⟨_, adm, cost⟩, ?_⟩,
    ⟨⟨_, adm.relaxed, cost⟩, ?_⟩, stop⟩
  · rintro _ ⟨r, hr, rfl⟩
    rw [← hp]
    exact hv.le_action hr
  · rintro _ ⟨r, hr, rfl⟩
    rw [← hp]
    exact hv.le_relaxed (stopCert_free τ T) hr

/-! ## D2: the relaxation lowers the value of the rate obstruction model -/

/-- `x₁ = 1 - u(1 - u)/10` with `u = 2t - 1`. -/
def bend (t : ℝ) : ℝ := 1 - 1 / 10 * (2 * t - 1) * (2 - 2 * t)

def bendRate (t : ℝ) : ℝ := -(1 / 10) * (6 - 8 * t)

theorem bend_hasDerivAt (t : ℝ) : HasDerivAt bend (bendRate t) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).sub_const 1).const_mul (1 / 10 : ℝ)).mul
    (((hasDerivAt_id' t).const_mul 2).const_sub 2)
  refine (h.const_sub 1).congr_deriv ?_
  simp only [bendRate]
  ring

/-- The bottom edge, then the bent right edge: `x₁` decreases on `(1/2, 3/4)`. -/
def bendRoute : ℝ → Coord :=
  ActiveControls.glue (1 / 2) (fun t => (2 * t + 0, 0 * t + 0)) (fun t => (bend t, 2 * t + -1))

theorem bendRoute_rate_right {t : ℝ} (h : 1 / 2 < t) : rate bendRoute t = (bendRate t, 2) := by
  rw [bendRoute, ActiveControls.rate_glue_right h]
  have d₂ : deriv (fun u : ℝ => 2 * u + -1) t = 2 :=
    ((((hasDerivAt_id' t).const_mul 2).add_const (-1 : ℝ))).congr_deriv (mul_one 2) |>.deriv
  simp only [rate, (bend_hasDerivAt t).deriv, d₂]

/-- The bound `p(t) ≥ x₁'² + 4/(2 - x₁)` on the second slab. -/
def bound (t : ℝ) : ℝ :=
  16 / 25 * t ^ 4 - 48 / 25 * t ^ 3 + 108 / 25 * t ^ 2 - 108 / 25 * t + 133 / 25

def boundPrimitive (t : ℝ) : ℝ :=
  16 / 125 * t ^ 5 - 12 / 25 * t ^ 4 + 36 / 25 * t ^ 3 - 54 / 25 * t ^ 2 + 133 / 25 * t

theorem boundPrimitive_hasDerivAt (t : ℝ) : HasDerivAt boundPrimitive (bound t) t := by
  have h := (((((hasDerivAt_pow 5 t).const_mul (16 / 125 : ℝ)).sub
    ((hasDerivAt_pow 4 t).const_mul (12 / 25 : ℝ))).add
    ((hasDerivAt_pow 3 t).const_mul (36 / 25 : ℝ))).sub
    ((hasDerivAt_pow 2 t).const_mul (54 / 25 : ℝ))).add
    ((hasDerivAt_id' t).const_mul (133 / 25 : ℝ))
  refine h.congr_deriv ?_
  simp only [bound]
  push_cast
  ring

theorem bend_bounds {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    0 ≤ 2 - bend t - 1 ∧ bend t ∈ Icc (0 : ℝ) 1 := by
  have h₁ : 0 ≤ (2 * t - 1) * (2 - 2 * t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  have h₂ : (2 * t - 1) * (2 - 2 * t) ≤ 1 := by nlinarith [sq_nonneg (4 * t - 3)]
  refine ⟨by unfold bend; linarith, ?_, ?_⟩ <;> unfold bend <;> linarith

theorem integrand_le_bound {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    bendRate t ^ 2 + 2 ^ 2 / (2 - bend t) ≤ bound t := by
  obtain ⟨hs, -⟩ := bend_bounds ht
  set s := 2 - bend t - 1 with hsdef
  have hpos : 0 < 2 - bend t := by linarith
  have key : 2 ^ 2 / (2 - bend t) ≤ 4 * (1 - s + s ^ 2) := by
    rw [div_le_iff₀ hpos]
    have e : 2 - bend t = 1 + s := by rw [hsdef]; ring
    rw [e]
    nlinarith [pow_nonneg hs 3]
  have e : bound t = bendRate t ^ 2 + 4 * (1 - s + s ^ 2) := by
    simp only [bound, bendRate, hsdef, bend]
    ring
  linarith

theorem bendRoute_relaxed : rateModel.Relaxed bendRoute ∧ rateModel.action bendRoute ≤ 1987 / 500 ∧
    ∀ t ∈ Ioo (1 / 2 : ℝ) (3 / 4), (rate bendRoute t).1 < 0 := by
  have left {t : ℝ} (h : t ≤ 1 / 2) : bendRoute t = (2 * t, 0) := by
    rw [bendRoute, ActiveControls.glue_left h]
    ext <;> simp
  have right {t : ℝ} (h : 1 / 2 < t) : bendRoute t = (bend t, 2 * t - 1) := by
    rw [bendRoute, ActiveControls.glue_right h]
    ext <;> simp
    ring
  have hT : ((rateModel.horizon : ℚ) : ℝ) = 1 := by norm_num [rateModel]
  have hτ : ((rateModel.contact : ℚ) : ℝ) = 1 / 2 := by norm_num [rateModel]
  have contR : ContinuousOn (fun t => bendRate t ^ 2 + 2 ^ 2 / (2 - bend t)) (Icc (1 / 2) 1) := by
    refine ((by unfold bendRate; fun_prop : Continuous fun t => bendRate t ^ 2).continuousOn).add
      (continuousOn_const.div (by unfold bend; fun_prop) fun t ht => ?_)
    linarith [(bend_bounds ht).1]
  have boundCont : Continuous bound := by unfold bound; fun_prop
  obtain ⟨iL, vL⟩ := const_integral (f := fun t => rateModel.integrand (bendRoute t)
      (rate bendRoute t)) (c := 4) (by norm_num : (0 : ℝ) ≤ 1 / 2) fun t ht => by
    rw [rate_integrand, bendRoute, ActiveControls.rate_glue_left ht.2, rate_affine,
      ActiveControls.glue_left ht.2.le]
    norm_num
  have onR : ∀ t ∈ Ioc (1 / 2 : ℝ) 1, rateModel.integrand (bendRoute t) (rate bendRoute t) =
      bendRate t ^ 2 + 2 ^ 2 / (2 - bend t) := fun t ht => by
    rw [rate_integrand, bendRoute_rate_right ht.1, right ht.1]
  have iR : IntervalIntegrable (fun t => rateModel.integrand (bendRoute t) (rate bendRoute t))
      volume (1 / 2) 1 := by
    refine (contR.intervalIntegrable_of_Icc (by norm_num)).congr fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    exact (onR t ht).symm
  have vR : ∫ t in (1 / 2 : ℝ)..1, rateModel.integrand (bendRoute t) (rate bendRoute t) ≤
      987 / 500 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (g := fun t =>
      bendRate t ^ 2 + 2 ^ 2 / (2 - bend t)) fun t ht => onR t ⟨ht.1, ht.2.le⟩]
    refine (intervalIntegral.integral_mono_on (by norm_num)
      (contR.intervalIntegrable_of_Icc (by norm_num)) (boundCont.intervalIntegrable _ _)
      fun t ht => integrand_le_bound ht).trans_eq ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => boundPrimitive_hasDerivAt t)
      (boundCont.intervalIntegrable _ _)]
    norm_num [boundPrimitive]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [rateModel]⟩, ?_, fun t ht => ?_⟩
  · rw [hT]
    refine ActiveControls.Lipschitz.ac (ActiveControls.Lipschitz.glue
      (lipschitz_affine _ _ _ _ _ _) ?_ ?_) zero_le_one
    · obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := 1 / 2) (b := 1)
        (fun t _ => bend_hasDerivAt t)
        (by unfold bendRate; fun_prop : Continuous bendRate).continuousOn
      obtain ⟨L, hL⟩ := (lipschitz_affine 2 (-1) 0 0 (1 / 2) 1)
      exact ⟨max K L, hK.weaken (le_max_left _ _), hL.1.weaken (le_max_right _ _)⟩
    · ext <;> norm_num [bend]
  · rw [left (by norm_num)]
    simp [rateModel, toCoord]
  · rw [hT, right (by norm_num)]
    norm_num [rateModel, toCoord, bend]
  · intro t ht
    rw [hτ] at ht
    rw [left ht.2]
    exact box_mem ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨le_rfl, zero_le_one⟩⟩
  · intro t ht
    rw [hτ, hT] at ht
    rcases ht.1.lt_or_eq with h | h
    · rw [right h]
      exact box_mem ⟨(bend_bounds ⟨ht.1, ht.2⟩).2, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · rw [← h, left le_rfl]
      exact box_mem ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩
  · rw [hτ, left le_rfl]
    have e : ((2 : ℝ) * (1 / 2), (0 : ℝ)) = toCoord (1, 0) := by norm_num [toCoord]
    rw [e]
    exact point_mem _
  · rw [hT]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR)
  · rw [Model.action, hT, ← intervalIntegral.integral_add_adjacent_intervals iL iR, vL]
    linarith
  · rw [bendRoute_rate_right ht.1]
    simp only [bendRate]
    nlinarith [ht.2]

/-- The forward certificate of price `4` uses the rate cone: on its second piece the first rate
test is `2 - 2u`. -/
theorem rateCert_not_free : ¬ rateCert.Free rateModel := by
  intro h
  have e := congrArg (fun p => (Polynomial.eval 0 p.1 : ℚ)) (h 1 (by norm_num [rateCert, length]))
  norm_num [Piece.rateTest, RatTerm.apply, rateModel, rateTerms, Certificate.piece, rateCert,
    Fin.sum_univ_two] at e

/-- D2 confirmed. Every free valid certificate of the rate obstruction model has price at most
`1987/500`, below the least forward action `4`, which the valid forward certificate attains. -/
theorem relaxation_gap :
    (∀ c : Certificate (Fin 2), c.Valid rateModel → c.Free rateModel →
      (c.price rateModel : ℝ) ≤ 1987 / 500) ∧ (1987 / 500 : ℝ) < 4 ∧
      IsLeast rateModel.actions 4 ∧ rateCert.Valid rateModel ∧ rateCert.price rateModel = 4 ∧
      ¬ rateCert.Free rateModel := by
  obtain ⟨rel, cost, -⟩ := bendRoute_relaxed
  exact ⟨fun c hc hf => (hc.le_relaxed hf rel).trans cost, by norm_num, rate_isLeast,
    rateCert_valid, rateCert_price, rateCert_not_free⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Relaxation
