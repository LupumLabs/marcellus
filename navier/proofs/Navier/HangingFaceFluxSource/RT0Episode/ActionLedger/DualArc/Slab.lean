import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Checks
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Contact

/-! # Two slab constants on the thin diagonal, and irrational optima

Model: the segment `D = {(s, s) : 0 ≤ s ≤ 1}` from `(0, 0)` to `(1, 1)`, `G = I/(1 + x₁)`, `T = 1`,
contact `x₁ = 1/2` at `τ = 1/2`; `K₁ = {(s, s) : 0 ≤ s ≤ 1/2}`, `K₂ = D` and `Z` the point
`(1/2, 1/2)`.

D4. A valid two-piece certificate, one piece per slab with a constant costate, prices at most
`7/6`: on each slab the envelope dominates `(1 + x₁)|P₊|²/4` at the largest state, and the
resulting quadratic in the two constants peaks at `(4/3, 4/3)`, `(1, 1)`. That certificate is
valid with price `7/6`. The true value is `16((√(3/2) - 1)² + (√2 - √(3/2))²)`: on the segment
the action is `2V'²` with `V = 2√(1 + x₁)`, Cauchy and Schwarz bound each slab, and the clocks
with `√(1 + x₁)` linear on each slab attain it. The value exceeds `7/6`.

D5. Prices are rational. If the least action of the forward class of a model is irrational,
every valid certificate prices strictly below it. The thin-diagonal least action
`96 - 16√6 - 32√3` is irrational, so no certificate is exact there; the rate obstruction model and
the `G = I` model with `τ = 1/2`, `T = 1` have exact ones.
-/

open MeasureTheory Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Slab

open PotentialLower (Coord dot rate AC)
open Certificate Obstruction Relaxation
open StopCalibration (frozen frozen_eq integral_defect defect_integrable)

noncomputable section

/-- One term `S = I` with mass `1 + x₁`. -/
def diagTerms : Fin 1 → RatTerm := ![⟨1, 0, 1, 1, (1, 0)⟩]

def diagModel : Model (Fin 1) :=
  ⟨diagTerms, (0, 0), (1, 1), 1 / 2, 1, [(0, 0), (1 / 2, 1 / 2)], [(0, 0), (1, 1)],
    [(1 / 2, 1 / 2)]⟩

theorem diag_integrand (x v : Coord) :
    diagModel.integrand x v = (v.1 ^ 2 + v.2 ^ 2) / (1 + x.1) := by
  simp [Model.integrand, integrand, diagModel, diagTerms, RatTerm.real, Form.eval, Term.mass,
    dot]

/-! ## D4: the best two-constant price -/

def diagCert : Certificate (Fin 1) :=
  ⟨[⟨1 / 2, (C (4 / 3), C (4 / 3)), ![(C (2 / 3), C (2 / 3))], C (4 / 3)⟩,
    ⟨1, (C 1, C 1), ![(C (1 / 2), C (1 / 2))], C 1⟩], 1⟩

theorem diagCert_valid : diagCert.Valid diagModel where
  psd i := by fin_cases i; norm_num [diagModel, diagTerms, RatTerm.PosSemidef]
  mass_pos w hw i := by
    fin_cases i
    simp only [diagModel, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> norm_num [diagModel, diagTerms, RatTerm.mass, dotQ]
  cut_pos := by norm_num [diagCert]
  cut_lt := by norm_num [diagCert, length]
  steps j hj := by
    simp only [diagCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, Certificate.piece, diagCert]
  at_contact := by norm_num [time, Certificate.piece, diagCert, diagModel]
  at_horizon := by norm_num [time, Certificate.piece, diagCert, diagModel, length]
  rate_tests j hj := by
    simp only [diagCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> constructor <;> intro u hu <;>
      norm_num [Piece.rateTest, RatTerm.apply, diagModel, diagTerms, Certificate.piece, diagCert,
        map_ofNat]
  vertex_tests j hj w hw u hu := by
    simp only [diagCert, length, List.length_cons, List.length_nil] at hj
    simp only [slab, diagModel, diagCert] at hw
    interval_cases j <;> norm_num at hw <;> rcases hw with rfl | rfl <;>
      norm_num [Piece.vertexTest, RatTerm.quad, RatTerm.mass, dotQ, diagModel, diagTerms,
        Certificate.piece, diagCert, duration, time]

theorem diagCert_price : diagCert.price diagModel = 7 / 6 := by
  norm_num [price, diagCert, diagModel, length, Certificate.piece, time, duration, evalPair,
    dotQ, support, jump, cutSet, Finset.sum_range_succ]

theorem mul_pos_part (p : ℝ) : p * max p 0 = max p 0 ^ 2 := by
  rcases le_total p 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]
    ring

/-- At the state `x`, the velocity `(1 + x₁)P₊/2` collects `(1 + x₁)|P₊|²/4`. -/
theorem collect (P : Coord) (x : Coord) (hx : 0 < 1 + x.1) :
    dot P (((1 + x.1) / 2) • (max P.1 0, max P.2 0)) -
      diagModel.integrand x (((1 + x.1) / 2) • (max P.1 0, max P.2 0)) =
      (1 + x.1) * (max P.1 0 ^ 2 + max P.2 0 ^ 2) / 4 := by
  rw [diag_integrand]
  have e₁ := mul_pos_part P.1
  have e₂ := mul_pos_part P.2
  have d : dot P (((1 + x.1) / 2) • (max P.1 0, max P.2 0)) =
      (1 + x.1) / 2 * (max P.1 0 ^ 2 + max P.2 0 ^ 2) := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← e₁, ← e₂]
    ring
  rw [d]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  ring

/-- The envelope mean of a constant piece dominates the collected value at any slab state. -/
theorem mean_ge {c : Certificate (Fin 1)} (hc : c.Valid diagModel) {j : ℕ} (hj : j < c.length)
    {a b : ℚ} (hP : (c.piece j).costate = (C a, C b)) {x : Coord}
    (hx : x ∈ hull (c.slab diagModel j))
    {v : Coord} (hv : v ∈ forward) :
    dot ((a : ℝ), (b : ℝ)) v - diagModel.integrand x v ≤ (mean (c.piece j).envelope : ℝ) := by
  rw [← aeval_mean]
  have hconst : ∀ u ∈ Icc (0 : ℝ) 1, dot ((a : ℝ), (b : ℝ)) v - diagModel.integrand x v ≤
      aeval u (c.piece j).envelope := by
    intro u hu
    have h := hc.envelope_local hj hu x hx v hv
    rw [hP] at h
    simpa [realPair, dot] using h
  have := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume))
    ((Polynomial.continuous_aeval _).intervalIntegrable 0 1) hconst
  simpa using this

theorem scalar₁ (p : ℝ) : p / 2 - 3 / 16 * max p 0 ^ 2 ≤ 1 / 3 := by
  rcases le_total p 0 with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (p - 4 / 3)]

theorem scalar₂ (p : ℝ) : p / 2 - 1 / 4 * max p 0 ^ 2 ≤ 1 / 4 := by
  rcases le_total p 0 with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (p - 1)]

theorem mem_segment₁ : toCoord (1 / 2, 1 / 2) ∈ hull [(0, 0), (1 / 2, 1 / 2)] :=
  subset_convexHull ℝ _ ⟨(1 / 2, 1 / 2), by simp, rfl⟩

theorem mem_segment₂ : toCoord (1, 1) ∈ hull [(0, 0), (1, 1)] :=
  subset_convexHull ℝ _ ⟨(1, 1), by simp, rfl⟩

/-- Every valid two-piece certificate with constant costates prices at most `7/6`. -/
theorem constant_price_le {c : Certificate (Fin 1)} (hc : c.Valid diagModel) (hlen : c.length = 2)
    {a₀ b₀ a₁ b₁ : ℚ} (h₀ : (c.piece 0).costate = (C a₀, C b₀))
    (h₁ : (c.piece 1).costate = (C a₁, C b₁)) : c.price diagModel ≤ 7 / 6 := by
  have hcut : c.cut = 1 := by have := hc.cut_pos; have := hc.cut_lt; omega
  have t₁ : c.time 1 = 1 / 2 := by have := hc.at_contact; rw [hcut] at this; simpa [diagModel]
  have t₂ : c.time 2 = 1 := by have := hc.at_horizon; rw [hlen] at this; simpa [diagModel]
  have d₀ : c.duration 0 = 1 / 2 := by simp [duration, t₁, time_zero]
  have d₁ : c.duration 1 = 1 / 2 := by simp only [duration, t₂, t₁]; norm_num
  have s₀ : c.slab diagModel 0 = [(0, 0), (1 / 2, 1 / 2)] := by simp [slab, hcut, diagModel]
  have s₁ : c.slab diagModel 1 = [(0, 0), (1, 1)] := by simp [slab, hcut, diagModel]
  have m₀ := mean_ge hc (j := 0) (by omega) h₀ (s₀ ▸ mem_segment₁)
    (v := ((1 + (toCoord (1 / 2, 1 / 2)).1) / 2) • (max ((a₀ : ℝ), (b₀ : ℝ)).1 0,
      max ((a₀ : ℝ), (b₀ : ℝ)).2 0))
    ⟨mul_nonneg (by norm_num [toCoord]) (le_max_right _ _),
      mul_nonneg (by norm_num [toCoord]) (le_max_right _ _)⟩
  have m₁ := mean_ge hc (j := 1) (by omega) h₁ (s₁ ▸ mem_segment₂)
    (v := ((1 + (toCoord (1, 1)).1) / 2) • (max ((a₁ : ℝ), (b₁ : ℝ)).1 0,
      max ((a₁ : ℝ), (b₁ : ℝ)).2 0))
    ⟨mul_nonneg (by norm_num [toCoord]) (le_max_right _ _),
      mul_nonneg (by norm_num [toCoord]) (le_max_right _ _)⟩
  rw [collect _ _ (by norm_num [toCoord])] at m₀
  rw [collect _ _ (by norm_num [toCoord])] at m₁
  have hj1 : c.jump 1 = (a₁ - a₀, b₁ - b₀) := by
    simp only [jump, Nat.sub_self, h₀, h₁, evalPair, eval_C]
    rfl
  have hs : support (c.cutSet diagModel 1) (c.jump 1) = (a₁ - a₀) / 2 + (b₁ - b₀) / 2 := by
    rw [hj1]
    simp only [cutSet, hcut, lt_irrefl, if_false, if_true, diagModel, support, dotQ,
      List.foldr_cons, List.foldr_nil, List.headD_cons, max_self]
    ring
  have hf : dotQ (evalPair 1 (c.piece (c.length - 1)).costate) diagModel.finish = a₁ + b₁ := by
    rw [hlen]
    simp [h₁, evalPair, dotQ, diagModel]
  have hz : dotQ (evalPair 0 (c.piece 0).costate) diagModel.start = 0 := by
    simp [h₀, evalPair, dotQ, diagModel]
  have hp : c.price diagModel = a₁ + b₁ - (1 / 2 * mean (c.piece 0).envelope +
      1 / 2 * mean (c.piece 1).envelope) - ((a₁ - a₀) / 2 + (b₁ - b₀) / 2) := by
    rw [price, hf, hz, hlen, Finset.sum_range_succ, Finset.sum_range_one, d₀, d₁,
      show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton, hs]
    ring
  have key : ((c.price diagModel : ℚ) : ℝ) ≤ ((7 / 6 : ℚ) : ℝ) := by
    rw [hp]
    push_cast
    norm_num [toCoord] at m₀ m₁
    nlinarith [scalar₁ a₀, scalar₁ b₀, scalar₂ a₁, scalar₂ b₁]
  exact_mod_cast key

/-- D4, constant row: `7/6` is the best price of a valid two-piece certificate with constant
costates. -/
theorem best_constant_price :
    IsGreatest {p : ℚ | ∃ c : Certificate (Fin 1), c.Valid diagModel ∧ c.length = 2 ∧
      (∃ a₀ b₀ a₁ b₁ : ℚ, (c.piece 0).costate = (C a₀, C b₀) ∧
        (c.piece 1).costate = (C a₁, C b₁)) ∧ c.price diagModel = p} (7 / 6) := by
  refine ⟨⟨diagCert, diagCert_valid, by norm_num [diagCert, length],
    ⟨4 / 3, 4 / 3, 1, 1, by simp [Certificate.piece, diagCert],
      by simp [Certificate.piece, diagCert]⟩, diagCert_price⟩, ?_⟩
  rintro _ ⟨c, hc, hlen, ⟨a₀, b₀, a₁, b₁, h₀, h₁⟩, rfl⟩
  exact constant_price_le hc hlen h₀ h₁

/-! ## D4: the true value -/

/-- `16((√(3/2) - 1)² + (√2 - √(3/2))²)`. -/
def diagValue : ℝ := 16 * ((Real.sqrt (3 / 2) - 1) ^ 2 + (Real.sqrt 2 - Real.sqrt (3 / 2)) ^ 2)

/-- `1/√(1 + y)`. -/
def lift (y : ℝ) : ℝ := 1 / Real.sqrt (1 + y)

theorem lift_continuousOn : ContinuousOn lift (Icc 0 1) :=
  continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.add continuousOn_id)) fun y hy =>
      (Real.sqrt_pos.2 (by linarith [hy.1])).ne'

/-- `∫₀ʸ 1/√(1 + z) = 2(√(1 + y) - 1)` on `[0, 1]`. -/
theorem lift_primitive {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..y, frozen lift z = 2 * (Real.sqrt (1 + y) - 1) := by
  have sub (z : ℝ) (hz : z ∈ uIcc (0 : ℝ) y) : z ∈ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hy.1] at hz
    exact ⟨hz.1, hz.2.trans hy.2⟩
  rw [intervalIntegral.integral_congr fun z hz => frozen_eq (sub z hz)]
  have deriv (z : ℝ) (hz : z ∈ uIcc (0 : ℝ) y) :
      HasDerivAt (fun z => 2 * Real.sqrt (1 + z)) (lift z) z := by
    have pos : 0 < 1 + z := by linarith [(sub z hz).1]
    have d := (((hasDerivAt_id' z).const_add 1).sqrt pos.ne').const_mul 2
    refine d.congr_deriv ?_
    have p := Real.sqrt_pos.2 pos
    unfold lift
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((lift_continuousOn.mono fun z hz => sub z (by rwa [uIcc_of_le hy.1]))
      |>.intervalIntegrable_of_Icc hy.1)]
  norm_num
  ring

/-- The hull of a diagonal segment lies on the diagonal. -/
theorem hull_diag {V : List (ℚ × ℚ)} (hV : ∀ w ∈ V, w.1 = w.2 ∧ 0 ≤ w.1 ∧ w.1 ≤ 1) :
    hull V ⊆ {x : Coord | x.1 = x.2 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e, h₀, h₁⟩ := hV w hw
    refine ⟨by simp [toCoord, e], ?_, ?_⟩ <;> simp only [toCoord]
    · exact_mod_cast h₀
    · exact_mod_cast h₁
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hx.1,
        hy.1]
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [hx.2.1, hy.2.1]
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [hx.2.2, hy.2.2]

theorem hull_point (p : ℚ × ℚ) : hull [p] = {toCoord p} := by
  have : toCoord '' {w | w ∈ [p]} = {toCoord p} := by ext; simp
  rw [hull, this, convexHull_singleton]

/-- Every admissible path costs at least `diagValue`: with `V = ∫₀^{x₁} 1/√(1 + y)` the action
is `2∫ V'²`, and Cauchy and Schwarz bound each slab. -/
theorem diag_lower {r : ℝ → Coord} (hr : diagModel.Admissible r) :
    diagValue ≤ diagModel.action r := by
  have hT : ((diagModel.horizon : ℚ) : ℝ) = 1 := by norm_num [diagModel]
  have hτ : ((diagModel.contact : ℚ) : ℝ) = 1 / 2 := by norm_num [diagModel]
  have onDiag : ∀ t ∈ Icc (0 : ℝ) 1, (r t).1 = (r t).2 ∧ 0 ≤ (r t).1 ∧ (r t).1 ≤ 1 := by
    intro t ht
    rcases le_total t (1 / 2) with h | h
    · refine hull_diag (fun w hw => ?_) (hr.first t ⟨ht.1, by rw [hτ]; exact h⟩)
      simp only [diagModel, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> norm_num
    · refine hull_diag (fun w hw => ?_) (hr.second t ⟨by rw [hτ]; exact h, by rw [hT]; exact ht.2⟩)
      simp only [diagModel, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> norm_num
  have hac := hr.ac
  rw [hT] at hac
  have half : (r (1 / 2)).1 = 1 / 2 := by
    have := hr.touch
    rw [hτ] at this
    change r (1 / 2) ∈ hull [(1 / 2, 1 / 2)] at this
    rw [hull_point] at this
    rw [this]
    norm_num [toCoord]
  have r0 : (r 0).1 = 0 := by rw [hr.start]; simp [diagModel, toCoord]
  have r1 : (r 1).1 = 1 := by
    have := hr.finish
    rw [hT] at this
    rw [this]
    simp [diagModel, toCoord]
  -- the rates agree on the open interval
  have rateEq : ∀ t ∈ Ioo (0 : ℝ) 1, (rate r t).2 = (rate r t).1 := by
    intro t ht
    have near : (fun u => (r u).2) =ᶠ[nhds t] fun u => (r u).1 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu =>
        (onDiag u ⟨hu.1.le, hu.2.le⟩).1.symm
    simp only [rate, near.deriv_eq]
  obtain ⟨acV, dV⟩ := StopCalibration.Route.primitive_chain lift_continuousOn hac.first
  set V := fun t => ∫ z in (0 : ℝ)..(r t).1, frozen lift z with hV
  have act : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      diagModel.integrand (r t) (rate r t) = 2 * deriv V t ^ 2 := by
    have dV' := (ae_restrict_iff' measurableSet_Ioc).2 (dV.mono fun t h' hmem =>
      h' (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hmem))
    filter_upwards [dV', ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with t hd hmem hne
    have hx := onDiag t (Ioc_subset_Icc_self hmem)
    have pos : 0 < 1 + (r t).1 := by linarith [hx.2.1]
    rw [(hd ⟨hx.2.1, hx.2.2⟩).deriv, diag_integrand, rateEq t ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
    unfold lift
    rw [mul_pow, div_pow, Real.sq_sqrt pos.le]
    change ((rate r t).1 ^ 2 + (rate r t).1 ^ 2) / (1 + (r t).1) = _
    field_simp
    simp only [rate]
    ring
  have fin := hr.finite
  rw [hT] at fin
  have sq : IntervalIntegrable (fun t => deriv V t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (fin.div_const 2).congr (act.mono fun t ht => ?_)
    change diagModel.integrand (r t) (rate r t) / 2 = deriv V t ^ 2
    rw [ht]
    ring
  have subL : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have subR : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have whole : diagModel.action r = 2 * ((∫ t in (0 : ℝ)..1 / 2, deriv V t ^ 2) +
      ∫ t in (1 / 2 : ℝ)..1, deriv V t ^ 2) := by
    rw [Model.action, hT, intervalIntegral.integral_add_adjacent_intervals (sq.mono_set subL)
      (sq.mono_set subR), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 act] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact ht hmem
  have slab (a b : ℝ) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
      (V b - V a) ^ 2 / (b - a) ≤ ∫ t in a..b, deriv V t ^ 2 := by
    have sub : uIcc a b ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb
    have d := integral_defect ((V b - V a) / (b - a)) (acV.mono sub) (sq.mono_set sub)
    have nn : 0 ≤ ∫ t in a..b, (deriv V t - (V b - V a) / (b - a)) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
    have hd : 0 < b - a := sub_pos.2 hab
    have e : (V b - V a) ^ 2 / (b - a) = 2 * ((V b - V a) / (b - a)) * (V b - V a) -
        ((V b - V a) / (b - a)) ^ 2 * (b - a) := by
      field_simp
      ring
    linarith
  have v0 : V 0 = 0 := by simp [hV, r0]
  have vh : V (1 / 2) = 2 * (Real.sqrt (3 / 2) - 1) := by
    simp only [hV, half]
    rw [lift_primitive ⟨by norm_num, by norm_num⟩]
    norm_num
  have v1 : V 1 = 2 * (Real.sqrt 2 - 1) := by
    simp only [hV, r1]
    rw [lift_primitive ⟨by norm_num, le_rfl⟩]
    norm_num
  have s₁ := slab 0 (1 / 2) (by norm_num) le_rfl (by norm_num)
  have s₂ := slab (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  rw [v0, vh] at s₁
  rw [vh, v1] at s₂
  rw [whole, diagValue]
  have e₁ : (2 * (Real.sqrt (3 / 2) - 1) - 0) ^ 2 / (1 / 2 - 0) =
      8 * (Real.sqrt (3 / 2) - 1) ^ 2 := by ring
  have e₂ : (2 * (Real.sqrt 2 - 1) - 2 * (Real.sqrt (3 / 2) - 1)) ^ 2 / (1 - 1 / 2) =
      8 * (Real.sqrt 2 - Real.sqrt (3 / 2)) ^ 2 := by ring
  rw [e₁] at s₁
  rw [e₂] at s₂
  linarith

theorem sqrt_facts : Real.sqrt (3 / 2) ^ 2 = 3 / 2 ∧ Real.sqrt 2 ^ 2 = 2 ∧
    1 < Real.sqrt (3 / 2) ∧ Real.sqrt (3 / 2) < Real.sqrt 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), ?_,
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

/-- `√(1 + x₁)` on the first slab. -/
def w₁ (t : ℝ) : ℝ := 1 + 2 * (Real.sqrt (3 / 2) - 1) * t

/-- `√(1 + x₁)` on the second slab. -/
def w₂ (t : ℝ) : ℝ := Real.sqrt (3 / 2) + 2 * (Real.sqrt 2 - Real.sqrt (3 / 2)) * (t - 1 / 2)

/-- The clocks with `√(1 + x₁)` linear on each slab. -/
def diagRoute : ℝ → Coord :=
  ActiveControls.glue (1 / 2) (fun t => (w₁ t ^ 2 - 1, w₁ t ^ 2 - 1))
    (fun t => (w₂ t ^ 2 - 1, w₂ t ^ 2 - 1))

theorem square_hasDerivAt {w : ℝ → ℝ} {k : ℝ} (hw : ∀ t, HasDerivAt w k t) (t : ℝ) :
    HasDerivAt (fun t => w t ^ 2 - 1) (2 * w t * k) t := by
  refine (((hw t).pow 2).sub_const 1).congr_deriv ?_
  ring

theorem w₁_hasDerivAt (t : ℝ) : HasDerivAt w₁ (2 * (Real.sqrt (3 / 2) - 1)) t :=
  (((hasDerivAt_id' t).const_mul _).const_add 1).congr_deriv (mul_one _)

theorem w₂_hasDerivAt (t : ℝ) : HasDerivAt w₂ (2 * (Real.sqrt 2 - Real.sqrt (3 / 2))) t :=
  ((((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).const_mul _).const_add _).congr_deriv (mul_one _)

theorem diag_lipschitz {w : ℝ → ℝ} {k : ℝ} (hw : ∀ t, HasDerivAt w k t) (a b : ℝ) :
    ActiveControls.Lipschitz (fun t => (w t ^ 2 - 1, w t ^ 2 - 1)) a b := by
  have cont : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := a) (b := b)
    (fun t _ => square_hasDerivAt hw t)
    ((continuous_const.mul cont).mul continuous_const).continuousOn
  exact ⟨K, hK, hK⟩

theorem diag_rate {w : ℝ → ℝ} {k : ℝ} (hw : ∀ t, HasDerivAt w k t) (t : ℝ) :
    rate (fun t => (w t ^ 2 - 1, w t ^ 2 - 1)) t = (2 * w t * k, 2 * w t * k) := by
  simp only [rate, (square_hasDerivAt hw t).deriv]

theorem diagRoute_admissible :
    diagModel.Admissible diagRoute ∧ diagModel.action diagRoute = diagValue := by
  obtain ⟨a2, b2, a1, ab⟩ := sqrt_facts
  set a := Real.sqrt (3 / 2)
  set b := Real.sqrt 2
  have hT : ((diagModel.horizon : ℚ) : ℝ) = 1 := by norm_num [diagModel]
  have hτ : ((diagModel.contact : ℚ) : ℝ) = 1 / 2 := by norm_num [diagModel]
  have w₁range {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 1 ≤ w₁ t ∧ w₁ t ≤ a := by
    unfold w₁
    constructor <;> nlinarith [ht.1, ht.2]
  have w₂range {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : a ≤ w₂ t ∧ w₂ t ≤ b := by
    unfold w₂
    constructor <;> nlinarith [ht.1, ht.2]
  have seam : w₁ (1 / 2) = w₂ (1 / 2) := by simp only [w₁, w₂]; ring
  have left {t : ℝ} (h : t ≤ 1 / 2) : diagRoute t = (w₁ t ^ 2 - 1, w₁ t ^ 2 - 1) :=
    ActiveControls.glue_left h
  have right {t : ℝ} (h : 1 / 2 ≤ t) : diagRoute t = (w₂ t ^ 2 - 1, w₂ t ^ 2 - 1) := by
    rcases h.lt_or_eq with h | h
    · exact ActiveControls.glue_right h
    · subst h
      rw [left le_rfl, seam]
  have mid : w₁ (1 / 2) = a := by simp only [w₁]; ring
  have cost (w : ℝ) (k : ℝ) (hw : 0 < w) : diagModel.integrand (w ^ 2 - 1, w ^ 2 - 1)
      (2 * w * k, 2 * w * k) = 8 * k ^ 2 := by
    rw [diag_integrand]
    have : (1 : ℝ) + (w ^ 2 - 1) = w ^ 2 := by ring
    simp only [this]
    field_simp
    ring
  obtain ⟨iL, vL⟩ := const_integral (f := fun t => diagModel.integrand (diagRoute t)
      (rate diagRoute t)) (c := 8 * (2 * (a - 1)) ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    fun t ht => by
      rw [diagRoute, ActiveControls.rate_glue_left ht.2, diag_rate w₁_hasDerivAt,
        ActiveControls.glue_left ht.2.le]
      exact cost _ _ (by linarith [(w₁range ⟨ht.1.le, ht.2.le⟩).1])
  obtain ⟨iR, vR⟩ := const_integral (f := fun t => diagModel.integrand (diagRoute t)
      (rate diagRoute t)) (c := 8 * (2 * (b - a)) ^ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    fun t ht => by
      rw [diagRoute, ActiveControls.rate_glue_right ht.1, diag_rate w₂_hasDerivAt,
        ActiveControls.glue_right ht.1]
      exact cost _ _ (by linarith [(w₂range ⟨ht.1.le, ht.2.le⟩).1])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [diagModel]⟩, ?_⟩
  · rw [hT]
    exact ActiveControls.Lipschitz.ac (ActiveControls.Lipschitz.glue
      (diag_lipschitz w₁_hasDerivAt _ _) (diag_lipschitz w₂_hasDerivAt _ _) (by rw [seam]))
      zero_le_one
  · rw [left (by norm_num)]
    simp [w₁, diagModel, toCoord]
  · rw [hT, right (by norm_num)]
    have : w₂ 1 = b := by simp only [w₂]; ring
    rw [this, b2]
    norm_num [diagModel, toCoord]
  · intro t ht
    rw [hτ] at ht
    rw [left ht.2]
    obtain ⟨l, u⟩ := w₁range ht
    refine mem_hull_of_weights ![(0, 0), (1 / 2, 1 / 2)] (fun i => by
        fin_cases i <;> simp [diagModel])
      ![1 - 2 * (w₁ t ^ 2 - 1), 2 * (w₁ t ^ 2 - 1)] (fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one] <;>
          nlinarith [mul_nonneg (sub_nonneg.2 l) (by linarith : (0 : ℝ) ≤ w₁ t + 1),
            mul_le_mul u u (by linarith) (by linarith : (0 : ℝ) ≤ a)]) (by simp) ?_
    ext <;> simp [toCoord] <;> ring
  · intro t ht
    rw [hτ, hT] at ht
    rw [right ht.1]
    obtain ⟨l, u⟩ := w₂range ht
    refine mem_hull_of_weights ![(0, 0), (1, 1)] (fun i => by fin_cases i <;> simp [diagModel])
      ![1 - (w₂ t ^ 2 - 1), w₂ t ^ 2 - 1] (fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one] <;>
          nlinarith [mul_le_mul l l (by linarith) (by linarith : (0 : ℝ) ≤ w₂ t),
            mul_le_mul u u (by linarith) (by linarith : (0 : ℝ) ≤ b)]) (by simp) ?_
    ext <;> simp [toCoord]
  · rw [hτ, left le_rfl, mid, a2]
    have e : ((3 / 2 : ℝ) - 1, (3 / 2 : ℝ) - 1) = toCoord (1 / 2, 1 / 2) := by norm_num [toCoord]
    rw [e]
    exact point_mem _
  · rw [hT]
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 / 2)),
      ae_restrict_mem measurableSet_Ioc] with t hne hmem
    rcases lt_or_gt_of_ne hne with h | h
    · rw [diagRoute, ActiveControls.rate_glue_left h, diag_rate w₁_hasDerivAt]
      have := (w₁range ⟨hmem.1.le, h.le⟩).1
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [diagRoute, ActiveControls.rate_glue_right h, diag_rate w₂_hasDerivAt]
      have := (w₂range ⟨h.le, hmem.2⟩).1
      exact ⟨by nlinarith, by nlinarith⟩
  · rw [hT]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR)
  · rw [Model.action, hT, ← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR,
      diagValue]
    ring

/-- D4: the least action of the thin-diagonal forward class is `diagValue`. -/
theorem diag_isLeast : IsLeast diagModel.actions diagValue :=
  ⟨⟨diagRoute, diagRoute_admissible.1, diagRoute_admissible.2⟩, by
    rintro _ ⟨r, hr, rfl⟩
    exact diag_lower hr⟩

theorem value_gt : (7 / 6 : ℝ) < diagValue := by
  obtain ⟨a2, b2, -, -⟩ := sqrt_facts
  have ha : (12247 / 10000 : ℝ) < Real.sqrt (3 / 2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ha' : Real.sqrt (3 / 2) < 12248 / 10000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb : (14142 / 10000 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold diagValue
  nlinarith [mul_lt_mul'' (show (2247 / 10000 : ℝ) < Real.sqrt (3 / 2) - 1 by linarith)
      (show (2247 / 10000 : ℝ) < Real.sqrt (3 / 2) - 1 by linarith) (by norm_num) (by norm_num),
    mul_lt_mul'' (show (1894 / 10000 : ℝ) < Real.sqrt 2 - Real.sqrt (3 / 2) by linarith)
      (show (1894 / 10000 : ℝ) < Real.sqrt 2 - Real.sqrt (3 / 2) by linarith) (by norm_num)
      (by norm_num)]

/-- D4 refuted: two event-aware constants are not value-complete on the thin diagonal. -/
theorem constants_incomplete :
    IsGreatest {p : ℚ | ∃ c : Certificate (Fin 1), c.Valid diagModel ∧ c.length = 2 ∧
      (∃ a₀ b₀ a₁ b₁ : ℚ, (c.piece 0).costate = (C a₀, C b₀) ∧
        (c.piece 1).costate = (C a₁, C b₁)) ∧ c.price diagModel = p} (7 / 6) ∧
      IsLeast diagModel.actions diagValue ∧ (7 / 6 : ℝ) < diagValue :=
  ⟨best_constant_price, diag_isLeast, value_gt⟩

/-! ## D5: rational prices and irrational optima -/

/-- A valid certificate prices strictly below an irrational least action of the forward class. -/
theorem price_lt_of_irrational {ι : Type} [Fintype ι] {M : Model ι} {c : Certificate ι}
    (hc : c.Valid M) {V : ℝ} (hV : IsLeast M.actions V) (hirr : Irrational V) :
    (c.price M : ℝ) < V := by
  obtain ⟨r, hr, e⟩ := hV.1
  exact lt_of_le_of_ne (e ▸ hc.le_action hr) (hirr.ne_rat _).symm

theorem diagValue_eq : diagValue = 96 - 32 * (Real.sqrt (3 / 2) * (1 + Real.sqrt 2)) := by
  obtain ⟨a2, b2, -, -⟩ := sqrt_facts
  unfold diagValue
  linear_combination 32 * a2 + 16 * b2

theorem diagValue_irrational : Irrational diagValue := by
  obtain ⟨a2, b2, -, -⟩ := sqrt_facts
  rintro ⟨q, hq⟩
  rw [diagValue_eq] at hq
  set r : ℝ := (((96 - q) / 32 : ℚ) : ℝ)
  have hr : Real.sqrt (3 / 2) * (1 + Real.sqrt 2) = r := by
    simp only [r]
    push_cast
    linarith
  apply irrational_sqrt_two
  refine ⟨((96 - q) / 32) ^ 2 / 3 - 3 / 2, ?_⟩
  push_cast
  have h2 : r ^ 2 = 3 / 2 * (3 + 2 * Real.sqrt 2) := by
    rw [← hr, mul_pow, a2]
    linear_combination (3 / 2) * b2
  simp only [r] at h2
  push_cast at h2
  linarith

/-- D5: no valid certificate is exact on the thin diagonal; exactness holds for the rate
obstruction model and for `G = I`. -/
theorem exactness :
    Irrational diagValue ∧
      (∀ c : Certificate (Fin 1), c.Valid diagModel → (c.price diagModel : ℝ) < diagValue) ∧
      (rateCert.price rateModel = 4 ∧ IsLeast rateModel.actions 4) ∧
      ((stopCert (1 / 2) 1).price (unitModel (1 / 2) 1) = 3 ∧
        IsLeast (unitModel (1 / 2) 1).actions 3) := by
  refine ⟨diagValue_irrational, fun c hc => price_lt_of_irrational hc diag_isLeast
    diagValue_irrational, ⟨rateCert_price, rate_isLeast⟩, ?_, Checks.unitHalf_isLeast⟩
  rw [stopCert_price (by norm_num) (by norm_num)]
  norm_num

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Slab
