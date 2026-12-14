import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Language
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CornerDominance

/-! # An accepted certificate: the rate obstruction model

The unit square, `T = 1`, `τ = 1/2`, guard `x₁ - x₂ = 1`, integrand `v₁² + v₂²/(2 - x₁)` (terms
`diag(1, 0)` with mass `1` and `diag(0, 1)` with mass `2 - x₁`), from `(0, 0)` to `(1, 1)`.
Both state lists are the corners of the unit square, which lies in the guard half-plane, and the
contact set is the corner `(1, 0)`. The degree-one certificate, costate `(4, 0)` then
`(4t - 4, 4)`, test vectors `(2, 0)` on the first slab and `(0, 2)` on the second, envelopes `4`
and `8`, is valid with price exactly `4`; the two edge clocks attain `4`, so `4` is the least
action of the forward class. On the second piece the first rate test `2 - 2u` vanishes at the end
of the piece. The zero certificate is valid with price `0`: a price equal to a budget decides
nothing.
-/

open MeasureTheory Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Obstruction

open PotentialLower (Coord dot rate AC)
open Certificate

noncomputable section

/-! ## Hull membership -/

theorem mem_hull_of_weights {V : List (ℚ × ℚ)} {n : ℕ} (p : Fin n → ℚ × ℚ) (hp : ∀ i, p i ∈ V)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) {x : Coord}
    (hx : x = ∑ i, w i • toCoord (p i)) : x ∈ hull V := by
  subst hx
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hsum
    (fun i _ => subset_convexHull ℝ _ ⟨p i, hp i, rfl⟩)

/-- The corners of the unit square. -/
def square : List (ℚ × ℚ) := [(0, 0), (1, 0), (1, 1), (0, 1)]

theorem box_mem {x : Coord} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : x ∈ hull square := by
  obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩⟩ := hx
  refine mem_hull_of_weights ![(0, 0), (1, 0), (1, 1), (0, 1)] (fun i => by
      fin_cases i <;> simp [square])
    ![(1 - x.1) * (1 - x.2), x.1 * (1 - x.2), x.1 * x.2, (1 - x.1) * x.2]
    (fun i => by fin_cases i <;> simp <;> positivity) (by simp [Fin.sum_univ_four]; ring) ?_
  ext <;> simp [Fin.sum_univ_four, toCoord] <;> ring

theorem point_mem (w : ℚ × ℚ) : toCoord w ∈ hull [w] :=
  subset_convexHull ℝ _ ⟨w, by simp, rfl⟩

/-! ## The rate obstruction model -/

/-- `diag(1, 0)` with mass `1`; `diag(0, 1)` with mass `2 - x₁`. -/
def rateTerms : Fin 2 → RatTerm := ![⟨1, 0, 0, 1, (0, 0)⟩, ⟨0, 0, 1, 2, (-1, 0)⟩]

def rateModel : Model (Fin 2) := ⟨rateTerms, (0, 0), (1, 1), 1 / 2, 1, square, square, [(1, 0)]⟩

theorem rate_integrand (x v : Coord) :
    rateModel.integrand x v = v.1 ^ 2 + v.2 ^ 2 / (2 - x.1) := by
  simp [Model.integrand, integrand, rateModel, rateTerms, RatTerm.real, Form.eval, Term.mass,
    Fin.sum_univ_two, dot]
  ring_nf

/-- Costate `(4, 0)` then `(2u - 2, 4)` in local time, that is `(4t - 4, 4)`. -/
def rateCert : Certificate (Fin 2) :=
  ⟨[⟨1 / 2, (C 4, 0), ![(C 2, 0), (0, 0)], C 4⟩,
    ⟨1, (C 2 * X - C 2, C 4), ![(0, 0), (0, C 2)], C 8⟩], 1⟩

theorem rateCert_valid : rateCert.Valid rateModel where
  psd i := by fin_cases i <;> norm_num [rateModel, rateTerms, RatTerm.PosSemidef]
  mass_pos w hw i := by
    simp only [rateModel, square, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    fin_cases i <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rateModel, rateTerms, RatTerm.mass, dotQ]
  cut_pos := by norm_num [rateCert]
  cut_lt := by norm_num [rateCert, length]
  steps j hj := by
    simp only [rateCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, piece, rateCert]
  at_contact := by norm_num [time, piece, rateCert, rateModel]
  at_horizon := by norm_num [time, piece, rateCert, rateModel, length]
  rate_tests j hj := by
    simp only [rateCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> constructor <;> intro u hu <;>
      simp [Piece.rateTest, RatTerm.apply, rateModel, rateTerms, piece, rateCert,
        Fin.sum_univ_two, map_ofNat] <;> linarith [hu.2]
  vertex_tests j hj w hw u hu := by
    simp only [rateCert, length, List.length_cons, List.length_nil] at hj
    simp only [slab, ite_self, rateModel, square, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    interval_cases j <;> rcases hw with rfl | rfl | rfl | rfl <;>
      norm_num [Piece.vertexTest, RatTerm.quad, RatTerm.mass, dotQ, rateModel, rateTerms, piece,
        rateCert, duration, time, Fin.sum_univ_two]

theorem rateCert_price : rateCert.price rateModel = 4 := by
  norm_num [price, rateCert, rateModel, length, piece, time, duration, evalPair, dotQ,
    support, jump, cutSet, Finset.sum_range_succ]

/-! ## The edge clocks attain the price -/

theorem lipschitz_affine (p₁ q₁ p₂ q₂ a b : ℝ) :
    ActiveControls.Lipschitz (fun t => (p₁ * t + q₁, p₂ * t + q₂)) a b := by
  have d (p q : ℝ) (t : ℝ) : HasDerivAt (fun u => p * u + q) p t :=
    (((hasDerivAt_id' t).const_mul p).add_const q).congr_deriv (mul_one p)
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => p₁) (a := a) (b := b)
    (fun t _ => d p₁ q₁ t) continuousOn_const
  obtain ⟨L, hL⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => p₂) (a := a) (b := b)
    (fun t _ => d p₂ q₂ t) continuousOn_const
  exact ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩

theorem rate_affine (p₁ q₁ p₂ q₂ t : ℝ) :
    rate (fun t => (p₁ * t + q₁, p₂ * t + q₂)) t = (p₁, p₂) := by
  have d (p q : ℝ) : deriv (fun u => p * u + q) t = p :=
    ((((hasDerivAt_id' t).const_mul p).add_const q).congr_deriv (mul_one p)).deriv
  simp only [rate, d]

/-- `x₁` runs along the bottom edge, then `x₂` along the right edge. -/
def edgeRoute : ℝ → Coord :=
  ActiveControls.glue (1 / 2) (fun t => (2 * t + 0, 0 * t + 0)) (fun t => (0 * t + 1, 2 * t + -1))

theorem edgeRoute_rate_left {t : ℝ} (h : t < 1 / 2) : rate edgeRoute t = (2, 0) := by
  rw [edgeRoute, ActiveControls.rate_glue_left h, rate_affine]

theorem edgeRoute_rate_right {t : ℝ} (h : 1 / 2 < t) : rate edgeRoute t = (0, 2) := by
  rw [edgeRoute, ActiveControls.rate_glue_right h, rate_affine]

theorem const_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = c * (b - a) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc a b)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne b] with t hb ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem edgeRoute_admissible : rateModel.Admissible edgeRoute ∧ rateModel.action edgeRoute = 4 := by
  have left {t : ℝ} (h : t ≤ 1 / 2) : edgeRoute t = (2 * t, 0) := by
    rw [edgeRoute, ActiveControls.glue_left h]
    ext <;> simp
  have right {t : ℝ} (h : 1 / 2 ≤ t) : edgeRoute t = (1, 2 * t - 1) := by
    rcases h.lt_or_eq with h | h
    · rw [edgeRoute, ActiveControls.glue_right h]
      ext <;> simp
      ring
    · subst h
      rw [left le_rfl]
      ext <;> norm_num
  obtain ⟨iL, vL⟩ := const_integral (f := fun t => rateModel.integrand (edgeRoute t)
      (rate edgeRoute t)) (c := 4) (by norm_num : (0 : ℝ) ≤ 1 / 2) fun t ht => by
    rw [rate_integrand, edgeRoute_rate_left ht.2]
    norm_num
  obtain ⟨iR, vR⟩ := const_integral (f := fun t => rateModel.integrand (edgeRoute t)
      (rate edgeRoute t)) (c := 4) (by norm_num : (1 / 2 : ℝ) ≤ 1) fun t ht => by
    rw [rate_integrand, edgeRoute_rate_right ht.1, right ht.1.le]
    norm_num
  have hT : ((rateModel.horizon : ℚ) : ℝ) = 1 := by norm_num [rateModel]
  have hτ : ((rateModel.contact : ℚ) : ℝ) = 1 / 2 := by norm_num [rateModel]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [rateModel]⟩, ?_⟩
  · rw [hT]
    refine ActiveControls.Lipschitz.ac (ActiveControls.Lipschitz.glue (lipschitz_affine _ _ _ _ _ _)
      (lipschitz_affine _ _ _ _ _ _) ?_) zero_le_one
    ext <;> norm_num
  · rw [left (by norm_num)]
    simp [rateModel, toCoord]
  · rw [hT, right (by norm_num)]
    norm_num [rateModel, toCoord]
  · intro t ht
    rw [hτ] at ht
    rw [left ht.2]
    exact box_mem ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨le_rfl, zero_le_one⟩⟩
  · intro t ht
    rw [hτ, hT] at ht
    rw [right ht.1]
    exact box_mem ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · rw [hτ, left le_rfl]
    have e : ((2 : ℝ) * (1 / 2), (0 : ℝ)) = toCoord (1, 0) := by norm_num [toCoord]
    rw [e]
    exact point_mem _
  · rw [hT]
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 / 2))] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [edgeRoute_rate_left h]
      norm_num
    · rw [edgeRoute_rate_right h]
      norm_num
  · rw [hT]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR)
  · rw [Model.action, hT, ← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    norm_num

/-- The least action of the forward class of the rate obstruction model is `4`. -/
theorem rate_isLeast : IsLeast rateModel.actions 4 := by
  refine ⟨⟨edgeRoute, edgeRoute_admissible.1, edgeRoute_admissible.2⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have := rateCert_valid.le_action hr
  rw [rateCert_price] at this
  exact_mod_cast this

/-! ## A price equal to a budget decides nothing -/

def zeroCert : Certificate (Fin 2) :=
  ⟨[⟨1 / 2, (0, 0), fun _ => (0, 0), 0⟩, ⟨1, (0, 0), fun _ => (0, 0), 0⟩], 1⟩

theorem zeroCert_valid : zeroCert.Valid rateModel where
  psd := rateCert_valid.psd
  mass_pos := rateCert_valid.mass_pos
  cut_pos := by norm_num [zeroCert]
  cut_lt := by norm_num [zeroCert, length]
  steps j hj := by
    simp only [zeroCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, piece, zeroCert]
  at_contact := by norm_num [time, piece, zeroCert, rateModel]
  at_horizon := by norm_num [time, piece, zeroCert, rateModel, length]
  rate_tests j hj := by
    simp only [zeroCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> constructor <;> intro u hu <;>
      simp [Piece.rateTest, RatTerm.apply, piece, zeroCert]
  vertex_tests j hj w hw u hu := by
    simp only [zeroCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [Piece.vertexTest, RatTerm.quad, piece, zeroCert]

theorem zeroCert_price : zeroCert.price rateModel = 0 := by
  norm_num [price, zeroCert, rateModel, length, piece, time, duration, evalPair, dotQ,
    support, jump, cutSet, Finset.sum_range_succ]

/-- Two valid certificates for one model, each with price equal to its budget: at the budget `4`
an admissible path costs at most `4`, at the budget `0` every admissible path costs more. -/
theorem budget_undecided :
    rateCert.Valid rateModel ∧ rateCert.price rateModel = 4 ∧
      (∃ r, rateModel.Admissible r ∧ rateModel.action r ≤ 4) ∧
      zeroCert.Valid rateModel ∧ zeroCert.price rateModel = 0 ∧
      ∀ r, rateModel.Admissible r → 0 < rateModel.action r := by
  refine ⟨rateCert_valid, rateCert_price, ⟨edgeRoute, edgeRoute_admissible.1,
    edgeRoute_admissible.2.le⟩, zeroCert_valid, zeroCert_price, fun r hr => ?_⟩
  have := rateCert_valid.le_action hr
  rw [rateCert_price] at this
  push_cast at this
  linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Obstruction
