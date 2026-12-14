import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Relaxation

/-! # Which checks carry the soundness

D3. For the test vectors `v̂/mᵢ(x̂)` of an anchor the rate test `P - 2∑ Sᵢzᵢ ≤ 0` is the dual
feasibility `P - 2G(x̂)v̂ ≤ 0` (`anchor_residual`). That `v̂` maximizes `P·v - vᵀG(x̂)v` over
`v ≥ 0` needs in addition `v̂ ≥ 0` and `(P - 2G(x̂)v̂)·v̂ = 0` (`Form.KKT`); the language checks
neither and soundness needs neither, so a valid envelope does not show that the anchor attains
`H₊`. For `G = I`, `τ = 1/2`, `T = 1` (least action `3`), zero test vectors with costate `(2, 2)`
pass every check but the rate test and price `4`: dropping the residual sign test is unsound. The
certificate of D7 uses the anchor velocity `(0, -2)`, which is not forward, and is valid.

D6. In the same model a free certificate with an artificial cut at `3/4` and costate jump
`(0, 1)` has price `43/16`; the cut is charged `1`, the largest value of the jump on the
square. Without that charge the price would be `59/16 > 3`.

D7. Anchors may leave the state set, and even the positive-mass region. The rate obstruction
certificate rebuilt from the anchors `(-1, 5)` and `(3, -1)`, both outside the unit square, the
second where the mass `2 - x₁` is negative, is valid with price `4`, the least action.
-/

open MeasureTheory Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Checks

open PotentialLower (Coord dot rate AC)
open Certificate Obstruction Relaxation

noncomputable section

variable {ι : Type} [Fintype ι]

/-- Every check of `Valid` except the rate tests. -/
structure AllButRate (M : Model ι) (c : Certificate ι) : Prop where
  psd : ∀ i, (M.terms i).PosSemidef
  mass_pos : ∀ w ∈ M.first ++ M.second, ∀ i, 0 < (M.terms i).mass w
  cut_pos : 0 < c.cut
  cut_lt : c.cut < c.length
  steps : ∀ j < c.length, c.time j < c.time (j + 1)
  at_contact : c.time c.cut = M.contact
  at_horizon : c.time c.length = M.horizon
  vertex_tests : ∀ j < c.length, ∀ w ∈ c.slab M j,
    Nonneg ((c.piece j).vertexTest M.terms (c.duration j) w)

/-! ## D3: the rate test is load-bearing -/

/-- The model of D1 with `τ = 1/2`, `T = 1`. -/
abbrev unitHalf : Model (Fin 1) := unitModel (1 / 2) 1

theorem unitHalf_isLeast : IsLeast unitHalf.actions 3 := by
  have h := (stopped_no_gap (τ := 1 / 2) (T := 1) (by norm_num) (by norm_num)).2.2.2.1
  norm_num at h
  exact h

/-- Zero test vectors with costate `(2, 2)` and envelope `0`. -/
def wrongCert : Certificate (Fin 1) :=
  ⟨[⟨1 / 2, (C 2, C 2), ![(0, 0)], 0⟩, ⟨1, (C 2, C 2), ![(0, 0)], 0⟩], 1⟩

/-- D3 refuted: evidence passing every check except the rate test, the residual sign test, prices
`4`, above the least action `3`. -/
theorem wrong_branch :
    AllButRate unitHalf wrongCert ∧ ¬ wrongCert.Valid unitHalf ∧
      wrongCert.price unitHalf = 4 ∧ IsLeast unitHalf.actions 3 := by
  refine ⟨⟨(stopCert_valid (τ := 1 / 2) (T := 1) (by norm_num) (by norm_num)).psd,
    (stopCert_valid (τ := 1 / 2) (T := 1) (by norm_num) (by norm_num)).mass_pos,
    by norm_num [wrongCert], by norm_num [wrongCert, length], fun j hj => ?_,
    by norm_num [time, Certificate.piece, wrongCert, unitModel],
    by norm_num [time, Certificate.piece, wrongCert, unitModel, length], fun j hj w hw u hu => ?_⟩,
    fun hv => ?_, ?_, unitHalf_isLeast⟩
  · simp only [wrongCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, Certificate.piece, wrongCert]
  · simp only [wrongCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [Piece.vertexTest, RatTerm.quad, Certificate.piece, wrongCert]
  · have h := (hv.rate_tests 0 (by norm_num [wrongCert, length])).1 0 (by norm_num)
    norm_num [Piece.rateTest, RatTerm.apply, unitModel, unitTerms, Certificate.piece,
      wrongCert] at h
  · norm_num [price, wrongCert, unitModel, length, Certificate.piece, time, duration,
      evalPair, dotQ, support, jump, cutSet, Finset.sum_range_succ]

/-! ## D6: the charge at an artificial cut is load-bearing -/

/-- Constant costates `(4, 2)`, `(0, 2)`, `(0, 3)` on `[0, 1/2]`, `[1/2, 3/4]`, `[3/4, 1]`. -/
def cutCert : Certificate (Fin 1) :=
  ⟨[⟨1 / 2, (C 4, C 2), ![(C 2, C 1)], C 5⟩, ⟨3 / 4, (0, C 2), ![(0, C 1)], C 1⟩,
    ⟨1, (0, C 3), ![(0, C (3 / 2))], C (9 / 4)⟩], 1⟩

theorem cutCert_valid : cutCert.Valid unitHalf where
  psd := (stopCert_valid (τ := 1 / 2) (T := 1) (by norm_num) (by norm_num)).psd
  mass_pos := (stopCert_valid (τ := 1 / 2) (T := 1) (by norm_num) (by norm_num)).mass_pos
  cut_pos := by norm_num [cutCert]
  cut_lt := by norm_num [cutCert, length]
  steps j hj := by
    simp only [cutCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, Certificate.piece, cutCert]
  at_contact := by norm_num [time, Certificate.piece, cutCert, unitModel]
  at_horizon := by norm_num [time, Certificate.piece, cutCert, unitModel, length]
  rate_tests j hj := by
    simp only [cutCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> constructor <;> intro u hu <;>
      norm_num [Piece.rateTest, RatTerm.apply, unitModel, unitTerms, Certificate.piece, cutCert,
        map_ofNat]
  vertex_tests j hj w hw u hu := by
    simp only [cutCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;>
      norm_num [Piece.vertexTest, RatTerm.quad, RatTerm.mass, dotQ, unitModel, unitTerms,
        Certificate.piece, cutCert, duration, time]

/-- D6 refuted: the artificial cut is charged `1`; dropping the charge would price `59/16`,
above the least action `3`. -/
theorem dropped_charge :
    cutCert.Valid unitHalf ∧ cutCert.price unitHalf = 43 / 16 ∧
      support (cutCert.cutSet unitHalf 2) (cutCert.jump 2) = 1 ∧
      IsLeast unitHalf.actions 3 ∧ (3 : ℝ) < ((43 / 16 + 1 : ℚ) : ℝ) := by
  refine ⟨cutCert_valid, ?_, ?_, unitHalf_isLeast, by norm_num⟩
  · norm_num [price, cutCert, unitModel, length, Certificate.piece, time, duration,
      evalPair, dotQ, support, jump, cutSet, square, Finset.sum_range_succ,
      Finset.sum_Ico_eq_sum_range]
  · norm_num [cutCert, unitModel, Certificate.piece, evalPair, dotQ, support, jump, cutSet,
      square]

/-! ## D7: anchors outside the state set -/

/-- The rate obstruction certificate with the test vectors of the anchors `(-1, 5)` (velocity
`(2, 0)`) and `(3, -1)` (velocity `(0, -2)`). -/
def anchorCert : Certificate (Fin 2) :=
  ⟨[⟨1 / 2, (C 4, 0), ![(C 2, 0), (C (2 / 3), 0)], C 4⟩,
    ⟨1, (C 2 * X - C 2, C 4), ![(0, C (-2)), (0, C 2)], C 8⟩], 1⟩

theorem anchorCert_valid : anchorCert.Valid rateModel where
  psd := rateCert_valid.psd
  mass_pos := rateCert_valid.mass_pos
  cut_pos := by norm_num [anchorCert]
  cut_lt := by norm_num [anchorCert, length]
  steps j hj := by
    simp only [anchorCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, Certificate.piece, anchorCert]
  at_contact := by norm_num [time, Certificate.piece, anchorCert, rateModel]
  at_horizon := by norm_num [time, Certificate.piece, anchorCert, rateModel, length]
  rate_tests j hj := by
    simp only [anchorCert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> constructor <;> intro u hu <;>
      simp [Piece.rateTest, RatTerm.apply, rateModel, rateTerms, Certificate.piece, anchorCert,
        Fin.sum_univ_two, map_ofNat] <;> linarith [hu.2]
  vertex_tests j hj w hw u hu := by
    simp only [anchorCert, length, List.length_cons, List.length_nil] at hj
    simp only [slab, ite_self, rateModel, square, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    interval_cases j <;> rcases hw with rfl | rfl | rfl | rfl <;>
      norm_num [Piece.vertexTest, RatTerm.quad, RatTerm.mass, dotQ, rateModel, rateTerms,
        Certificate.piece, anchorCert, duration, time, Fin.sum_univ_two]

theorem hull_square_subset : hull square ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine convexHull_min ?_ ((convex_Icc 0 1).prod (convex_Icc 0 1))
  rintro _ ⟨w, hw, rfl⟩
  simp only [square, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> norm_num [toCoord]

/-- D7 resolved the other way: the anchors of a valid certificate of price `4`, the least action
(`rate_isLeast`), lie outside the unit square, one where a mass is negative, and its anchor
velocity `(0, -2)` is not forward. -/
theorem anchor_outside :
    anchorCert.Valid rateModel ∧ anchorCert.price rateModel = 4 ∧
      toCoord (-1, 5) ∉ hull square ∧ toCoord (3, -1) ∉ hull square ∧
      (rateTerms 1).mass (3, -1) < 0 ∧
      (∀ u : ℝ, ∀ i, realPair u ((anchorCert.piece 0).tests i) =
        anchorTests (fun i => (rateTerms i).real) (toCoord (-1, 5)) (2, 0) i) ∧
      (∀ u : ℝ, ∀ i, realPair u ((anchorCert.piece 1).tests i) =
        anchorTests (fun i => (rateTerms i).real) (toCoord (3, -1)) (0, -2) i) ∧
      ((0 : ℝ), (-2 : ℝ)) ∉ forward := by
  refine ⟨anchorCert_valid, ?_, fun h => ?_, fun h => ?_, by norm_num [rateTerms, RatTerm.mass,
    dotQ], fun u i => ?_, fun u i => ?_, fun h => by norm_num [forward] at h⟩
  · norm_num [price, anchorCert, rateModel, length, Certificate.piece, time, duration,
      evalPair, dotQ, support, jump, cutSet, Finset.sum_range_succ]
  · have := (hull_square_subset h).1.1
    norm_num [toCoord] at this
  · have := (hull_square_subset h).1.2
    norm_num [toCoord] at this
  · fin_cases i <;>
      norm_num [realPair, anchorTests, Certificate.piece, anchorCert, rateTerms, RatTerm.real,
        Term.mass, toCoord, dot]
  · fin_cases i <;>
      norm_num [realPair, anchorTests, Certificate.piece, anchorCert, rateTerms, RatTerm.real,
        Term.mass, toCoord, dot]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Checks
