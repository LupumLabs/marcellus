import Max.BackwardEuler.BackwardEulerAnchorProfileLimits
import Max.BackwardEuler.BackwardEulerAnchorFittedBall
import Max.BackwardEuler.BackwardEulerAnchorDisplacementCompleteness
import Max.BackwardEuler.BackwardEulerAnchorShapeCompleteness
import Max.BackwardEuler.BackwardEulerAnchorSupportCompleteness
import Max.BackwardEuler.BackwardEulerAnchorRadiusWidth

/-! # Acceptance from the native anchor profile's arithmetic and margin bounds -/

namespace Max.BackwardEulerAnchorProfileCompleteness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerAnchorCapture
open Max.BackwardEulerAnchorChecks
open Max.BackwardEulerAnchorDisplacementCompleteness
open Max.BackwardEulerAnchorPowerCompleteness
open Max.BackwardEulerAnchorRadiusWidth (radius_square_preflight_of_success)
open Max.BackwardEulerAnchorShapeCompleteness
open Max.BackwardEulerAnchorSupportCompleteness
open Max.BackwardEulerAnchorWidthCompleteness
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowCapture (windowAdmitted)
open Max.BackwardEulerWindowSpectrum (checkedWindow_of_check)

set_option autoImplicit false

private abbrev Row := Std.Array Fraction 33#usize
private abbrev Checked := core.result.Result Unit MaxBackwardEulerWindowSource.euler_word.window.Error

private theorem accept_scan (w : Usize) (body : Usize → Result (ControlFlow Usize Checked))
    (step : ∀ j, j.val < w.val → ∃ k, k.val = j.val + 1 ∧ body j = ok (cont k))
    (doneAt : ∀ j, w.val ≤ j.val → body j = ok (done (.Ok ()))) :
    loop body 0#usize = ok (.Ok ()) := by
  have run : loop body 0#usize ⦃ out => out = .Ok () ⦄ := by
    apply loop.spec_decr_nat (fun j : Usize => w.val - j.val) (fun j : Usize => j.val ≤ w.val)
    · intro j h
      change j.val ≤ w.val at h
      by_cases inside : j.val < w.val
      · obtain ⟨k, next, eval⟩ := step j inside
        rw [eval, WP.spec_ok]
        change k.val ≤ w.val ∧ w.val - k.val < w.val - j.val
        omega
      · rw [doneAt j (le_of_not_gt inside), WP.spec_ok]
    · exact Nat.zero_le _
  obtain ⟨_, succeeded, rfl⟩ := spec_imp_exists run
  exact succeeded

private theorem next_slot {j w : Usize} (inside : j.val < w.val) :
    ∃ k : Usize, j + 1#usize = ok k ∧ k.val = j.val + 1 := by
  have limit : w.val ≤ Usize.max := by scalar_tac
  apply spec_imp_exists
  apply Usize.add_spec
  change j.val + 1 ≤ Usize.max
  omega

private theorem anchor_width_run {cert : anchors.AnchorCertificate} (shape : AnchorShape cert) :
    ∃ w : Usize, cert.degrees.len + 1#usize = ok w ∧ w.val = width cert := by
  have cap := shape.moments_bound
  have max : 33 ≤ Usize.max := by scalar_tac
  have fits : cert.degrees.len.val + 1 ≤ Usize.max := by
    rw [Slice.len_val]
    exact (Nat.succ_le_succ cap).trans max
  obtain ⟨w, run, value⟩ := spec_imp_exists (Usize.add_spec (y := 1#usize) fits)
  exact ⟨w, run, by simpa [Slice.len_val] using value⟩

private theorem le_returns_true {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    (order : fractionValue x ≤ fractionValue y) : Fraction.le x y = ok true := by
  simp [le_eq_decide hx hy, order]

/-- Arithmetic preflight for the inverse-row sums and the two final facet products. -/
def FacetFits (cert : anchors.AnchorCertificate) (targets : Row) (squared : Fraction) : Prop :=
  ∀ j : Usize, j.val < width cert →
    ∃ mass norm, anchors.facet_mass_and_norm targets cert j = ok (.Ok (mass, norm)) ∧
      MulFits mass.magnitude mass.magnitude ∧ MulFits squared norm

/-- Native facet comparisons complete from the mathematical margin and the
arithmetic footprint of their data and products. -/
theorem check_facets_complete {cert : anchors.AnchorCertificate} {gamma squared : Fraction}
    (shape : AnchorShape cert) (gammaValid : fractionValid gamma) (squaredValid : fractionValid squared)
    {targets : Row} (targetRun : anchors.euler_targets gamma cert = ok (.Ok targets))
    (fits : FacetFits cert targets squared)
    (positive : ∀ k, 0 < (decoded cert).fittedMass (target gamma cert) k)
    (margin : ∀ k, fractionValue squared *
      (∑ i : Fin (degreeCount cert), (decoded cert).inverse k i.succ ^ 2) ≤
        ((decoded cert).fittedMass (target gamma cert) k) ^ 2) :
    anchors.check_facets gamma squared cert = ok (.Ok ()) := by
  obtain ⟨w, widthRun, wEq⟩ := anchor_width_run shape
  let body := anchors.check_fitted_facets_loop.body targets squared cert.degrees cert.nodes
    cert.mix cert.fitted cert.inverse cert.radius cert.precision cert.taylor_order w
  simp only [anchors.check_facets, targetRun, bind_tc_ok, anchors.check_fitted_facets, widthRun,
    anchors.check_fitted_facets_loop]
  change loop body 0#usize = ok (.Ok ())
  apply accept_scan w body
  · intro j inside
    have row : j.val < width cert := wEq ▸ inside
    obtain ⟨mass, norm, rowRun, massFits, normFits⟩ := fits j row
    obtain ⟨massValid, normValid, massEq, normEq⟩ := fitted_facet_data_spec gammaValid row targetRun rowRun
    have massPos : 0 < signedValue mass := massEq ▸ positive ⟨j.val, row⟩
    have sign : SignedFraction.is_positive mass = ok true := by
      have total : ∃ b, SignedFraction.is_positive mass = ok b := by
        cases h : mass.negative
        · refine ⟨decide (¬ decide (mass.magnitude.numerator = 0#u128) = true), ?_⟩
          simp only [SignedFraction.is_positive, h, Bool.false_eq_true, if_false, Fraction.is_zero, bind_tc_ok]
        · exact ⟨false, by simp [SignedFraction.is_positive, h]⟩
      obtain ⟨b, ran⟩ := total
      rwa [(signed_is_positive_spec massValid ran).mpr massPos] at ran
    have absRun : SignedFraction.abs mass = ok mass.magnitude := rfl
    obtain ⟨absValid, absEq⟩ := signed_abs_spec massValid absRun
    obtain ⟨a, aRun⟩ := (mul_success_iff absValid absValid).mpr massFits
    obtain ⟨b, bRun⟩ := (mul_success_iff squaredValid normValid).mpr normFits
    obtain ⟨va, ea⟩ := mul_spec absValid absValid aRun
    obtain ⟨vb, eb⟩ := mul_spec squaredValid normValid bRun
    have cmp : Fraction.le b a = ok true := by
      apply le_returns_true vb va
      rw [ea, eb, absEq, ← pow_two, sq_abs, normEq, massEq]
      exact margin ⟨j.val, row⟩
    obtain ⟨k, advance, kEq⟩ := next_slot inside
    have step : j < w := (UScalar.lt_equiv _ _).mpr inside
    refine ⟨k, kEq, ?_⟩
    simp only [body, anchors.check_fitted_facets_loop.body, if_pos step, rowRun, bind_tc_ok]
    change (SignedFraction.is_positive mass >>= _) = _
    simp only [sign, bind_tc_ok, if_true, absRun, aRun, bRun, cmp, advance]
  · intro j outside
    have past : ¬ j < w := fun h => (not_lt_of_ge outside) ((UScalar.lt_equiv _ _).mp h)
    simp [body, anchors.check_fitted_facets_loop.body, past]

private def quarter : Fraction := ⟨1#u128, 4#u128⟩

/-- Representability of the mandatory tolerance square after dividing by four. -/
def DisplacementToleranceFits (sq : Fraction) : Prop := MulFits sq quarter

/-- Only the denominator can overflow in the division by four. Cancel its
common factor with the numerator before bounding the native product. -/
theorem displacement_tolerance_fits_iff (sq : Fraction) :
    DisplacementToleranceFits sq ↔
      sq.denominator.val * (4 / Nat.gcd sq.numerator.val 4) ≤ U128.max := by
  change (_ ∧ _) ↔ _
  have num : sq.numerator.val / Nat.gcd sq.numerator.val 4 ≤ U128.max :=
    (Nat.div_le_self ..).trans (by simpa only [U128.max_eq] using U128.le_max sq.numerator)
  simp [quarter, num]

/-- A radius of one dyadic grid unit fits the mandatory tolerance exactly
through exponent 62, independently of the power precision. -/
theorem dyadic_unit_radius_tolerance_fits_iff {sq : Fraction} {p : ℕ}
    (numerator : sq.numerator.val = 1) (denominator : sq.denominator.val = 2 ^ (2 * p)) :
    DisplacementToleranceFits sq ↔ p ≤ 62 := by
  rw [displacement_tolerance_fits_iff, numerator, denominator, Nat.gcd_one_left, Nat.div_one]
  rw [show 2 ^ (2 * p) * 4 = 2 ^ (2 * p + 2) by rw [Nat.pow_add], U128.max_eq]
  constructor
  · intro h
    by_contra! wide
    have large : 128 ≤ 2 * p + 2 := by omega
    have tooWide := (Nat.pow_le_pow_right (by decide : 0 < 2) large).trans h
    omega
  · intro narrow
    have small : 2 * p + 2 ≤ 126 := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (by decide)

private theorem quarter_available {sq : Fraction} (valid : fractionValid sq) (fits : DisplacementToleranceFits sq) :
    ∃ tol, Fraction.div sq ⟨4#u128, 1#u128⟩ = ok (some tol) ∧
      fractionValid tol ∧ fractionValue tol = fractionValue sq / 4 := by
  have qValid : fractionValid quarter := by simp [quarter, fractionValid]
  obtain ⟨tol, ran⟩ := (mul_success_iff valid qValid).mpr fits
  obtain ⟨ht, eq⟩ := mul_spec valid qValid ran
  refine ⟨tol, ?_, ht, ?_⟩
  · have nonzero : Fraction.is_zero ⟨4#u128, 1#u128⟩ = ok false := rfl
    simpa only [Fraction.div, nonzero, quarter, Bool.false_eq_true, if_false, bind_tc_ok] using ran
  · simpa [quarter, fractionValue, div_eq_mul_inv] using eq

/-- The final displacement comparison uses the directed error totals, including
the interval width, and reserves a representable radius-square quarter. -/
theorem check_displacements_complete {cert : anchors.AnchorCertificate} {sq : Fraction}
    (shape : AnchorShape cert) (valid : fractionValid sq) (quarterFits : DisplacementToleranceFits sq)
    {errors : Row} (totalsRun : anchors.displacement_totals cert = ok (.Ok errors))
    (budget : ∀ j : Fin (width cert), ∀ e, errors.val[j.val]? = some e →
      fractionValid e ∧ fractionValue e ≤ fractionValue sq / 4) :
    anchors.check_displacements sq cert = ok (.Ok ()) := by
  obtain ⟨tol, quarterRun, tolValid, tolValue⟩ := quarter_available valid quarterFits
  obtain ⟨w, widthRun, wEq⟩ := anchor_width_run shape
  let body := anchors.check_displacement_totals_loop.body tol errors w
  have four : Fraction.whole 4#u128 = ok ⟨4#u128, 1#u128⟩ := rfl
  simp only [anchors.check_displacements, four, quarterRun, totalsRun, bind_tc_ok,
    anchors.check_displacement_totals, widthRun, anchors.check_displacement_totals_loop]
  change loop body 0#usize = ok (.Ok ())
  apply accept_scan w body
  · intro j inside
    have row : j.val < width cert := wEq ▸ inside
    have cap := shape.moments_bound
    have arrayInside : j.val < errors.length := by
      rw [Std.Array.length, errors.property]
      change j.val < 33
      change j.val < cert.degrees.val.length + 1 at row
      omega
    obtain ⟨e, entry, _⟩ := spec_imp_exists (Std.Array.index_usize_spec errors j arrayInside)
    obtain ⟨he, order⟩ := budget ⟨j.val, row⟩ e (array_read entry)
    have cmp : Fraction.le e tol = ok true := le_returns_true he tolValid (tolValue ▸ order)
    obtain ⟨k, advance, kEq⟩ := next_slot inside
    have step : j < w := (UScalar.lt_equiv _ _).mpr inside
    refine ⟨k, kEq, ?_⟩
    simp [body, anchors.check_displacement_totals_loop.body, step, entry, cmp, advance]
  · intro j outside
    have past : ¬ j < w := fun h => (not_lt_of_ge outside) ((UScalar.lt_equiv _ _).mp h)
    simp [body, anchors.check_displacement_totals_loop.body, past]

/-- Arithmetic results used by the native profile's final comparisons.
The three prefix evaluations use the extracted Rust order. -/
structure ReplayArithmetic (gamma : Fraction) (cert : anchors.AnchorCertificate) where
  radius : Fraction
  squared : Fraction
  targets : Row
  errors : Row
  radius_read : Fraction.new cert.radius = ok (some radius)
  squared_run : Fraction.mul radius radius = ok (some squared)
  target_run : anchors.euler_targets gamma cert = ok (.Ok targets)
  facet_fits : FacetFits cert targets squared
  tolerance_fits : DisplacementToleranceFits squared
  totals_run : anchors.displacement_totals cert = ok (.Ok errors)

/-- The two fitted margins and the independently accumulated directed errors. -/
structure ReplayMargins {gamma : Fraction} {cert : anchors.AnchorCertificate}
    (data : ReplayArithmetic gamma cert) : Prop where
  positive_radius : 0 < ratioValue cert.radius
  positive_mass : ∀ k, 0 < (decoded cert).fittedMass (target gamma cert) k
  facet : ∀ k, ratioValue cert.radius ^ 2 *
    (∑ i : Fin (degreeCount cert), (decoded cert).inverse k i.succ ^ 2) ≤
      ((decoded cert).fittedMass (target gamma cert) k) ^ 2
  displacement : ∀ j : Fin (width cert), ∀ e, data.errors.val[j.val]? = some e →
    fractionValid e ∧ fractionValue e ≤ ratioValue cert.radius ^ 2 / 4

/-- The true mixed column associated with a packed anchor. -/
noncomputable def trueColumn (cert : anchors.AnchorCertificate) (k : Fin (width cert)) :
    EuclideanSpace ℝ (Fin (degreeCount cert)) :=
  WithLp.toLp 2 fun i => ((∑ j, (decoded cert).mix j k * node cert j ^ degree cert i : ℚ) : ℝ)

/-- A raw ball, a fitted-column error reserve, and a directed displacement
budget suffice for the native margin tests. -/
theorem ReplayMargins.of_near_true_ball {gamma : Fraction} {cert : anchors.AnchorCertificate}
    {data : ReplayArithmetic gamma cert}
    (shape : AnchorShape cert) (inverseRun : anchors.check_inverse cert = ok (.Ok ()))
    (radiusPos : 0 < ratioValue cert.radius)
    {η ε : ℝ} (hη : 0 < η) {trueColumn : Fin (width cert) → EuclideanSpace ℝ (Fin (degreeCount cert))}
    (ball : Metric.closedBall (WithLp.toLp 2 fun i => (target gamma cert i : ℝ)) η ⊆
      convexHull ℝ (Set.range trueColumn))
    (near : ∀ k, ‖trueColumn k - (decoded cert).fittedColumn k‖ ≤ ε)
    (reserve : (ratioValue cert.radius : ℝ) + ε ≤ η)
    (displacement : ∀ j : Fin (width cert), ∀ e, data.errors.val[j.val]? = some e →
      fractionValid e ∧ fractionValue e ≤ ratioValue cert.radius ^ 2 / 4) : ReplayMargins data := by
  obtain ⟨first, inverse⟩ := check_inverse_spec inverseRun
  obtain ⟨pos, facets⟩ := (decoded cert).facet_bounds_of_near_true_ball
    shape.moments_pos first inverse radiusPos hη ball near reserve
  exact ⟨radiusPos, pos, facets, displacement⟩

/-- A true ball of radius at least three halves of the submitted radius
supplies the facet margins once the native directed error totals fit the
half-radius test. -/
theorem ReplayMargins.of_true_ball {gamma : Fraction} {cert : anchors.AnchorCertificate}
    {data : ReplayArithmetic gamma cert}
    (shape : AnchorShape cert) (inverseRun : anchors.check_inverse cert = ok (.Ok ()))
    (radiusPos : 0 < ratioValue cert.radius)
    {η : ℝ} (hη : 0 < η) (reserve : (ratioValue cert.radius : ℝ) + (ratioValue cert.radius : ℝ) / 2 ≤ η)
    (ball : Metric.closedBall (WithLp.toLp 2 fun i => (target gamma cert i : ℝ)) η ⊆
      convexHull ℝ (Set.range (trueColumn cert)))
    (displacement : ∀ j : Fin (width cert), ∀ e, data.errors.val[j.val]? = some e →
      fractionValid e ∧ fractionValue e ≤ ratioValue cert.radius ^ 2 / 4) : ReplayMargins data := by
  obtain ⟨radiusValid, radiusValue⟩ := new_spec data.radius_read
  obtain ⟨sqValid, sqValue⟩ := mul_spec radiusValid radiusValid data.squared_run
  have square : fractionValue data.squared = ratioValue cert.radius ^ 2 := by
    rw [sqValue, radiusValue, pow_two]
  have ran := check_displacements_complete shape sqValid data.tolerance_fits data.totals_run
    (by rw [square]; exact displacement)
  have exactErrors := check_displacements_spec sqValid ran
  have rReal : 0 < (ratioValue cert.radius : ℝ) := by exact_mod_cast radiusPos
  have near (k : Fin (width cert)) :
      ‖trueColumn cert k - (decoded cert).fittedColumn k‖ ≤ (ratioValue cert.radius : ℝ) / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have hs : (∑ i : Fin (degreeCount cert),
        (((decoded cert).fitted i.succ k : ℝ) -
          ((∑ j, (decoded cert).mix j k * node cert j ^ degree cert i : ℚ) : ℝ)) ^ 2) ≤
        (ratioValue cert.radius : ℝ) ^ 2 / 4 := by
      exact_mod_cast (square ▸ exactErrors k)
    have flip :
        (∑ i : Fin (degreeCount cert),
          (trueColumn cert k - (decoded cert).fittedColumn k) i ^ 2) =
        ∑ i : Fin (degreeCount cert),
          (((decoded cert).fitted i.succ k : ℝ) -
            ((∑ j, (decoded cert).mix j k * node cert j ^ degree cert i : ℚ) : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [PiLp.sub_apply, trueColumn, Max.BackwardEulerMomentAnchors.Certificate.fittedColumn]
      ring
    rw [flip, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hs
  exact of_near_true_ball shape inverseRun radiusPos hη ball near reserve displacement

/-- The directed power endpoints at the submitted words. -/
structure DirectedEnclosures (cert : anchors.AnchorCertificate) where
  nodes : Fin (nodeCount cert) → Fraction
  lo : Fin (degreeCount cert) → Fin (nodeCount cert) → Fraction
  hi : Fin (degreeCount cert) → Fin (nodeCount cert) → Fraction
  node_reads : ∀ j, ∃ r, cert.nodes.val[j.val]? = some r ∧ Fraction.new r = ok (some (nodes j))
  powers : ∀ i j, power_bounds (nodes j) cert.degrees.val[i.val] cert.precision =
    ok (some (lo i j, hi i j))

noncomputable def DirectedEnclosures.columnError {cert : anchors.AnchorCertificate}
    (bounds : DirectedEnclosures cert) (k : Fin (width cert)) : ℚ :=
  ∑ i : Fin (degreeCount cert), (endpointError ((decoded cert).fitted i.succ k)
    (weightedEndpoint (fun j => (decoded cert).mix j k) (bounds.lo i))
    (weightedEndpoint (fun j => (decoded cert).mix j k) (bounds.hi i))) ^ 2

/-- A fitted coordinate lies at one endpoint of the corresponding mixed interval. -/
def DirectedEnclosures.EndpointFit {cert : anchors.AnchorCertificate}
    (bounds : DirectedEnclosures cert) : Prop :=
  ∀ (k : Fin (width cert)) (i : Fin (degreeCount cert)),
    (decoded cert).fitted i.succ k = weightedEndpoint (fun j => (decoded cert).mix j k) (bounds.lo i) ∨
    (decoded cert).fitted i.succ k = weightedEndpoint (fun j => (decoded cert).mix j k) (bounds.hi i)

private theorem DirectedEnclosures.column_error_le {cert : anchors.AnchorCertificate}
    (bounds : DirectedEnclosures cert)
    (unit : ∀ j, (bounds.nodes j).numerator.val ≤ (bounds.nodes j).denominator.val)
    (fit : bounds.EndpointFit)
    (prec : cert.precision.val ≤ 63) (mixRun : anchors.check_mixing cert = ok (.Ok ()))
    (headroom : 4 * ∑ i : Fin (degreeCount cert), (((2 * cert.degrees.val[i.val].val - 1 : ℕ) : ℚ) ^ 2) ≤
      (ratioValue cert.radius * (2 : ℚ) ^ cert.precision.val) ^ 2) (k : Fin (width cert)) :
    bounds.columnError k ≤ ratioValue cert.radius ^ 2 / 4 := by
  have valid j := (new_spec (bounds.node_reads j).choose_spec.2).1
  obtain ⟨nonneg, normalized, _⟩ := check_mixing_spec mixRun
  letI : Nonempty (Fin (width cert)) := ⟨k⟩
  have maxError := max_column_error_le valid unit prec bounds.powers
    (fun k j => (decoded cert).mix j k) (fun k j => nonneg j k) normalized
    (fun k i => (decoded cert).fitted i.succ k) fit
  have budget := (half_radius_iff cert.precision.val
    (fun i : Fin (degreeCount cert) => cert.degrees.val[i.val].val) (ratioValue cert.radius)).2 headroom
  apply le_trans _ (maxError.trans budget)
  exact Finset.le_sup' (f := bounds.columnError) (Finset.mem_univ k)

/-- An exact directed error bound supplies the displacement margin once the
native accumulation's intermediate arithmetic succeeds. -/
theorem DirectedEnclosures.displacement_margin {gamma : Fraction} {cert : anchors.AnchorCertificate}
    {data : ReplayArithmetic gamma cert} (bounds : DirectedEnclosures cert)
    (budget : ∀ k, bounds.columnError k ≤ ratioValue cert.radius ^ 2 / 4) :
    ∀ k : Fin (width cert), ∀ e, data.errors.val[k.val]? = some e →
      fractionValid e ∧ fractionValue e ≤ ratioValue cert.radius ^ 2 / 4 := by
  intro k e slot
  obtain ⟨valid, eq⟩ := displacement_totals_value bounds.node_reads bounds.powers data.totals_run k slot
  exact ⟨valid, eq ▸ budget k⟩

/-- The width comparison, the raw ball, and feasible native arithmetic supply
all margins required by `verify_anchors_complete_in_profile`. -/
theorem ReplayMargins.of_true_ball_width {gamma : Fraction} {cert : anchors.AnchorCertificate}
    {data : ReplayArithmetic gamma cert}
    (shape : AnchorShape cert) (mixRun : anchors.check_mixing cert = ok (.Ok ()))
    (inverseRun : anchors.check_inverse cert = ok (.Ok ()))
    (radiusPos : 0 < ratioValue cert.radius)
    {η : ℝ} (hη : 0 < η) (reserve : (ratioValue cert.radius : ℝ) + (ratioValue cert.radius : ℝ) / 2 ≤ η)
    (ball : Metric.closedBall (WithLp.toLp 2 fun i => (target gamma cert i : ℝ)) η ⊆
      convexHull ℝ (Set.range (trueColumn cert)))
    (bounds : DirectedEnclosures cert)
    (unit : ∀ j, (bounds.nodes j).numerator.val ≤ (bounds.nodes j).denominator.val)
    (fit : bounds.EndpointFit)
    (headroom : 4 * ∑ i : Fin (degreeCount cert), (((2 * cert.degrees.val[i.val].val - 1 : ℕ) : ℚ) ^ 2) ≤
      (ratioValue cert.radius * (2 : ℚ) ^ cert.precision.val) ^ 2) : ReplayMargins data := by
  have prec : cert.precision.val ≤ 63 := by
    simpa [UScalar.le_equiv, MAX_ANCHOR_PRECISION] using shape.precision_bound
  exact of_true_ball shape inverseRun radiusPos hη reserve ball
    (bounds.displacement_margin (bounds.column_error_le unit fit prec mixRun headroom))

/-- A zero-width input interval can still overflow when multiplied by a mixing weight. -/
theorem exact_endpoint_mix_overflow :
    let endpoint : Fraction := ⟨1#u128, 4#u128⟩
    let weight : Fraction := ⟨1#u128, 85070591730234615865843651857942052866#u128⟩
    endpointError (fractionValue endpoint) (fractionValue endpoint) (fractionValue endpoint) = 0 ∧
      ¬ ∃ out, Fraction.mul weight endpoint = ok (some out) := by
  intro endpoint weight
  have vw : fractionValid weight := by unfold fractionValid; decide +kernel
  have ve : fractionValid endpoint := by unfold fractionValid; decide +kernel
  refine ⟨by simp [endpointError], fun ran => ?_⟩
  have overflow : ¬ MulFits weight endpoint := by
    unfold MulFits
    rw [U128.max_eq]
    decide +kernel
  exact overflow ((mul_success_iff vw ve).mp ran)

private theorem is_zero_false {x : Fraction} (pos : 0 < fractionValue x) :
    Fraction.is_zero x = ok false := by
  have nonzero : x.numerator ≠ 0#u128 := by
    intro h
    simp [fractionValue, h] at pos
  simp [Fraction.is_zero, nonzero]

/-- The squared comparisons complete from their arithmetic footprints and margins. -/
theorem squared_anchor_checks_complete {gamma : Fraction} {cert : anchors.AnchorCertificate}
    (gammaValid : fractionValid gamma) (shape : AnchorShape cert)
    (data : ReplayArithmetic gamma cert) (margins : ReplayMargins data) :
    anchors.check_facets gamma data.squared cert = ok (.Ok ()) ∧
      anchors.check_displacements data.squared cert = ok (.Ok ()) := by
  obtain ⟨radiusValid, radiusValue⟩ := new_spec data.radius_read
  obtain ⟨squaredValid, squaredEq⟩ := mul_spec radiusValid radiusValid data.squared_run
  have squareValue : fractionValue data.squared = ratioValue cert.radius ^ 2 := by
    rw [squaredEq, radiusValue, pow_two]
  have facets := check_facets_complete shape gammaValid squaredValid data.target_run data.facet_fits
    margins.positive_mass (by rw [squareValue]; exact margins.facet)
  have displacements := check_displacements_complete shape squaredValid data.tolerance_fits
    data.totals_run (by rw [squareValue]; exact margins.displacement)
  exact ⟨facets, displacements⟩

private theorem support_and_mixing_complete {span : Fraction} {cert : anchors.AnchorCertificate}
    (support : anchors.check_support span cert = ok (.Ok ()))
    (mix : anchors.check_mixing cert = ok (.Ok ())) :
    anchors.check_anchor_support_and_mixing span cert = ok (.Ok ()) := by
  simp only [anchors.check_anchor_support_and_mixing, support, mix, bind_tc_ok]

/-- The common guards and successful exact checks suffice when replay reaches
the square-free route. -/
theorem check_anchors_complete_of_exact_fit {gamma span radius : Fraction}
    {cert : anchors.AnchorCertificate}
    (gammaPos : 0 < fractionValue gamma) (spanPos : 0 < fractionValue span)
    (radiusRun : Fraction.new cert.radius = ok (some radius)) (radiusPos : 0 < fractionValue radius)
    (shape : anchors.check_anchor_shape cert = ok (.Ok ()))
    (support : anchors.check_support span cert = ok (.Ok ()))
    (mix : anchors.check_mixing cert = ok (.Ok ()))
    (inverse : anchors.check_inverse cert = ok (.Ok ()))
    (route : anchors.radius_square_fits radius = ok false ∨
      anchors.radius_square_fits radius = ok true ∧
        ∃ error, anchors.check_squared_geometry gamma radius cert = ok (.Err error))
    (fit : anchors.check_zero_error cert = ok (.Ok ()))
    (mass : anchors.check_fitted_masses gamma cert = ok (.Ok ())) :
    anchors.check_anchors gamma span cert = ok (.Ok ()) := by
  have geometry : anchors.check_geometry_probe gamma radius cert = ok true := by
    simp only [anchors.check_geometry_probe, fit, mass, bind_tc_ok]
  simp only [anchors.check_anchors, shape, is_zero_false gammaPos, is_zero_false spanPos,
    radiusRun, is_zero_false radiusPos, support_and_mixing_complete support mix,
    bind_tc_ok, Bool.false_eq_true, if_false]
  rcases route with preflight | ⟨preflight, error, refusal⟩
  · simp [preflight, inverse, geometry]
  · simp [preflight, inverse, refusal, geometry]

/-- The original squared arithmetic footprints and margins suffice for native replay. -/
theorem check_anchors_complete {gamma span : Fraction} {cert : anchors.AnchorCertificate}
    (gammaValid : fractionValid gamma) (gammaPos : 0 < fractionValue gamma) (spanPos : 0 < fractionValue span)
    (shapeRun : anchors.check_anchor_shape cert = ok (.Ok ()))
    (supportRun : anchors.check_support span cert = ok (.Ok ()))
    (mixRun : anchors.check_mixing cert = ok (.Ok ()))
    (inverseRun : anchors.check_inverse cert = ok (.Ok ()))
    (data : ReplayArithmetic gamma cert) (margins : ReplayMargins data) :
    anchors.check_anchors gamma span cert = ok (.Ok ()) := by
  have radiusPos : 0 < fractionValue data.radius := (new_spec data.radius_read).2 ▸ margins.positive_radius
  have shape := check_anchor_shape_spec shapeRun
  obtain ⟨facets, displacements⟩ := squared_anchor_checks_complete gammaValid shape data margins
  have preflight := radius_square_preflight_of_success data.radius_read data.squared_run
  have squared : anchors.check_squared_geometry gamma data.radius cert = ok (.Ok ()) := by
    simp only [anchors.check_squared_geometry, data.squared_run, facets, displacements, bind_tc_ok]
  simp [anchors.check_anchors, shapeRun, is_zero_false gammaPos, is_zero_false spanPos,
    data.radius_read, is_zero_false radiusPos, support_and_mixing_complete supportRun mixRun,
    preflight, inverseRun, squared]

/-- A candidate in the current native profile succeeds once its support
bounds and fitted margins hold and its checked arithmetic fits. -/
theorem check_anchors_complete_in_profile {gamma span lower : Fraction} {cert : anchors.AnchorCertificate}
    (gammaValid : fractionValid gamma) (gammaPos : 0 < fractionValue gamma)
    (spanValid : fractionValid span) (spanPos : 0 < fractionValue span)
    (shape : AnchorShape cert)
    (taylorRun : taylor_lower span cert.taylor_order = ok (some lower))
    (support : SupportFits cert.nodes lower)
    (mixRun : anchors.check_mixing cert = ok (.Ok ()))
    (inverseRun : anchors.check_inverse cert = ok (.Ok ()))
    (data : ReplayArithmetic gamma cert) (margins : ReplayMargins data) :
    anchors.check_anchors gamma span cert = ok (.Ok ()) :=
  check_anchors_complete gammaValid gammaPos spanPos (check_anchor_shape_complete shape)
    (check_support_success spanValid taylorRun support) mixRun inverseRun data margins

/-- The public entry point accepts a profile-complete candidate at the scales
produced by the checked frame and retains the submitted request. -/
theorem verify_anchors_complete_in_profile
    {word : MaxBackwardEulerWordSource.euler_word.Word}
    {admitted : MaxBackwardEulerWordSource.euler_word.Admitted} {index : Usize}
    {deadline : Ratio} {frame : SpectralFrame} {scales : Scales} {lower : Fraction}
    {cert : anchors.AnchorCertificate}
    (wordRun : MaxBackwardEulerWordSource.euler_word.verify word = ok (.Ok admitted))
    (shape : AnchorShape cert)
    (window : check_window ⟨windowAdmitted admitted, index, deadline, frame.spacing⟩ frame = ok (.Ok scales))
    (cover : grouped_cover frame.degrees cert.degrees = ok (.Ok ()))
    (taylorRun : taylor_lower scales.span cert.taylor_order = ok (some lower))
    (support : SupportFits cert.nodes lower)
    (mixRun : anchors.check_mixing cert = ok (.Ok ()))
    (inverseRun : anchors.check_inverse cert = ok (.Ok ()))
    (data : ReplayArithmetic scales.gamma cert) (margins : ReplayMargins data) :
    verify_anchors (windowAdmitted admitted) index deadline frame cert =
      ok (.Ok ⟨⟨windowAdmitted admitted, index, deadline, frame.spacing⟩, cert⟩) := by
  obtain ⟨_, _, checked⟩ := checkedWindow_of_check wordRun window
  have gammaPos : 0 < fractionValue scales.gamma := by
    exact_mod_cast (checked.gamma_eq ▸ mul_pos checked.duration_pos checked.spacing_pos :
      0 < (fractionValue scales.gamma : ℝ))
  have spanPos : 0 < fractionValue scales.span := by
    exact_mod_cast (checked.span_eq ▸ mul_pos checked.deadline_pos checked.spacing_pos :
      0 < (fractionValue scales.span : ℝ))
  have anchorsRun := check_anchors_complete_in_profile checked.gamma_valid gammaPos checked.span_valid
    spanPos shape taylorRun support mixRun inverseRun data margins
  simp [verify_anchors, check_anchor_shape_complete shape, window, cover, anchorsRun]

/-- info: 'Max.BackwardEulerAnchorProfileCompleteness.verify_anchors_complete_in_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_anchors_complete_in_profile

end Max.BackwardEulerAnchorProfileCompleteness
