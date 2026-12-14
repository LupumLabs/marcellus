import Max.Generated.PlanarWhitneyRemeshSource
import Max.Whitney.EllipsoidCurlVerifiedChecks
import Max.Remeshing.RemeshingWriteHaloJoint

/-! Scalar refinement for the native planar Whitney write halo. -/

namespace Max.PlanarWhitneyRemesh

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxPlanarWhitneyRemeshSource.whitney_remesh.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic EllipsoidCurlVerifiedChecks

set_option autoImplicit false

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

private theorem zero_valid : Valid Rational.ZERO := by norm_num [Valid, Rational.ZERO]

private theorem zero_value : value Rational.ZERO = 0 := by norm_num [value, Rational.ZERO]

private theorem same_self (x : Rational) : x.same x = ok true := by simp [Rational.same]

/-- At or beyond release, the row is writable. An earlier radius requires both exact zero words. -/
theorem row_allowed_iff (radius release : Usize) (left right : Rational) :
    row_allowed radius release left right = ok true ↔
      release.val ≤ radius.val ∨ left = Rational.ZERO ∧ right = Rational.ZERO := by
  by_cases released : release.val ≤ radius.val
  · simp [row_allowed, UScalar.le_equiv, released]
  · constructor
    · intro run
      simp only [row_allowed, UScalar.le_equiv, released, if_false] at run
      obtain ⟨b, leftRun, rest⟩ := bind_success run
      cases b with
      | false => simp at rest
      | true => exact Or.inr ⟨same_word_sound leftRun, same_word_sound rest⟩
    · rintro (h | ⟨rfl, rfl⟩)
      · exact (released h).elim
      · simp [row_allowed, UScalar.le_equiv, released, same_self]

/-- A row accepted before release leaves every detail input's base value unchanged. -/
theorem unreleased_row_copies {radius release : Usize} {left right : Rational}
    (unreleased : radius.val < release.val)
    (run : row_allowed radius release left right = ok true) (x y : ℚ) :
    value left * x + value right * y = 0 := by
  obtain ⟨rfl, rfl⟩ := ((row_allowed_iff radius release left right).mp run).resolve_left
    (not_le_of_gt unreleased)
  simp [zero_value]

/-- A successful write evaluates the original row and its two detail corrections. -/
theorem apply_row_sound {base left right leftDetail rightDetail out : Rational}
    (baseValid : Valid base)
    (run : apply_row base left right leftDetail rightDetail = ok (some out)) :
    Valid out ∧ value out = value base + value left * value leftDetail +
      value right * value rightDetail := by
  unfold apply_row at run
  obtain ⟨_ | leftTerm, leftRun, rest⟩ := bind_success run
  · cases rest
  obtain ⟨_ | partialResult, partialRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | rightTerm, rightRun, tail⟩ := bind_success rest
  · cases tail
  obtain ⟨leftValid, leftValue⟩ := mul_sound leftRun
  obtain ⟨partialValid, partialValue⟩ := add_sound baseValid leftValid partialRun
  obtain ⟨rightValid, rightValue⟩ := mul_sound rightRun
  obtain ⟨outValid, outValue⟩ := add_sound partialValid rightValid tail
  exact ⟨outValid, by rw [outValue, partialValue, leftValue, rightValue]⟩

private theorem at_most_decides {x y : Rational} {b : Bool} (hx : Valid x) (hy : Valid y)
    (run : x.at_most y = ok (some b)) : b = true ↔ value x ≤ value y := by
  unfold Rational.at_most at run
  obtain ⟨_ | order, compared, final⟩ := bind_success run
  · cases final
  have cmp := compare_sound hx hy compared
  cases order with
  | lt =>
    cases final
    simp [le_of_lt cmp]
  | eq =>
    cases final
    simp [le_of_eq cmp]
  | gt =>
    cases final
    simp [not_le_of_gt cmp]

/-- Every returned Boolean decides the exact principal-minor inequalities. -/
theorem slack_psd_decides {left cross right : Rational} {b : Bool}
    (leftValid : Valid left) (rightValid : Valid right)
    (run : slack_psd left cross right = ok (some b)) :
    b = true ↔ 0 ≤ value left ∧ 0 ≤ value right ∧ value cross ^ 2 ≤ value left * value right := by
  unfold slack_psd at run
  obtain ⟨_ | leftNonneg, leftRun, rest⟩ := bind_success run
  · cases rest
  have leftOrder : leftNonneg = true ↔ 0 ≤ value left := by
    simpa only [zero_value] using at_most_decides zero_valid leftValid leftRun
  cases leftNonneg with
  | false =>
    simp at rest
    subst b
    simp_all
  | true =>
    simp only [if_true] at rest
    obtain ⟨_ | rightNonneg, rightRun, rest⟩ := bind_success rest
    · cases rest
    have rightOrder : rightNonneg = true ↔ 0 ≤ value right := by
      simpa only [zero_value] using at_most_decides zero_valid rightValid rightRun
    cases rightNonneg with
    | false =>
      simp at rest
      subst b
      simp_all
    | true =>
      simp only [if_true] at rest
      obtain ⟨_ | crossSquare, squareRun, rest⟩ := bind_success rest
      · cases rest
      obtain ⟨_ | diagonalProduct, productRun, final⟩ := bind_success rest
      · cases final
      obtain ⟨squareValid, squareValue⟩ := mul_sound squareRun
      obtain ⟨productValid, productValue⟩ := mul_sound productRun
      simpa only [squareValue, productValue, ← pow_two, leftOrder.mp rfl,
        rightOrder.mp rfl, true_and] using at_most_decides squareValid productValid final

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The principal minors characterize every quadratic evaluation, including a zero pivot. -/
theorem principal_minors_iff (a b c : K) :
    (0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c) ↔
      ∀ x y : K, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  constructor
  · rintro ⟨ha, hc, det⟩ x y
    by_cases zero : a = 0
    · have square : b ^ 2 ≤ 0 := by simpa [zero] using det
      have cross : b = 0 := sq_eq_zero_iff.mp (square.antisymm (sq_nonneg b))
      simpa [zero, cross] using mul_nonneg hc (sq_nonneg y)
    · have positive : 0 < a := ha.lt_of_ne (Ne.symm zero)
      apply nonneg_of_mul_nonneg_right _ positive
      calc
        0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr det) (sq_nonneg _))
        _ = a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by ring
  · intro nonnegative
    have ha : 0 ≤ a := by simpa using nonnegative 1 0
    have hc : 0 ≤ c := by simpa using nonnegative 0 1
    refine ⟨ha, hc, ?_⟩
    by_cases zero : a = 0
    · by_cases cross : b = 0
      · simp [zero, cross]
      · have eval := nonnegative (-(c + 1) / (2 * b)) 1
        have term : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
          field_simp [cross]
        simp only [zero, zero_mul, mul_one, one_pow, zero_add, term] at eval
        linarith
    · have positive : 0 < a := ha.lt_of_ne (Ne.symm zero)
      have eval := nonnegative (-b) a
      have term : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 =
          a * (a * c - b ^ 2) := by ring
      rw [term] at eval
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right eval positive)

/-- The captured check decides nonnegativity for every rational detail vector. -/
theorem slack_psd_decides_quadratic {left cross right : Rational} {b : Bool}
    (leftValid : Valid left) (rightValid : Valid right)
    (run : slack_psd left cross right = ok (some b)) :
    b = true ↔ ∀ x y : ℚ,
      0 ≤ value left * x ^ 2 + 2 * value cross * x * y + value right * y ^ 2 :=
  (slack_psd_decides leftValid rightValid run).trans (principal_minors_iff _ _ _)

open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (productForm)
open RemeshingWriteHalo (NestedMass DetailCoordinates detailSchur)

/-- An accepted verdict certifies a symmetric form with the three checked basis entries. -/
theorem accepted_slack_posSemidef {W : Type*} [AddCommGroup W] [Module K W]
    (basis : Module.Basis (Fin 2) K W) {S : BilinForm K W} (symmetric : S.IsSymm)
    {left cross right : Rational} (leftValid : Valid left) (rightValid : Valid right)
    (run : slack_psd left cross right = ok (some true))
    (leftEntry : S (basis 0) (basis 0) = (value left : K))
    (crossEntry : S (basis 0) (basis 1) = (value cross : K))
    (rightEntry : S (basis 1) (basis 1) = (value right : K)) : S.IsPosSemidef := by
  obtain ⟨leftNonneg, rightNonneg, determinant⟩ := (slack_psd_decides leftValid rightValid run).mp rfl
  have minors : 0 ≤ (value left : K) ∧ 0 ≤ (value right : K) ∧
      (value cross : K) ^ 2 ≤ (value left : K) * (value right : K) :=
    ⟨by exact_mod_cast leftNonneg, by exact_mod_cast rightNonneg, by exact_mod_cast determinant⟩
  have quadratic := (principal_minors_iff _ _ _).mp minors
  refine ⟨symmetric, ⟨fun d => ?_⟩⟩
  let x := basis.repr d 0
  let y := basis.repr d 1
  have coordinates : x • basis 0 + y • basis 1 = d := by
    simpa only [Fin.sum_univ_two] using basis.sum_repr d
  calc
    0 ≤ (value left : K) * x ^ 2 + 2 * (value cross : K) * x * y + (value right : K) * y ^ 2 :=
      quadratic x y
    _ = S (x • basis 0 + y • basis 1) (x • basis 0 + y • basis 1) := by
      simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
        symmetric.eq (basis 1) (basis 0), leftEntry, crossEntry, rightEntry]
      ring
    _ = S d d := by rw [coordinates]

variable {C E W B Bf Y : Type*}
  [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
  [AddCommGroup W] [Module K W] [AddCommGroup B] [Module K B]
  [AddCommGroup Bf] [Module K Bf] [AddCommGroup Y] [Module K Y]
  {Mc : BilinForm K C} {Mf : BilinForm K E} {Nc : BilinForm K B} {Nf : BilinForm K Bf}
  {I : C →ₗ[K] E} {A P : E →ₗ[K] C} {D : W →ₗ[K] E} {F : E →ₗ[K] W}
  {Ib : B →ₗ[K] Bf} {flux : Bf →ₗ[K] B} {curl : C →ₗ[K] B} {fineCurl : E →ₗ[K] Bf}
  {exterior : C →ₗ[K] Y}

/-- Given the assembled slack entries and the original coordinate and mass identities,
the captured verdict supplies the quadratic premise of the physical write-halo theorem. -/
theorem physical_writes_of_checked_slack
    (mass : NestedMass Mc Mf I) (magnetic : NestedMass Nc Nf Ib)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    (fluxAdjoint : IsAdjointPair Nc Nf Ib flux) (stokes : curl.comp A = flux.comp fineCurl)
    (globalCurl : curl.comp (P.comp D) = 0) (T : W →ₗ[K] C)
    (closed : curl.comp T = 0) (copies : exterior.comp T = 0) {ε : K} (budget : 0 ≤ ε)
    (basis : Module.Basis (Fin 2) K W) {left cross right : Rational}
    (leftValid : Valid left) (rightValid : Valid right)
    (run : slack_psd left cross right = ok (some true))
    (entries :
      let S := ε • detailSchur Mf I P D - Mc.comp (T - P.comp D) (T - P.comp D)
      S (basis 0) (basis 0) = (value left : K) ∧ S (basis 0) (basis 1) = (value cross : K) ∧
        S (basis 1) (basis 1) = (value right : K)) :
    let R := A + T.comp F
    R.comp I = LinearMap.id ∧ flux.comp Ib = LinearMap.id ∧
      curl.comp R = flux.comp fineCurl ∧ exterior.comp R = exterior.comp A ∧
      ∀ x b, productForm Mc Nc (R x, flux b) (R x, flux b) ≤
        (1 + ε) * productForm Mf Nf (x, b) (x, b) := by
  obtain ⟨leftEntry, crossEntry, rightEntry⟩ := entries
  let L := T - P.comp D
  have symmetric : (ε • detailSchur Mf I P D - Mc.comp L L).IsSymm := by
    refine ⟨fun d e => ?_⟩
    change ε * detailSchur Mf I P D d e - Mc (L d) (L e) =
      ε * detailSchur Mf I P D e d - Mc (L e) (L d)
    rw [(coordinates.detailSchur_metric mass).symm.eq d e, mass.coarseMetric.symm.eq (L d) (L e)]
  exact RemeshingWriteHaloJoint.physical_writes_certify mass magnetic coordinates adjoint fluxAdjoint
    stokes globalCurl T closed copies budget
    (accepted_slack_posSemidef basis symmetric leftValid rightValid run leftEntry crossEntry rightEntry)

end Max.PlanarWhitneyRemesh

/-- info: 'Max.PlanarWhitneyRemesh.row_allowed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.row_allowed_iff

/-- info: 'Max.PlanarWhitneyRemesh.unreleased_row_copies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.unreleased_row_copies

/-- info: 'Max.PlanarWhitneyRemesh.apply_row_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.apply_row_sound

/-- info: 'Max.PlanarWhitneyRemesh.slack_psd_decides' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.slack_psd_decides

/-- info: 'Max.PlanarWhitneyRemesh.principal_minors_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.principal_minors_iff

/-- info: 'Max.PlanarWhitneyRemesh.slack_psd_decides_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.slack_psd_decides_quadratic

/-- info: 'Max.PlanarWhitneyRemesh.accepted_slack_posSemidef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.accepted_slack_posSemidef

/-- info: 'Max.PlanarWhitneyRemesh.physical_writes_of_checked_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyRemesh.physical_writes_of_checked_slack
