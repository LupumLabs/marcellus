import Navier.CyclicTail.RemoteLoss
import Mathlib.Algebra.QuadraticDiscriminant
import Navier.AccretiveSchurReturn

/-!
# Certifying the curvature of a remote loss

A single trial response gives a Rayleigh witness and a complementary floor.
Only its residual on the ground complement is charged, at the two spatial rates.
-/

namespace Navier.CyclicTail.Sensitivity

open RemoteLoss
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {A P Q V : T →L[ℝ] T} {u w : T} {β d η : ℝ}

/-- The inverse of the worst spatial comparison matrix at budget 0.01. -/
def price (l r : ℝ) : ℝ :=
  ((tau - h / 100) * l ^ 2 + 2 * (f / 100) * l * r + alpha * r ^ 2) /
    (alpha * (tau - h / 100) - (f / 100) ^ 2)

private theorem spatial (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (hη : 0 ≤ η) (hmax : η ≤ 1 / 100) (z : T) (hz : ⟪u, z⟫_ℝ = 0) :
    alpha * ‖P z‖ ^ 2 - 2 * (f / 100) * ‖P z‖ * ‖Q z‖ + (tau - h / 100) * ‖Q z‖ ^ 2 ≤
      ⟪(A + η • V) z, z⟫_ℝ - β * ‖z‖ ^ 2 := by
  have decomp : ⟪V z, z⟫_ℝ = 2 * ⟪V (P z), Q z⟫_ℝ + ⟪V (Q z), Q z⟫_ℝ := by
    conv_lhs => rw [← ref.split z, map_add, inner_add_left, inner_add_right,
      inner_add_right, pert.retained, pert.symmetric (Q z) (P z)]
    ring
  have mono := mul_le_mul_of_nonneg_right hmax
    (show 0 ≤ 2 * f * ‖P z‖ * ‖Q z‖ + h * ‖Q z‖ ^ 2 by unfold f h; positivity)
  rw [add_apply, smul_apply, inner_add_left, real_inner_smul_left, decomp]
  linarith only [ref.spatial z hz, mono,
    mul_le_mul_of_nonneg_left (abs_le.mp (pert.exit z z)).1 hη,
    mul_le_mul_of_nonneg_left (abs_le.mp (pert.high z z)).1 hη]

private theorem pair (ref : Reference A P Q u β) (r z : T) :
    ⟪r, z⟫_ℝ = ⟪P r, P z⟫_ℝ + ⟪Q r, Q z⟫_ℝ := by
  have cross := ref.orthogonal (r + z)
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
    ref.orthogonal, ref.orthogonal, real_inner_comm (Q r) (P z)] at cross
  conv_lhs => rw [← ref.split r, ← ref.split z, inner_add_left, inner_add_right, inner_add_right]
  linarith only [cross]

private theorem residual_bound (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (hη : 0 ≤ η) (hmax : η ≤ 1 / 100) (z : T) (hz : ⟪u, z⟫_ℝ = 0)
    (s : ℝ) (r : T) :
    -(price ‖P r‖ ‖Q r‖ * s ^ 2) ≤
      ⟪(A + η • V) z, z⟫_ℝ - β * ‖z‖ ^ 2 + 2 * s * ⟪r, z⟫_ℝ := by
  have det : 0 < alpha * (tau - h / 100) - (f / 100) ^ 2 := by
    norm_num [alpha, tau, h, f]
  have bound := two_squares (a := alpha) (b := tau - h / 100) (e := f / 100)
    (cL := ‖P r‖) (cH := ‖Q r‖) (K := price ‖P r‖ ‖Q r‖) (by norm_num [alpha])
    det (by rw [price, div_mul_cancel₀ _ det.ne']) ‖P z‖ ‖Q z‖ |s|
  rw [sq_abs] at bound
  have estimate : |⟪r, z⟫_ℝ| ≤ ‖P r‖ * ‖P z‖ + ‖Q r‖ * ‖Q z‖ := by
    rw [pair ref]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _))
  have cross := mul_le_mul_of_nonneg_left estimate (abs_nonneg s)
  rw [← abs_mul] at cross
  linarith only [bound, spatial ref pert hη hmax z hz, (abs_le.mp cross).1]

/-- Energy improvement before normalization at the trial vector u - η w. -/
def gain (A V : T →L[ℝ] T) (u w : T) (β η : ℝ) : ℝ :=
  η ^ 2 * (2 * ⟪V u, w⟫_ℝ - (⟪(A + η • V) w, w⟫_ℝ - β * ‖w‖ ^ 2)) -
    η * ⟪V u, u⟫_ℝ

/-- Any multiple of u can be subtracted before measuring the residual. -/
def residual (A V : T →L[ℝ] T) (u w : T) (β η c : ℝ) : T :=
  V u - ((A + η • V) w - β • w) - c • u

private theorem identity (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (hw : ⟪u, w⟫_ℝ = 0) (η c t : ℝ) (z : T) (hz : ⟪u, z⟫_ℝ = 0) :
    let x := t • u - (η * t) • w + z
    ⟪(A + η • V) x, x⟫_ℝ - β * ‖x‖ ^ 2 =
      -gain A V u w β η * t ^ 2 + (⟪(A + η • V) z, z⟫_ℝ - β * ‖z‖ ^ 2 +
        2 * (η * t) * ⟪residual A V u w β η c, z⟫_ℝ) := by
  dsimp only
  rw [← real_inner_self_eq_norm_sq]
  simp only [gain, residual, add_apply, smul_apply, map_add, map_sub, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ref.symmetric z w, ref.symmetric z u, ref.symmetric w u,
    pert.symmetric z w, pert.symmetric z u, pert.symmetric w u, ref.eigen,
    real_inner_comm u w, real_inner_comm u z, real_inner_comm w z, hw, hz]
  simp only [real_inner_self_eq_norm_sq, ref.unit]
  ring

/-- The same solve supplies the attainable loss and the uniform bound. -/
theorem bracket (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (hη : 0 ≤ η) (hmax : η ≤ 1 / 100) (hw : ⟪u, w⟫_ℝ = 0) (c : ℝ) :
    let r := residual A V u w β η c
    let x := u - η • w
    ‖x‖ ^ 2 = 1 + η ^ 2 * ‖w‖ ^ 2 ∧
    β * ‖x‖ ^ 2 - ⟪(A + η • V) x, x⟫_ℝ = gain A V u w β η ∧
    ∀ y, (β - max 0 (gain A V u w β η + η ^ 2 * price ‖P r‖ ‖Q r‖)) * ‖y‖ ^ 2 ≤
      ⟪(A + η • V) y, y⟫_ℝ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sub_sq_real, ref.unit, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hw]
    ring
  · have test := identity ref pert hw η c 1 0 (inner_zero_right _)
    simp only [one_smul, mul_one, add_zero, one_pow, map_zero, inner_zero_right,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at test
    linarith only [test]
  · intro y
    let t := ⟪u, y⟫_ℝ
    let z := y - (t • u - (η * t) • w)
    have hz : ⟪u, z⟫_ℝ = 0 := by
      simp only [z, inner_sub_right, real_inner_smul_right, hw, real_inner_self_eq_norm_sq,
        ref.unit, t]
      ring
    have eq := identity ref pert hw η c t z hz
    dsimp only at eq
    rw [show t • u - (η * t) • w + z = y from add_sub_cancel _ _] at eq
    have mass : t ^ 2 ≤ ‖y‖ ^ 2 := by
      have h := abs_real_inner_le_norm u y
      rw [ref.unit, one_mul] at h
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    let r := residual A V u w β η c
    let L := gain A V u w β η + η ^ 2 * price ‖P r‖ ‖Q r‖
    have cost := (mul_le_mul_of_nonneg_right (le_max_right 0 L) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left mass (le_max_left _ _))
    unfold L at cost
    linarith only [eq, cost, residual_bound ref pert hη hmax z hz (η * t) r]

/-- An obstruction from any probe in the ground complement. No solve is required. -/
theorem necessary (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    {L : ℝ} (floor : ∀ x, (β - L) * ‖x‖ ^ 2 ≤ ⟪(A + η • V) x, x⟫_ℝ)
    (z : T) (hz : ⟪u, z⟫_ℝ = 0) :
    (η * ⟪V u, z⟫_ℝ) ^ 2 ≤ (L + η * ⟪V u, u⟫_ℝ) *
      (⟪(A + η • V) z, z⟫_ℝ - (β - L) * ‖z‖ ^ 2) := by
  have poly (t : ℝ) : 0 ≤ (L + η * ⟪V u, u⟫_ℝ) * (t * t) +
      (2 * η * ⟪V u, z⟫_ℝ) * t + (⟪(A + η • V) z, z⟫_ℝ - (β - L) * ‖z‖ ^ 2) := by
    have mass : ‖t • u + z‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, ref.unit, mul_one,
        sq_abs, real_inner_smul_left, hz]
      ring
    have eq := identity ref pert (w := 0) (inner_zero_right _) η 0 t z hz
    simp only [gain, residual, smul_zero, zero_smul, sub_zero, map_zero, inner_zero_right,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
    have test := floor (t • u + z)
    rw [mass] at test eq
    linarith only [test, eq]
  have disc := discrim_le_zero poly
  unfold discrim at disc
  linarith only [disc]

/-- Within the remote budget, zero diagonal protects the whole floor exactly
when the perturbation annihilates the ground vector. -/
theorem unchanged_iff (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (hη : 0 < η) (hmax : η ≤ 1 / 100) (zero : ⟪V u, u⟫_ℝ = 0) :
    (∀ x, β * ‖x‖ ^ 2 ≤ ⟪(A + η • V) x, x⟫_ℝ) ↔ V u = 0 := by
  constructor
  · intro H
    have h := necessary ref pert (η := η) (L := 0) (by simpa using H) (V u)
      (by rw [real_inner_comm, zero])
    rw [zero, mul_zero, add_zero, zero_mul, real_inner_self_eq_norm_sq] at h
    by_contra ne
    exact (not_lt.mpr h) (by have := norm_pos_iff.mpr ne; positivity)
  · intro H
    have test := (bracket ref pert hη.le hmax (w := 0) (inner_zero_right _) 0).2.2
    simpa [residual, gain, H, price] using test

private theorem reduced [CompleteSpace T] (ref : Reference A P Q u β) (g : T)
    (hg : ⟪u, g⟫_ℝ = 0) : ∃! w, ⟪u, w⟫_ℝ = 0 ∧ A w - β • w = g := by
  let B := A - β • ContinuousLinearMap.id ℝ T + (innerSL ℝ u).smulRight u
  have act (x : T) : B x = A x - β • x + ⟪u, x⟫_ℝ • u := rfl
  have coercive (x : T) : alpha * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ := by
    let t := ⟪u, x⟫_ℝ
    let y := x - t • u
    have hy : ⟪u, y⟫_ℝ = 0 := by
      simp [y, inner_sub_right, real_inner_smul_right, ref.unit, t]
    have mass : ‖y‖ ^ 2 = ‖x‖ ^ 2 - t ^ 2 := by
      rw [show y = x - t • u from rfl, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        ref.unit, mul_one, sq_abs, real_inner_smul_right, real_inner_comm u x]
      unfold t
      ring
    have energy := ref.spatial y hy
    have decomp : t • u + y = x := add_sub_cancel _ _
    have ex : ⟪A x, x⟫_ℝ = β * t ^ 2 + ⟪A y, y⟫_ℝ := by
      conv_lhs => rw [← decomp, map_add, inner_add_left, inner_add_right, inner_add_right,
        map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, ref.symmetric y u, ref.eigen, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, ref.unit, hy]
      ring
    rw [act, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have m := norm_add_sq_real (P y) (Q y)
    rw [ref.split, ref.orthogonal] at m
    change _ ≤ _ + t * t
    rw [mass] at energy m
    unfold alpha tau at *
    linarith only [m, ex, energy, sq_nonneg t, sq_nonneg ‖Q y‖]
  obtain ⟨H, hH, _⟩ := AccretiveSchurReturn.inverse_of_floor B (by norm_num [alpha] : 0 < alpha)
    coercive
  let w := H.symm g
  have solve : B w = g := by rw [← hH]; exact H.apply_symm_apply g
  have orth : ⟪u, w⟫_ℝ = 0 := by
    rw [← solve, act, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ref.unit, real_inner_comm (A w) u,
      ref.symmetric, ref.eigen, real_inner_smul_left] at hg
    linarith only [hg]
  refine ⟨w, ⟨orth, by simpa [act, orth] using solve⟩, ?_⟩
  rintro v ⟨hv, he⟩
  apply H.injective
  change H.toContinuousLinearMap v = H.toContinuousLinearMap w
  rw [hH, solve, act, he, hv, zero_smul, add_zero]

/-- An isometry fixing the ground vector and reversing the perturbation
kills the linear and cubic terms. One response works for every budget.
The witness realizes η² times the quadratic coefficient divided by 1 + η² ‖w‖².
Subtract any ground component before pricing the quartic remainder. -/
theorem odd_response [CompleteSpace T] (ref : Reference A P Q u β)
    (pert : Perturbation P Q V u d) (S : T →ₗᵢ[ℝ] T)
    (fixed : S u = u) (comm : ∀ x, S (A x) = A (S x))
    (odd : ∀ x, S (V x) = -V (S x)) :
    ⟪V u, u⟫_ℝ = 0 ∧ ∃ w, ⟪u, w⟫_ℝ = 0 ∧ A w - β • w = V u ∧ S w = -w ∧
      (V u ≠ 0 → 0 < ⟪V u, w⟫_ℝ) ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 100 →
        let x := u - η • w
        ‖x‖ ^ 2 = 1 + η ^ 2 * ‖w‖ ^ 2 ∧
        β * ‖x‖ ^ 2 - ⟪(A + η • V) x, x⟫_ℝ = η ^ 2 * ⟪V u, w⟫_ℝ ∧
        ∀ a : ℝ, ∀ y, (β - (η ^ 2 * ⟪V u, w⟫_ℝ + η ^ 4 *
          price ‖P (V w - a • u)‖ ‖Q (V w - a • u)‖)) * ‖y‖ ^ 2 ≤ ⟪(A + η • V) y, y⟫_ℝ := by
  have zero : ⟪V u, u⟫_ℝ = 0 := by
    have eq := S.inner_map_map (V u) u
    rw [odd, fixed, inner_neg_left] at eq
    linarith only [eq]
  obtain ⟨w, ⟨hw, solve⟩, unique⟩ := reduced ref (V u) (by rw [real_inner_comm, zero])
  have rev : S w = -w := by
    apply neg_eq_iff_eq_neg.mp
    apply unique
    constructor
    · have orth := S.inner_map_map u w
      rw [fixed, hw] at orth
      rw [inner_neg_right, orth, neg_zero]
    · have eq := congrArg S solve
      rw [map_sub, map_smul, comm, odd, fixed] at eq
      rw [map_neg, smul_neg, neg_sub_neg, ← neg_sub, eq, neg_neg]
  have zeroW : ⟪V w, w⟫_ℝ = 0 := by
    have eq := S.inner_map_map (V w) w
    rw [odd, rev, map_neg, neg_neg, inner_neg_right] at eq
    linarith only [eq]
  have coeff : ⟪A w, w⟫_ℝ - β * ‖w‖ ^ 2 = ⟪V u, w⟫_ℝ := by
    rw [← solve, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have lower : alpha * ‖P w‖ ^ 2 + tau * ‖Q w‖ ^ 2 ≤ ⟪V u, w⟫_ℝ := by
    linarith only [coeff, ref.spatial w hw]
  have nn : 0 ≤ ⟪V u, w⟫_ℝ := le_trans (by unfold alpha tau; positivity) lower
  refine ⟨zero, w, hw, solve, rev, ?_, ?_⟩
  · intro ne
    by_contra! le
    have p : P w = 0 := by
      by_contra hp
      have hp' := pow_pos (norm_pos_iff.mpr hp) 2
      unfold alpha tau at lower
      linarith only [lower, le, hp', sq_nonneg ‖Q w‖]
    have q : Q w = 0 := by
      by_contra hq
      have hq' := pow_pos (norm_pos_iff.mpr hq) 2
      unfold alpha tau at lower
      linarith only [lower, le, hq', sq_nonneg ‖P w‖]
    have wz : w = 0 := by rw [← ref.split w, p, q, add_zero]
    exact ne (by rw [← solve, wz, map_zero, smul_zero, sub_zero])
  · intro η hη hmax
    have gainEq : gain A V u w β η = η ^ 2 * ⟪V u, w⟫_ℝ := by
      rw [gain, zero, add_apply, smul_apply, inner_add_left, real_inner_smul_left, zeroW,
        mul_zero, add_zero, coeff]
      ring
    have witness := bracket ref pert hη hmax hw 0
    dsimp only at witness
    rw [gainEq] at witness
    refine ⟨witness.1, witness.2.1, ?_⟩
    intro a
    have result := (bracket ref pert hη hmax hw (-(η * a))).2.2
    have remEq : residual A V u w β η (-(η * a)) = -(η • (V w - a • u)) := by
      rw [residual, add_apply, smul_apply, add_sub_right_comm, solve, sub_add_cancel_left,
        neg_smul, mul_smul, smul_sub, neg_sub_neg, neg_sub]
    have cost : η ^ 2 * price ‖P (-(η • (V w - a • u)))‖ ‖Q (-(η • (V w - a • u)))‖ =
        η ^ 4 * price ‖P (V w - a • u)‖ ‖Q (V w - a • u)‖ := by
      simp only [map_neg, map_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη,
        price]
      ring
    have pos : 0 ≤ price ‖P (V w - a • u)‖ ‖Q (V w - a • u)‖ := by
      unfold price
      apply div_nonneg _ (by norm_num [alpha, tau, h, f])
      have : 0 ≤ tau - h / 100 := by norm_num [tau, h]
      unfold alpha f
      positivity
    rw [gainEq, remEq, cost, max_eq_right (by positivity)] at result
    exact result

section Example

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def column (j : Fin 2) (v : Plane) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj j).smulRight v

private theorem act (j : Fin 2) (v x : Plane) :
    column j v x = x j • v := rfl

private def low := column 0 (EuclideanSpace.single 0 1)
private def high := column 1 (EuclideanSpace.single 1 1)
private def base := ContinuousLinearMap.id ℝ Plane + (1 / 4 : ℝ) • high
private def change := (1 / 4 : ℝ) •
  (column 1 (EuclideanSpace.single 0 1) + column 0 (EuclideanSpace.single 1 1) - high)

private theorem base_pair (x y : Plane) :
    ⟪base x, y⟫_ℝ = ⟪x, y⟫_ℝ + 1 / 4 * (x 1 * y 1) := by
  simp [base, high, act, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

private theorem change_pair (x y : Plane) :
    ⟪change x, y⟫_ℝ = 1 / 4 * (x 1 * y 0 + x 0 * y 1 - x 1 * y 1) := by
  simp [change, high, act, inner_sub_left, inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]

private theorem reference : Reference base low high (EuclideanSpace.single 0 1) 1 := by
  constructor
  · intro x
    ext i
    fin_cases i <;> simp [low, high, act]
  · intro x
    simp [low, high, act, real_inner_smul_left, EuclideanSpace.inner_single_left]
  · intro x y
    rw [base_pair, base_pair, real_inner_comm x y, mul_comm (y 1)]
  · simp
  · simp [base, high, act]
  · norm_num [high, act, eps]
  · intro y hy
    simp [EuclideanSpace.inner_single_left] at hy
    rw [base_pair, real_inner_self_eq_norm_sq]
    simp [low, high, act, hy, norm_smul, Real.norm_eq_abs, tau]
    linarith only [sq_nonneg (y 1)]

private theorem perturbation :
    Perturbation low high change (EuclideanSpace.single 0 1) 0 := by
  constructor
  · intro x y
    rw [change_pair, change_pair]
    ring
  · intro x y
    rw [change_pair]
    simp [low, act]
  · intro x y
    rw [change_pair]
    simp [low, high, act, abs_mul, norm_smul, Real.norm_eq_abs, f]
    linarith only [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (y 1))]
  · intro x y
    rw [change_pair]
    simp [high, act, abs_mul, norm_smul, Real.norm_eq_abs, h]
    linarith only [mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (y 1))]
  · simp [change_pair]

private theorem change_cap : ‖change‖ ≤ h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num [h])
  intro x
  apply le_of_sq_le_sq _ (by unfold h; positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [change, high, act, h]
  linarith only [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Zero expectation alone allows a cubic excess above the exact quadratic
coefficient. Here A = diag(1, 5/4) and V is the swap minus Q, divided by four. -/
theorem cubic_obstruction :
    ∃ (A P Q V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)), ∃ u w,
      Reference A P Q u 1 ∧ Perturbation P Q V u 0 ∧ ‖V‖ ≤ h ∧
      ⟪u, w⟫_ℝ = 0 ∧ A w - (1 : ℝ) • w = V u ∧ ⟪V u, w⟫_ℝ = 1 / 4 ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∃ x,
        ⟪(A + η • V) x, x⟫_ℝ < (1 - (η ^ 2 / 4 + η ^ 3 / 5)) * ‖x‖ ^ 2 := by
  refine ⟨_, _, _, _, _, EuclideanSpace.single 1 1, reference, perturbation, change_cap,
    ?_, ?_, ?_, ?_⟩
  · simp [EuclideanSpace.inner_single_left]
  · simp [base, high, act, change]
  · norm_num [change_pair]
  · intro η hη hmax
    refine ⟨!₂[1, -η], ?_⟩
    rw [add_apply, smul_apply, inner_add_left, real_inner_smul_left, base_pair, change_pair,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
    have small : 0 < 1 / 20 - η / 4 - η ^ 2 / 5 := by
      linarith only [hmax, pow_le_pow_left₀ hη.le hmax 2]
    linarith only [mul_pos (pow_pos hη 3) small]

end Example

end

end Navier.CyclicTail.Sensitivity

/-- info: 'Navier.CyclicTail.Sensitivity.bracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Sensitivity.bracket

/-- info: 'Navier.CyclicTail.Sensitivity.necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Sensitivity.necessary

/-- info: 'Navier.CyclicTail.Sensitivity.unchanged_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Sensitivity.unchanged_iff

/-- info: 'Navier.CyclicTail.Sensitivity.odd_response' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Sensitivity.odd_response

/-- info: 'Navier.CyclicTail.Sensitivity.cubic_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Sensitivity.cubic_obstruction
