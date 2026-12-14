import Navier.CyclicTail.CubeProjection

/-!
# A relative energy floor for remote perturbations

The spatial and perturbation records below are hypotheses. The proof keeps the
two parts of the orthogonal complement separate throughout minimization.
-/

namespace Navier.CyclicTail.RemoteLoss

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def alpha : ℝ := 24999 / 10000000
def tau : ℝ := 1599999 / 10000000
def eps : ℝ := 593 / 200000
def f : ℝ := 239 / 500
def h : ℝ := 707107 / 1000000

/-- Two successive completions of the square, with denominators cleared.
The coefficient test is the adjugate form divided by the determinant. -/
theorem two_squares {a b e cL cH K : ℝ} (ha : 0 < a) (hdet : 0 < a * b - e ^ 2)
    (hK : b * cL ^ 2 + 2 * e * cL * cH + a * cH ^ 2 ≤ K * (a * b - e ^ 2))
    (l r s : ℝ) :
    2 * s * (cL * l + cH * r) ≤
      a * l ^ 2 - 2 * e * l * r + b * r ^ 2 + K * s ^ 2 := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hdet)
  exact (add_nonneg
    (add_nonneg (mul_nonneg hdet.le (sq_nonneg (a * l - e * r - cL * s)))
      (sq_nonneg ((a * b - e ^ 2) * r - (a * cH + e * cL) * s)))
    (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hK)) (sq_nonneg s))).trans_eq (by ring)

/-- On nonnegative spatial norms both adverse terms increase with the budget. -/
theorem comparison {l r η : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hmax : η ≤ 1 / 100)
    (s : ℝ) :
    2 * s * (f * eps * l + (f + h * eps) * r) + η * (2 * f * l * r + h * r ^ 2) ≤
      alpha * l ^ 2 + tau * r ^ 2 + 163 / 100 * s ^ 2 := by
  have endpoint := two_squares (a := alpha) (b := tau - 1 / 100 * h)
    (e := 1 / 100 * f) (cL := f * eps) (cH := f + h * eps) (K := 163 / 100)
    (by norm_num [alpha]) (by norm_num [alpha, tau, h, f])
    (by norm_num [alpha, tau, h, f, eps]) l r s
  have mono := mul_le_mul_of_nonneg_right hmax
    (show 0 ≤ 2 * f * l * r + h * r ^ 2 by unfold f h; positivity)
  linarith only [endpoint, mono]

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- A normalized ground vector and the spatial inequality on its complement.
Only a splitting and orthogonality are needed of the two spatial maps. -/
structure Reference (A P Q : T →L[ℝ] T) (u : T) (β : ℝ) : Prop where
  split : ∀ x, P x + Q x = x
  orthogonal : ∀ x, ⟪P x, Q x⟫_ℝ = 0
  symmetric : ∀ x y, ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ
  unit : ‖u‖ = 1
  eigen : A u = β • u
  localized : ‖Q u‖ ≤ eps
  spatial : ∀ y, ⟪u, y⟫_ℝ = 0 →
    β * ‖y‖ ^ 2 + alpha * ‖P y‖ ^ 2 + tau * ‖Q y‖ ^ 2 ≤ ⟪A y, y⟫_ℝ

/-- Unit-budget perturbation. The diagonal sensitivity is measured on the
true ground line. The exit bound controls the retained-to-exterior block. -/
structure Perturbation (P Q V : T →L[ℝ] T) (u : T) (d : ℝ) : Prop where
  symmetric : ∀ x y, ⟪V x, y⟫_ℝ = ⟪V y, x⟫_ℝ
  retained : ∀ x y, ⟪V (P x), P y⟫_ℝ = 0
  exit : ∀ x y, |⟪V (P x), Q y⟫_ℝ| ≤ f * ‖P x‖ * ‖Q y‖
  high : ∀ x y, |⟪V (Q x), Q y⟫_ℝ| ≤ h * ‖Q x‖ * ‖Q y‖
  sensitivity : |⟪V u, u⟫_ℝ| ≤ d

variable {A P Q V : T →L[ℝ] T} {u : T} {β d η : ℝ}

private theorem coupling (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (x y : T) : |⟪V x, y⟫_ℝ| ≤
      f * ‖P x‖ * ‖Q y‖ + f * ‖P y‖ * ‖Q x‖ + h * ‖Q x‖ * ‖Q y‖ := by
  have expand : ⟪V x, y⟫_ℝ = ⟪V (P x), Q y⟫_ℝ + ⟪V (P y), Q x⟫_ℝ + ⟪V (Q x), Q y⟫_ℝ := by
    conv_lhs => rw [← ref.split x, ← ref.split y, map_add, inner_add_left,
      inner_add_right, inner_add_right, pert.retained, pert.symmetric (Q x) (P y)]
    ring
  rw [expand]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (pert.exit x y) (pert.exit y x))) (pert.high x y))

theorem ground_coupling (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (y : T) : |⟪V u, y⟫_ℝ| ≤ f * eps * ‖P y‖ + (f + h * eps) * ‖Q y‖ := by
  have norm : ‖P u‖ ≤ 1 := by
    have mass : ‖P u + Q u‖ ^ 2 = 1 := by rw [ref.split, ref.unit, one_pow]
    rw [norm_add_sq_real, ref.orthogonal] at mass
    nlinarith only [mass, sq_nonneg ‖Q u‖, sq_nonneg (‖P u‖ - 1)]
  refine (coupling ref pert u y).trans ?_
  calc
    _ ≤ f * 1 * ‖Q y‖ + f * ‖P y‖ * eps + h * eps * ‖Q y‖ := by
      have hf : 0 ≤ f := by norm_num [f]
      have hh : 0 ≤ h := by norm_num [h]
      gcongr <;> exact ref.localized
    _ = _ := by ring

private theorem expand (symm : ∀ x y, ⟪V x, y⟫_ℝ = ⟪V y, x⟫_ℝ) (t : ℝ) (x y : T) :
    ⟪V (t • x + y), t • x + y⟫_ℝ =
      t ^ 2 * ⟪V x, x⟫_ℝ + 2 * t * ⟪V x, y⟫_ℝ + ⟪V y, y⟫_ℝ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, symm y x]
  ring

private theorem perturbation_lower (ref : Reference A P Q u β)
    (pert : Perturbation P Q V u d) (t : ℝ) (y : T) :
    -(d * t ^ 2) - 2 * |t| * (f * eps * ‖P y‖ + (f + h * eps) * ‖Q y‖) -
      (2 * f * ‖P y‖ * ‖Q y‖ + h * ‖Q y‖ ^ 2) ≤ ⟪V (t • u + y), t • u + y⟫_ℝ := by
  rw [expand pert.symmetric]
  have cross := mul_le_mul_of_nonneg_left (ground_coupling ref pert y) (abs_nonneg t)
  rw [← abs_mul] at cross
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp pert.sensitivity).1 (sq_nonneg t),
    (abs_le.mp cross).1, (abs_le.mp (coupling ref pert y y)).1]

/-- Relative floor on the entire space, including vectors whose orthogonal
part moves with the perturbation. No additive error in β is charged here. -/
theorem floor (ref : Reference A P Q u β) (pert : Perturbation P Q V u d)
    (hη : 0 ≤ η) (hmax : η ≤ 1 / 100) (x : T) :
    (β - (d * η + 163 / 100 * η ^ 2)) * ‖x‖ ^ 2 ≤ ⟪(A + η • V) x, x⟫_ℝ := by
  let t := ⟪u, x⟫_ℝ
  let y := x - t • u
  have decomp : t • u + y = x := add_sub_cancel _ _
  have orth : ⟪u, y⟫_ℝ = 0 := by
    rw [show y = x - t • u from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ref.unit, one_pow, mul_one]
    exact sub_self _
  have mass : ‖x‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
    rw [← decomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, ref.unit, mul_one,
      sq_abs, real_inner_smul_left, orth]
    ring
  have base : β * ‖x‖ ^ 2 + alpha * ‖P y‖ ^ 2 + tau * ‖Q y‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
    rw [mass, ← decomp, expand ref.symmetric, ref.eigen, real_inner_smul_left,
      real_inner_smul_left, orth, real_inner_self_eq_norm_sq, ref.unit]
    linarith only [ref.spatial y orth]
  have error := perturbation_lower ref pert t y
  rw [decomp] at error
  have cmp := comparison (norm_nonneg (P y)) (norm_nonneg (Q y)) hmax (η * |t|)
  rw [mul_pow, sq_abs] at cmp
  have hd := (abs_nonneg _).trans pert.sensitivity
  have cost := mul_le_mul_of_nonneg_left (show t ^ 2 ≤ ‖x‖ ^ 2 by
    rw [mass]; exact le_add_of_nonneg_right (sq_nonneg _))
    (show 0 ≤ d * η + 163 / 100 * η ^ 2 by positivity)
  rw [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  linarith only [base, mul_le_mul_of_nonneg_left error hη, cmp, cost]

/-- The cutoff-eleven derivative cap is a separate premise. -/
theorem floor_eleven (ref : Reference A P Q u β)
    (pert : Perturbation P Q V u (22 / 100000000))
    (hη : 0 ≤ η) (hmax : η ≤ 1 / 100) (x : T) :
    (β - (22 / 100000000 * η + 163 / 100 * η ^ 2)) * ‖x‖ ^ 2 ≤
      ⟪(A + η • V) x, x⟫_ℝ :=
  floor ref pert hη hmax x

open Lattice in
/-- A nonzero output requires a nonzero input separated by at least M
in some coordinate. For M ≥ 11 these sites cannot both be in cube five. -/
theorem retained_zero {M : ℕ} (hM : 11 ≤ M) {W : Lattice →L[ℝ] Lattice}
    (support : ∀ x k, W x k ≠ 0 → ∃ l, x l ≠ 0 ∧ ∃ i, M ≤ (k i - l i).natAbs)
    (x y : Lattice) : ⟪W (inside 5 x), inside 5 y⟫_ℝ = 0 := by
  apply supported_inner (n := 5) _ (by simp [inside, exterior_idem])
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  split
  · rfl
  · rename_i hk
    symm
    by_contra ne
    obtain ⟨l, hl, i, hi⟩ := support _ _ ne
    have small : (k i).natAbs ≤ 5 := le_of_not_gt fun hki => hk ⟨i, hki⟩
    have large : 5 < (l i).natAbs := by omega
    apply hl
    change (x - exterior 5 x) l = 0
    rw [lp.coeFn_sub, Pi.sub_apply, exterior_apply, if_pos ⟨i, large⟩, sub_self]

open Lattice in
/-- The lattice block hypotheses follow from shift support, the two operator
norm caps, symmetry and the separate sensitivity enclosure. -/
theorem Perturbation.of_lattice {M : ℕ} (hM : 11 ≤ M) {W : Lattice →L[ℝ] Lattice}
    {v : Lattice} (symm : ∀ x y, ⟪W x, y⟫_ℝ = ⟪W y, x⟫_ℝ)
    (support : ∀ x k, W x k ≠ 0 → ∃ l, x l ≠ 0 ∧ ∃ i, M ≤ (k i - l i).natAbs)
    (exit : ‖(exterior 5).comp (W.comp (inside 5))‖ ≤ f) (cap : ‖W‖ ≤ h)
    (diag : |⟪W v, v⟫_ℝ| ≤ d) : Perturbation (inside 5) (exterior 5) W v d := by
  refine ⟨symm, retained_zero hM support, ?_, ?_, diag⟩
  · intro x y
    let E := (exterior 5).comp (W.comp (inside 5))
    have bound := (E.le_opNorm (inside 5 x)).trans
      (mul_le_mul_of_nonneg_right exit (norm_nonneg _))
    have identity : inside 5 (inside 5 x) = inside 5 x := by simp [inside, exterior_idem]
    have pair : ⟪E (inside 5 x), exterior 5 y⟫_ℝ = ⟪W (inside 5 x), exterior 5 y⟫_ℝ := by
      change ⟪exterior 5 (W (inside 5 (inside 5 x))), exterior 5 y⟫_ℝ = _
      rw [identity, exterior_inner, exterior_idem]
    rw [← pair]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  · intro x y
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((W.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right cap (norm_nonneg _))) (norm_nonneg _))

open Lattice in
/-- On the cyclic lattice the spatial splitting is fixed. The reference data
and the uniform bounds for the normalized physical perturbation remain inputs. -/
theorem lattice_floor {M : ℕ} (hM : 11 ≤ M) {B W : Lattice →L[ℝ] Lattice} {v : Lattice}
    (base : ∀ x y, ⟪B x, y⟫_ℝ = ⟪B y, x⟫_ℝ)
    (unit : ‖v‖ = 1) (ground : B v = β • v) (tail : ‖exterior 5 v‖ ≤ eps)
    (spatial : ∀ y, ⟪v, y⟫_ℝ = 0 → β * ‖y‖ ^ 2 + alpha * ‖inside 5 y‖ ^ 2 +
      tau * ‖exterior 5 y‖ ^ 2 ≤ ⟪B y, y⟫_ℝ)
    (symm : ∀ x y, ⟪W x, y⟫_ℝ = ⟪W y, x⟫_ℝ)
    (support : ∀ x k, W x k ≠ 0 → ∃ l, x l ≠ 0 ∧ ∃ i, M ≤ (k i - l i).natAbs)
    (exit : ‖(exterior 5).comp (W.comp (inside 5))‖ ≤ f) (cap : ‖W‖ ≤ h)
    (diag : |⟪W v, v⟫_ℝ| ≤ d) (hη : 0 ≤ η) (hmax : η ≤ 1 / 100) (x : Lattice) :
    (β - (d * η + 163 / 100 * η ^ 2)) * ‖x‖ ^ 2 ≤ ⟪(B + η • W) x, x⟫_ℝ := by
  refine floor ⟨?_, ?_, base, unit, ground, tail, spatial⟩
    (Perturbation.of_lattice hM symm support exit cap diag) hη hmax x
  · intro y
    exact sub_add_cancel _ _
  · intro y
    rw [real_inner_comm]
    exact supported_inner (exterior_idem _ _) (by simp [inside, exterior_idem])

section Example

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def entry (i j : Fin 2) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

private theorem entry_apply (i j : Fin 2) (x : Plane) :
    entry i j x = x j • EuclideanSpace.single i (1 : ℝ) := rfl

private theorem entry_pair (i j : Fin 2) (x y : Plane) :
    ⟪entry i j x, y⟫_ℝ = x j * y i := by
  simp [entry_apply, real_inner_smul_left, EuclideanSpace.inner_single_left]

private theorem entry_norm (i j : Fin 2) (x : Plane) :
    ‖entry i j x‖ = |x j| := by
  simp [entry_apply, norm_smul, Real.norm_eq_abs]

private theorem example_reference :
    Reference (entry 0 0 + (2 : ℝ) • entry 1 1) (entry 0 0) (entry 1 1)
      (EuclideanSpace.single 0 1) 1 := by
  constructor
  · intro x
    ext i
    fin_cases i <;> simp [entry_apply]
  · intro x
    rw [entry_pair]
    simp [entry_apply]
  · intro x y
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair]
    ring
  · simp
  · ext i
    fin_cases i <;> simp [entry_apply]
  · rw [entry_norm]
    norm_num [eps]
  · intro y hy
    simp [EuclideanSpace.inner_single_left] at hy
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair,
      entry_norm, sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hy, tau]
    linarith only [sq_nonneg (y 1)]

private theorem example_perturbation :
    Perturbation (entry 0 0) (entry 1 1) ((1 / 8 : ℝ) • (entry 0 1 + entry 1 0))
      (EuclideanSpace.single 0 1) 0 := by
  constructor
  · intro x y
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair]
    ring
  · intro x y
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair]
    simp [entry_apply]
  · intro x y
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair,
      entry_norm]
    simp [entry_apply, abs_mul, f]
    linarith only [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (y 1))]
  · intro x y
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair,
      entry_norm]
    simp [entry_apply, h]
    positivity
  · simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair]
    simp

/-- A two-dimensional obstruction under the same block hypotheses. With
A = diag(1,2) and exit 1/8, the retained operator and the ground expectation
are unchanged. An exterior correction still loses more than η²/100. -/
theorem quadratic_obstruction :
    ∃ (A P Q V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)), ∃ u,
      Reference A P Q u 1 ∧ Perturbation P Q V u 0 ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∃ x,
        ⟪(A + η • V) x, x⟫_ℝ < (1 - η ^ 2 / 100) * ‖x‖ ^ 2 := by
  refine ⟨_, _, _, _, _, example_reference, example_perturbation, ?_⟩
  intro η hη hmax
  refine ⟨!₂[1, -η / 8], ?_⟩
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, entry_pair,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp
  have hs := pow_le_pow_left₀ hη.le hmax 2
  linarith only [mul_pos (pow_pos hη 2) (show 0 < 36 - η ^ 2 by linarith only [hs])]

end Example

end

end Navier.CyclicTail.RemoteLoss

/-- info: 'Navier.CyclicTail.RemoteLoss.floor_eleven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.RemoteLoss.floor_eleven

/-- info: 'Navier.CyclicTail.RemoteLoss.lattice_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.RemoteLoss.lattice_floor

/-- info: 'Navier.CyclicTail.RemoteLoss.quadratic_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.RemoteLoss.quadratic_obstruction
