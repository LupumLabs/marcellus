import Max.Hypotheses.PolyMax.Offplane.Hessian
import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Mathlib.Tactic.Module

/-! # Coordinates in the plane of two marked sites

The first coordinate runs along the marked segment and the second measures
displacement along a perpendicular in the plane. On the upper half-plane the two
inverse distances determine the coordinates. The Gram determinant of the two
displacements gives the denominator in Cramer's rule for the balancing charges.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- The charges q with the charge at site k replaced by -c.1 and that at site l by -c.2. -/
def charges (q : Fin n → ℝ) (k l : Fin n) (c : ℝ × ℝ) : Fin n → ℝ :=
  Function.update (Function.update q k (-c.1)) l (-c.2)

/-- The point of coordinates z: the midpoint of sites k and l, plus z.1 times half the
displacement from site k to site l, plus z.2 times e. Site k has coordinates (-1, 0) and
site l has coordinates (1, 0). -/
def place (p : Fin n → Space) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : Space :=
  (1 / 2 : ℝ) • (p k + p l) + (z.1 / 2) • (p l - p k) + z.2 • e

/-- The vector of `place` for a direction w of the coordinates. -/
def step (p : Fin n → Space) (k l : Fin n) (e : Space) (w : ℝ × ℝ) : Space :=
  (w.1 / 2) • (p l - p k) + w.2 • e

/-- The linear part of `place`. -/
def stepL (p : Fin n → Space) (k l : Fin n) (e : Space) : (ℝ × ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • (p l - p k)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e

/-- The open upper half-plane of the coordinates. -/
def upperHalf : Set (ℝ × ℝ) :=
  {z | 0 < z.2}

/-- The chart u: the inverse distances of the point of coordinates z from sites k and l. -/
def chart (p : Fin n → Space) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 / dist (place p k l e z) (p k), 1 / dist (place p k l e z) (p l))

/-- The positive potential P: the potential of the charges with zero at sites k and l, at
the point of coordinates z. -/
def pot (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : ℝ :=
  potential (charges q k l 0) p (place p k l e z)

/-- For independent A, B, the first coefficient of the orthogonal projection of G
onto their span. Total division gives zero when the Gram determinant is zero. -/
def cramerA (G A B : Space) : ℝ :=
  (⟪G, A⟫ * ‖B‖ ^ 2 - ⟪G, B⟫ * ⟪A, B⟫) / (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2)

/-- For independent A, B, the second coefficient of the orthogonal projection of G
onto their span. Total division gives zero when the Gram determinant is zero. -/
def cramerB (G A B : Space) : ℝ :=
  (⟪G, B⟫ * ‖A‖ ^ 2 - ⟪G, A⟫ * ⟪A, B⟫) / (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2)

/-! ## Elementary facts -/

/-- Distinct sites k and l have distinct indices. -/
theorem index_ne (kl : p k ≠ p l) : k ≠ l :=
  fun h => kl (h ▸ rfl)

/-- The linear part of `place` takes the direction w to `step w`. -/
theorem stepL_apply (w : ℝ × ℝ) : stepL p k l e w = step p k l e w := by
  simp only [stepL, step, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  module

/-- The point of coordinates z is the midpoint of sites k and l plus the linear part of
`place` at z. -/
theorem place_eq (z : ℝ × ℝ) :
    place p k l e z = (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z := by
  rw [stepL_apply, place, step, add_assoc]

/-- The point of the coordinates has the derivative `stepL` at every z. -/
theorem hasFDerivAt_place (z : ℝ × ℝ) : HasFDerivAt (place p k l e) (stepL p k l e) z := by
  have h : place p k l e = fun z => (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z :=
    funext place_eq
  rw [h]
  exact (stepL p k l e).hasFDerivAt.const_add _

/-- The point of coordinates z minus site k. -/
theorem place_sub_left (z : ℝ × ℝ) :
    place p k l e z - p k = ((z.1 + 1) / 2) • (p l - p k) + z.2 • e := by
  simp only [place]
  module

/-- The point of coordinates z minus site l. -/
theorem place_sub_right (z : ℝ × ℝ) :
    place p k l e z - p l = ((z.1 - 1) / 2) • (p l - p k) + z.2 • e := by
  simp only [place]
  module

/-- The inner product of two combinations of p l - p k and e, for e orthogonal to
p l - p k. -/
theorem inner_combo (perp : ⟪e, p l - p k⟫ = 0) (α β α' β' : ℝ) :
    ⟪α • (p l - p k) + β • e, α' • (p l - p k) + β' • e⟫ =
      α * α' * ‖p l - p k‖ ^ 2 + β * β' * ‖e‖ ^ 2 := by
  have perp' : ⟪p l - p k, e⟫ = 0 := by rw [real_inner_comm]; exact perp
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, perp, perp']
  ring

/-- The squared norm of α (p l - p k) + β e, for e orthogonal to p l - p k. -/
theorem norm_combo_sq (perp : ⟪e, p l - p k⟫ = 0) (α β : ℝ) :
    ‖α • (p l - p k) + β • e‖ ^ 2 = α ^ 2 * ‖p l - p k‖ ^ 2 + β ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, perp,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

/-- With every site in the plane ⟪v, ·⟫ = b and e orthogonal to v, the point of every
coordinates is in the plane. -/
theorem place_level (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0) (z : ℝ × ℝ) :
    ⟪v, place p k l e z⟫ = b := by
  simp only [place, inner_add_right, inner_smul_right, inner_sub_right, level, hve]
  ring

/-- For e orthogonal to p l - p k, the inner product of e with the point of coordinates z
minus site k is z.2 ‖e‖². -/
theorem place_side (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) :
    ⟪e, place p k l e z - p k⟫ = z.2 * ‖e‖ ^ 2 := by
  rw [place_sub_left, inner_add_right, real_inner_smul_right, real_inner_smul_right, perp,
    real_inner_self_eq_norm_sq]
  ring

/-- For e nonzero and orthogonal to p l - p k, the point of coordinates z of the upper
half-plane is neither site k nor site l. -/
theorem place_ne_marked (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) : place p k l e z ≠ p k ∧ place p k l e z ≠ p l := by
  have side := place_side (k := k) (l := l) perp z
  have pos : 0 < z.2 * ‖e‖ ^ 2 := mul_pos hz (by positivity)
  constructor
  · intro h
    rw [h, sub_self, inner_zero_right] at side
    linarith
  · intro h
    have side' : ⟪e, place p k l e z - p l⟫ = z.2 * ‖e‖ ^ 2 := by
      have : place p k l e z - p l = place p k l e z - p k - (p l - p k) := by abel
      rw [this, inner_sub_right, side, perp, sub_zero]
    rw [h, sub_self, inner_zero_right] at side'
    linarith

/-- For distinct sites k and l and e nonzero and orthogonal to p l - p k, the chart is
injective on the upper half-plane: two circles about sites k and l meet in at most one
point on each side of the line through them. -/
theorem chart_injOn (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) :
    Set.InjOn (chart p k l e) upperHalf := by
  intro z hz z' hz' h
  have dk : dist (place p k l e z) (p k) = dist (place p k l e z') (p k) := by
    have h1 := congrArg Prod.fst h
    simp only [chart, one_div] at h1
    exact inv_injective h1
  have dl : dist (place p k l e z) (p l) = dist (place p k l e z') (p l) := by
    have h2 := congrArg Prod.snd h
    simp only [chart, one_div] at h2
    exact inv_injective h2
  have sk := congrArg (· ^ 2) dk
  have sl := congrArg (· ^ 2) dl
  simp only [dist_eq_norm, place_sub_left, place_sub_right, norm_combo_sq perp] at sk sl
  have d0 : 0 < ‖p l - p k‖ ^ 2 := by
    have : p l - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
    positivity
  have e0' : 0 < ‖e‖ ^ 2 := by positivity
  have h1 : z.1 = z'.1 := by
    have : (z.1 - z'.1) * ‖p l - p k‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have h2 : z.2 ^ 2 = z'.2 ^ 2 := by
    rw [h1] at sk
    have : (z.2 ^ 2 - z'.2 ^ 2) * ‖e‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have h2' : z.2 = z'.2 := by
    have hz0 : (0 : ℝ) < z.2 := hz
    have hz0' : (0 : ℝ) < z'.2 := hz'
    nlinarith [sq_nonneg (z.2 - z'.2), sq_nonneg (z.2 + z'.2)]
  exact Prod.ext h1 h2'

/-- For distinct indices k and l, the charge at site j with -c.1 at site k and -c.2 at site l
is the charge with zero at both, minus c.1 if j is k, minus c.2 if j is l. -/
theorem charges_each (ne : k ≠ l) (c : ℝ × ℝ) (j : Fin n) :
    charges q k l c j = charges q k l 0 j - (if j = k then c.1 else 0) -
      (if j = l then c.2 else 0) := by
  by_cases jl : j = l
  · subst jl
    simp [charges, Ne.symm ne]
  · by_cases jk : j = k
    · subst jk
      simp [charges, jl]
    · simp [charges, jl, jk]

/-- The charge at site k is -c.1, for distinct indices k and l. -/
theorem charges_left (ne : k ≠ l) (c : ℝ × ℝ) : charges q k l c k = -c.1 := by
  simp [charges, ne]

/-- The charge at site l is -c.2. -/
theorem charges_right (c : ℝ × ℝ) : charges q k l c l = -c.2 := by
  simp [charges]

/-- The charge at a site j other than k and l is unchanged. -/
theorem charges_other {j : Fin n} (jk : j ≠ k) (jl : j ≠ l) (c : ℝ × ℝ) :
    charges q k l c j = q j := by
  simp [charges, jk, jl]

/-- For distinct indices k and l, the potential of the charges with -c.1 at site k and -c.2
at site l is the positive potential minus c.1 over the distance to site k and c.2 over the
distance to site l. -/
theorem potential_charges (ne : k ≠ l) (c : ℝ × ℝ) (x : Space) :
    potential (charges q k l c) p x =
      potential (charges q k l 0) p x - c.1 / dist x (p k) - c.2 / dist x (p l) := by
  simp only [potential, Kelvin.potential, charges_each ne c, sub_div, sum_sub_distrib,
    ite_div, zero_div, sum_ite_eq', mem_univ, if_true]

/-- For distinct indices k and l, the field of the charges with -c.1 at site k and -c.2 at
site l is the field of the charges with zero there, minus c.1 / r_k³ times x - p k and
c.2 / r_l³ times x - p l. -/
theorem field_charges (ne : k ≠ l) (c : ℝ × ℝ) (x : Space) :
    field p (charges q k l c) x = field p (charges q k l 0) x -
      (c.1 / dist x (p k) ^ 3) • (x - p k) - (c.2 / dist x (p l) ^ 3) • (x - p l) := by
  simp only [field, weight, charges_each ne c, sub_div, sub_smul, sum_sub_distrib, ite_div,
    zero_div, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]

/-- With all sites in the plane ⟪v, ·⟫ = b, the field at a point x of the plane is orthogonal
to v. -/
theorem field_perp {q' : Fin n → ℝ} (level : ∀ j, ⟪v, p j⟫ = b) (on : ⟪v, x⟫ = b) :
    ⟪v, field p q' x⟫ = 0 := by
  simp only [field, inner_sum, real_inner_smul_right, inner_sub_right, on, level, sub_self,
    mul_zero, sum_const_zero]

/-- The vector `step w` is orthogonal to v, for e orthogonal to v and the sites in the
plane ⟪v, ·⟫ = b. -/
theorem step_perp (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0) (w : ℝ × ℝ) :
    ⟪v, step p k l e w⟫ = 0 := by
  simp only [step, inner_add_right, inner_smul_right, inner_sub_right, level, hve]
  ring

/-- The vector `step w` is zero only for w zero, for distinct sites k, l and e nonzero and
orthogonal to p l - p k. -/
theorem step_ne_zero (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {w : ℝ × ℝ} (hw : w ≠ 0) : step p k l e w ≠ 0 := by
  intro h
  have sq := norm_combo_sq (p := p) (k := k) (l := l) perp (w.1 / 2) w.2
  rw [← step, h, norm_zero] at sq
  have d0 : 0 < ‖p l - p k‖ ^ 2 := by
    have : p l - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
    positivity
  have e0' : 0 < ‖e‖ ^ 2 := by positivity
  have a : (w.1 / 2) ^ 2 * ‖p l - p k‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg (w.1 / 2)) d0.le, mul_nonneg (sq_nonneg w.2) e0'.le]
  have c : w.2 ^ 2 * ‖e‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg (w.1 / 2)) d0.le, mul_nonneg (sq_nonneg w.2) e0'.le]
  have w1 : w.1 = 0 := by
    rcases mul_eq_zero.mp a with h | h
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    · linarith
  have w2 : w.2 = 0 := by
    rcases mul_eq_zero.mp c with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · linarith
  exact hw (Prod.ext w1 w2)

/-! ## Linear algebra in the plane -/

/-- The inner product of two combinations of orthonormal vectors. -/
private theorem inner_frame {e₁ e₂ : Space} (n₁ : ‖e₁‖ = 1) (n₂ : ‖e₂‖ = 1)
    (orth : ⟪e₁, e₂⟫ = 0) (a c a' c' : ℝ) :
    ⟪a • e₁ + c • e₂, a' • e₁ + c' • e₂⟫ = a * a' + c * c' := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, n₁, n₂, orth, real_inner_comm e₁ e₂]
  ring

/-- In the plane orthogonal to a unit vector v, a vector R orthogonal to two vectors A, B of
nonzero Gram determinant is zero. -/
theorem eq_zero_of_perp (hv : ‖v‖ = 1) {R A B : Space} (vR : ⟪v, R⟫ = 0) (vA : ⟪v, A⟫ = 0)
    (vB : ⟪v, B⟫ = 0) (RA : ⟪R, A⟫ = 0) (RB : ⟪R, B⟫ = 0)
    (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) : R = 0 := by
  obtain ⟨e₁, e₂, n₁, n₂, orth, -, -, span⟩ := Offplane.frame hv
  have coord (X Y : Space) (hX : ⟪v, X⟫ = 0) (hY : ⟪v, Y⟫ = 0) :
      ⟪X, Y⟫ = ⟪X, e₁⟫ * ⟪Y, e₁⟫ + ⟪X, e₂⟫ * ⟪Y, e₂⟫ := by
    conv_lhs => rw [span X hX, span Y hY]
    exact inner_frame n₁ n₂ orth _ _ _ _
  rw [coord R A vR vA] at RA
  rw [coord R B vR vB] at RB
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, coord A A vA vA,
    coord B B vB vB, coord A B vA vB] at gram
  have det0 : ⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫ ≠ 0 := fun h => gram (by
    linear_combination (⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫) * h)
  have r1 : ⟪R, e₁⟫ = 0 := by
    have : ⟪R, e₁⟫ * (⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫) = 0 := by
      linear_combination ⟪B, e₂⟫ * RA - ⟪A, e₂⟫ * RB
    exact (mul_eq_zero.mp this).resolve_right det0
  have r2 : ⟪R, e₂⟫ = 0 := by
    have : ⟪R, e₂⟫ * (⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫) = 0 := by
      linear_combination ⟪A, e₁⟫ * RB - ⟪B, e₁⟫ * RA
    exact (mul_eq_zero.mp this).resolve_right det0
  rw [span R vR, r1, r2, zero_smul, zero_smul, add_zero]

/-- Two vectors A, B of nonzero Gram determinant are linearly independent: a combination
a A + c B that vanishes has a = 0 and c = 0. -/
theorem gram_indep {A B : Space} (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) {a c : ℝ}
    (h : a • A + c • B = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (fun X => ⟪X, A⟫) h
  have h2 := congrArg (fun X => ⟪X, B⟫) h
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at h1 h2
  rw [real_inner_comm A B] at h1
  constructor
  · have : a * (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2) = 0 := by
      linear_combination ‖B‖ ^ 2 * h1 - ⟪A, B⟫ * h2
    exact (mul_eq_zero.mp this).resolve_right gram
  · have : c * (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2) = 0 := by
      linear_combination ‖A‖ ^ 2 * h2 - ⟪A, B⟫ * h1
    exact (mul_eq_zero.mp this).resolve_right gram

/-- A vector G of the plane orthogonal to the unit vector v, with A and B in that plane of
nonzero Gram determinant, is `cramerA G A B` times A plus `cramerB G A B` times B. -/
theorem cramer_eq (hv : ‖v‖ = 1) {G A B : Space} (vG : ⟪v, G⟫ = 0) (vA : ⟪v, A⟫ = 0)
    (vB : ⟪v, B⟫ = 0) (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) :
    G = cramerA G A B • A + cramerB G A B • B := by
  have keyA : cramerA G A B * ‖A‖ ^ 2 + cramerB G A B * ⟪A, B⟫ = ⟪G, A⟫ := by
    rw [cramerA, cramerB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff gram]
    ring
  have keyB : cramerA G A B * ⟪A, B⟫ + cramerB G A B * ‖B‖ ^ 2 = ⟪G, B⟫ := by
    rw [cramerA, cramerB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff gram]
    ring
  rw [← sub_eq_zero]
  refine eq_zero_of_perp hv ?_ vA vB ?_ ?_ gram
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, vG,
      vA, vB]
    ring
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm A B]
    linear_combination -keyA
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linear_combination -keyB

/-- The Gram determinant of the displacements of the point of z from sites k and l is
z.2² ‖p l - p k‖² ‖e‖², for e orthogonal to p l - p k. -/
theorem gram_place (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) :
    ‖place p k l e z - p k‖ ^ 2 * ‖place p k l e z - p l‖ ^ 2 -
        ⟪place p k l e z - p k, place p k l e z - p l⟫ ^ 2 =
      z.2 ^ 2 * ‖p l - p k‖ ^ 2 * ‖e‖ ^ 2 := by
  rw [place_sub_left, place_sub_right, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_combo perp, inner_combo perp, inner_combo perp]
  ring

/-- The Gram determinant at the point of coordinates z of the upper half-plane is positive,
for distinct sites k, l and e nonzero and orthogonal to p l - p k. -/
theorem gram_pos (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) :
    0 < ‖place p k l e z - p k‖ ^ 2 * ‖place p k l e z - p l‖ ^ 2 -
        ⟪place p k l e z - p k, place p k l e z - p l⟫ ^ 2 := by
  rw [gram_place perp]
  have : p l - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
  have h2 : (0 : ℝ) < z.2 := hz
  positivity

/-- For a unit vector v, distinct sites k, l and e nonzero and orthogonal to v and to
p l - p k, every point x of the plane ⟪v, ·⟫ = b of the sites is the point of some
coordinates. -/
theorem place_surj (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (on : ⟪v, x⟫ = b) :
    ∃ z, place p k l e z = x := by
  set d := p l - p k with hd
  set y := x - (1 / 2 : ℝ) • (p k + p l) with hy
  have d0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
  have Dd : 0 < ‖d‖ ^ 2 := by positivity
  have De : 0 < ‖e‖ ^ 2 := by positivity
  set α := ⟪y, d⟫ / ‖d‖ ^ 2 with hα
  set β := ⟪y, e⟫ / ‖e‖ ^ 2 with hβ
  set r := y - α • d - β • e with hr
  have vd : ⟪v, d⟫ = 0 := by rw [hd, inner_sub_right, level, level, sub_self]
  have vy : ⟪v, y⟫ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right, inner_add_right, level, level, on]
    ring
  have vr : ⟪v, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, vy, vd, hve]
    ring
  have ed : ⟪e, d⟫ = 0 := perp
  have rd : ⟪r, d⟫ = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ed, hα]
    field_simp
    ring
  have re : ⟪r, e⟫ = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm e d, ed, hβ]
    field_simp
    ring
  have r0 : r = 0 := eq_zero_of_perp hv vr vd hve rd re (by
    rw [real_inner_comm e d, ed, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact (mul_pos Dd De).ne')
  refine ⟨(2 * α, β), ?_⟩
  have : y = α • d + β • e := by
    rw [hr] at r0
    rw [← sub_eq_zero, ← r0]
    abel
  simp only [place]
  rw [show 2 * α / 2 = α by ring, ← hd, add_assoc, ← this, hy]
  abel

end
end Max.Hypotheses.PolyMax.Offplane.Side
