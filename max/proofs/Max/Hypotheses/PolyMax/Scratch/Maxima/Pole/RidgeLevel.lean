import Max.Hypotheses.PolyMax.Offplane.Twin.Form
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

/-! # Strict positivity of the physical level at a planar maximum

This resolves the sign issue in SidesCheck G3(b) for arbitrary numbers of sites.
At an equilibrium, complete the directional Coulomb square with the same scalar
shift at every site. The mixed term vanishes. Choose a nonzero plane direction
for which the projections of the two inverted marks agree, then shift by that
common projection. Both marked terms vanish. Every remaining term is nonnegative,
while the directional Hessian and the planar trace are strictly negative.

In particular the level becomes a strictly negative charge under inversion at
a positive label. The identity here is pointwise. Distinct maxima may have
different levels, so their inverted potentials can be different.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLevel

open Challenge Electrostatics Finset Ridge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v X u : Space} {b c : ℝ}

/-- Projection of an inverted displacement onto a test direction. -/
def proj (p : Fin n → Space) (X u : Space) (j : Fin n) :=
  ⟪X - p j, u⟫ / dist X (p j) ^ 2

/-- Signed sum of the shifted squares with the actual potential contributions. -/
def squares (p : Fin n → Space) (q : Fin n → ℝ) (X u : Space) (c : ℝ) :=
  ∑ j, q j / dist X (p j) * (proj p X u j - c) ^ 2

/-- Exact moment identity at equilibrium. No restrictions on the signs or on
the direction are needed. -/
theorem identity (he : X ∈ equilibria q p) (u : Space) (c : ℝ) :
    3 * squares p q X u c =
      iteratedFDeriv ℝ 2 (potential q p) X ![u, u] +
        (∑ j, weight p q X j) * ‖u‖ ^ 2 + 3 * c ^ 2 * potential q p X := by
  obtain ⟨away, eq⟩ := mem_iff.mp he
  have first := congrArg (fun Y => ⟪Y, u⟫) eq
  simp only [field, sum_inner, real_inner_smul_left, inner_zero_left] at first
  rw [Offplane.hessian_self away, sub_add_cancel, ← sub_zero (_ + _), ← mul_zero (6 * c),
    ← first]
  unfold squares potential Kelvin.potential
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hn := dist_ne_zero.mpr (away j)
  rw [weight, proj]
  field_simp
  ring

/-- A single shifted square estimate works in every nonzero tangent direction. -/
theorem strict
    (h : Maximum p q v b X) (tangent : ⟪v, u⟫ = 0) (nonzero : u ≠ 0) (c : ℝ) :
    3 * squares p q X u c - (∑ j, weight p q X j) * ‖u‖ ^ 2 <
      3 * c ^ 2 * potential q p X := by
  rw [identity h.1]
  have down := h.2.2 u tangent nonzero
  linarith

/-- A test direction that annihilates both marked terms after shifting. -/
theorem exists_direction (p : Fin n → Space) (i l : Fin n) (X v : Space) :
    ∃ u : Space, u ≠ 0 ∧ ⟪v, u⟫ = 0 ∧ proj p X u i = proj p X u l := by
  let d (j : Fin n) := (dist X (p j) ^ 2)⁻¹ • (X - p j)
  obtain ⟨u, hn, hv, eq⟩ := Offplane.Twin.exists_perp v (d i - d l)
  refine ⟨u, hn, hv, ?_⟩
  rw [inner_sub_left, sub_eq_zero] at eq
  simpa only [d, real_inner_smul_left, proj, div_eq_inv_mul] using eq

private theorem term_nonneg (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (left : proj p X u i = c) (right : proj p X u l = c) (j : Fin n) :
    0 ≤ q j / dist X (p j) * (proj p X u j - c) ^ 2 := by
  by_cases hi : j = i
  · simp [hi, left]
  by_cases hl : j = l
  · simp [hl, right]
  exact mul_nonneg (div_nonneg (pos j hi hl) dist_nonneg) (sq_nonneg _)

/-- A test at any one pole k. The left side retains its strength, its radius
and its projection, and each omitted source contributes a nonnegative term. -/
theorem pole (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Maximum p q v b X)
    (tangent : ⟪v, u⟫ = 0) (nonzero : u ≠ 0)
    (left : proj p X u i = c) (right : proj p X u l = c) (k : Fin n) :
    3 * (q k / dist X (p k) * (proj p X u k - c) ^ 2) -
      (∑ j, weight p q X j) * ‖u‖ ^ 2 < 3 * c ^ 2 * potential q p X := by
  have le : q k / dist X (p k) * (proj p X u k - c) ^ 2 ≤ squares p q X u c :=
    single_le_sum (fun j _ => term_nonneg pos left right j) (mem_univ k)
  exact lt_of_le_of_lt (sub_le_sub (mul_le_mul_of_nonneg_left le (by norm_num)) le_rfl)
    (strict h tangent nonzero c)

/-- At most two marked sites may have negative strengths. For a direction
annihilating them, the trace gives a quantitative lower bound on the level. -/
theorem lower (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Maximum p q v b X)
    (tangent : ⟪v, u⟫ = 0) (nonzero : u ≠ 0)
    (left : proj p X u i = c) (right : proj p X u l = c) :
    -((∑ j, weight p q X j) * ‖u‖ ^ 2) < 3 * c ^ 2 * potential q p X := by
  simpa only [left, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub] using
    pole pos h tangent nonzero left right i

/-- Every nondegenerate planar maximum has strictly positive potential. This
includes zero strengths, coincident labels and arbitrary marked strengths. -/
theorem positive (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Maximum p q v b X) :
    0 < potential q p X := by
  obtain ⟨u, hn, ht, eq⟩ := exists_direction p i l X v
  have le := lower pos h ht hn rfl eq.symm
  have mass := ((Offplane.crest_iff hv level h.2.1 (mem_iff.mp h.1).1).mp h.2.2).1
  have hp := neg_pos.mpr (mul_neg_of_neg_of_pos mass (pow_pos (norm_pos_iff.mpr hn) 2))
  exact pos_of_mul_pos_right (hp.trans le) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLevel
