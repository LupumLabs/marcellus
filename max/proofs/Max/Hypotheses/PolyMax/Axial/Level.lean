import Max.Hypotheses.PolyMax.Axial.Orbit
import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Projective.Level.Transfer
import Mathlib.Tactic.ComputeDegree

/-! # Circles of equilibria about a line of charges, in sign changes

Up to the factor `‖u‖ ^ 2`, the squared distances from a point to the sites are
the values at the nodes of a monic quadratic, positive off the line. At an
equilibrium off the line it lies in the zero level of the first moment system.
For increasing nodes and nonzero charges this leaves at most `changes c / 2`
circles of equilibria about the line.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Electrostatics Finset Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments

variable {n : ℕ} {o u x y : Space}

/-- `s ^ 2 - 2 * coord o u x * s + ‖x - o‖ ^ 2 / ‖u‖ ^ 2`. For `u ≠ 0` its value at `s`
is `(dist x (point o u s) / ‖u‖) ^ 2` (`eval_quadratic`). -/
def quadratic (o u x : Space) : ℝ[X] :=
  X ^ 2 + (C (-2 * coord o u x) * X + C (‖x - o‖ ^ 2 / ‖u‖ ^ 2))

/-- The quadratic is monic of degree two. -/
theorem shape (o u x : Space) : (quadratic o u x).Monic ∧ (quadratic o u x).natDegree = 2 := by
  unfold quadratic
  have lt : (C (-2 * coord o u x) * X + C (‖x - o‖ ^ 2 / ‖u‖ ^ 2)).natDegree <
      (X ^ 2 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]
    compute_degree!
  exact ⟨(monic_X_pow 2).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans (natDegree_X_pow _)⟩

/-- For `u ≠ 0` the value at `s` is the squared distance to `point o u s` over `‖u‖ ^ 2`. -/
theorem eval_quadratic (hu : u ≠ 0) (s : ℝ) :
    (quadratic o u x).eval s = (dist x (point o u s) / ‖u‖) ^ 2 := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [div_pow, eq_div_iff hn, dist_eq_norm, point, ← sub_sub, norm_sub_sq_real, norm_smul,
    real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
  simp only [quadratic, coord, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  ring

/-- For `u ≠ 0` the quadratic is positive at every point when `x` is off the line. -/
theorem quadratic_pos (hu : u ≠ 0) (off : x ∉ Set.range (point o u)) (s : ℝ) :
    0 < (quadratic o u x).eval s := by
  rw [eval_quadratic hu]
  exact pow_pos (div_pos (dist_pos.mpr fun h => off ⟨s, h.symm⟩) (norm_pos_iff.mpr hu)) 2

/-- For `u ≠ 0` the power `3/2` of the quadratic is the cubed distance over `‖u‖ ^ 3`. -/
theorem cube (hu : u ≠ 0) (s : ℝ) :
    (quadratic o u x).eval s ^ (3/2 : ℝ) = (dist x (point o u s) / ‖u‖) ^ 3 := by
  rw [eval_quadratic hu, ← Real.rpow_natCast_mul (div_nonneg dist_nonneg (norm_nonneg u))]
  norm_num

/-- For `u ≠ 0`, at an equilibrium off the line the weights sum to zero, and so do the
weights times the nodes. -/
theorem sums_zero {t c : Fin n → ℝ} (hu : u ≠ 0) (hx : Equilibrium (point o u ∘ t) c x)
    (off : x ∉ Set.range (point o u)) :
    ∑ j, weight (point o u ∘ t) c x j = 0 ∧ ∑ j, weight (point o u ∘ t) c x j * t j = 0 := by
  let v := x - point o u (coord o u x)
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => off ⟨_, h.symm⟩
  have perp : ⟪u, v⟫ = 0 := by
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    unfold v point coord
    rw [← sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  have split (s : ℝ) : x - point o u s = v + (coord o u x - s) • u := by
    simp only [v, point, sub_smul]
    abel
  have mass : ∑ j, weight (point o u ∘ t) c x j = 0 := by
    have h := congrArg (fun y => ⟪y, v⟫) hx.2
    simp only [field, sum_inner, real_inner_smul_left, Function.comp_apply, split,
      inner_add_left, perp, mul_zero, add_zero, inner_zero_left, ← sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hv)
  refine ⟨mass, ?_⟩
  have rel := (field_eq _ c x).symm.trans hx.2
  simp only [mass, zero_smul, zero_sub, neg_eq_zero, Function.comp_apply, point, smul_add,
    sum_add_distrib, ← sum_smul, smul_smul, zero_add] at rel
  exact (smul_eq_zero.mp rel).resolve_right hu

/-- Equilibria of the charges `c` at the sites `point o u (t j)` that are off the line. -/
def outside (o u : Space) (t c : Fin n → ℝ) : Set Space :=
  {x ∈ equilibria c (point o u ∘ t) | x ∉ Set.range (point o u)}

/-- For `u ≠ 0` the quadratic of an equilibrium off the line lies in the zero level. -/
theorem quadratic_mem_level {t c : Fin n → ℝ} (hu : u ≠ 0) (h : x ∈ outside o u t c) :
    quadratic o u x ∈ Level.level t c (3/2) 0 0 := by
  obtain ⟨zero, first⟩ := sums_zero hu (mem_iff.mp h.1) h.2
  have scale (m : ℕ) (j : Fin n) :
      c j * t j ^ m / (quadratic o u x).eval (t j) ^ (3/2 : ℝ) =
        ‖u‖ ^ 3 * (weight (point o u ∘ t) c x j * t j ^ m) := by
    rw [cube hu, div_pow, div_div_eq_mul_div, weight, Function.comp_apply]
    ring
  rw [Level.level_zero]
  refine ⟨(shape o u x).1, (shape o u x).2, quadratic_pos hu h.2, fun m hm => ?_⟩
  rw [sum_congr rfl fun j _ => scale m j, ← mul_sum]
  interval_cases m
  · simp [zero]
  · simp [first]

/-- For `u ≠ 0` two points have the same quadratic exactly when they are at the same
distance from every point of the line. -/
theorem quadratic_eq_iff (hu : u ≠ 0) :
    quadratic o u x = quadratic o u y ↔ ∀ s, dist x (point o u s) = dist y (point o u s) := by
  have pos := norm_pos_iff.mpr hu
  constructor
  · intro h s
    have e := congrArg (eval s) h
    rwa [eval_quadratic hu, eval_quadratic hu, sq_eq_sq₀ (div_nonneg dist_nonneg pos.le)
      (div_nonneg dist_nonneg pos.le), div_left_inj' pos.ne'] at e
  · intro h
    exact Polynomial.funext fun s => by rw [eval_quadratic hu, eval_quadratic hu, h]

section Ordered

variable {t c : Fin (n+1) → ℝ}

/-- For `u ≠ 0`, increasing nodes and nonzero charges, the equilibria off the line
have at most `changes c / 2` distinct quadratics, so by `quadratic_eq_iff` they lie on
at most that many circles about the line. -/
theorem circle_count (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (hu : u ≠ 0) :
    (quadratic o u '' outside o u t c).encard ≤ (Level.changes c / 2 : ℕ) := by
  have sub : quadratic o u '' outside o u t c ⊆ Level.level t c (3/2) 0 0 := by
    rintro _ ⟨x, h, rfl⟩
    exact quadratic_mem_level hu h
  have le := Level.bound_of_nonpos ht nz (α := 3/2) (by norm_num) 0 (s := 0) (by rw [zero_mul])
  rw [zero_add, Nat.choose_one_right, Level.budget_eq] at le
  exact (Set.encard_le_encard sub).trans le

/-- If every charge other than `c k` is positive there are at most two sign changes. -/
theorem changes_le_two {k : Fin (n+1)} (pos : ∀ j, j ≠ k → 0 < c j) : Level.changes c ≤ 2 := by
  have one (f : Fin n → Fin (n+1)) (hf : Function.Injective f) :
      (univ.filter fun i => f i = k).card ≤ 1 :=
    card_le_one.mpr fun i hi j hj => hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have sub : univ.filter (fun i : Fin n => c i.castSucc * c i.succ < 0) ⊆
      univ.filter (fun i => i.castSucc = k) ∪ univ.filter (fun i => i.succ = k) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    by_contra h
    rw [not_or] at h
    exact (mul_pos (pos _ h.1) (pos _ h.2)).not_gt hi
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add (one _ (Fin.castSucc_injective n)) (one _ (Fin.succ_injective n))))

/-- For `u ≠ 0` and increasing nodes, if `c k ≠ 0` and every other charge is positive,
any two equilibria off the line are at the same distance from every point of the line. -/
theorem one_circle (ht : StrictMono t) (hu : u ≠ 0) {k : Fin (n+1)} (hk : c k ≠ 0)
    (pos : ∀ j, j ≠ k → 0 < c j) (hx : x ∈ outside o u t c) (hy : y ∈ outside o u t c)
    (s : ℝ) : dist x (point o u s) = dist y (point o u s) := by
  have nz (j) : c j ≠ 0 := by
    rcases eq_or_ne j k with rfl | ne
    · exact hk
    · exact (pos j ne).ne'
  have two := changes_le_two pos
  have le : (quadratic o u '' outside o u t c).encard ≤ 1 := (circle_count ht nz hu).trans
    (by exact_mod_cast (show Level.changes c / 2 ≤ 1 by omega))
  exact (quadratic_eq_iff hu).mp (Set.encard_le_one_iff.mp le _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩) s

end Ordered

end
end Max.Hypotheses.PolyMax.Axial
