import Navier.CyclicTail.MetricChord

/-!. Test the full shifted image, then restrict the metric correction.
The two endpoint tests cancel mixed checkerboard terms. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

def retainedEven (R : ℕ) (x : Lattice) : Lattice :=
  (1 / 2 : ℝ) • (inside R x + checker (inside R x))

def retainedOdd (R : ℕ) (x : Lattice) : Lattice :=
  (1 / 2 : ℝ) • (inside R x - checker (inside R x))

/-- Trace norm of the compressed, checkerboard-averaged rank-one test. -/
def restrictedMass (R : ℕ) (x y : Lattice) : ℝ :=
  ‖retainedEven R x‖ * ‖retainedEven R y‖ + ‖retainedOdd R x‖ * ‖retainedOdd R y‖

variable {M : Op} {m b ρ s : ℝ} {R : ℕ}

private theorem centered_bound (h : CommonMetric M m b ρ) :
    ‖(2 : ℝ) • M - (m + b) • ContinuousLinearMap.id ℝ Lattice‖ ≤ b - m := by
  refine opNorm_le_of_re_inner_le (sub_nonneg.mpr h.ordered) fun x y hx hy => ?_
  change ⟪(2 : ℝ) • M x - (m + b) • x, y⟫_ℝ ≤ b - m
  have hi := (h.scale (x + y)).2
  have lo := (h.scale (x - y)).1
  have xy : ⟪M y, x⟫_ℝ = ⟪M x, y⟫_ℝ := by rw [h.symm, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, hx, hy, xy]
    at hi lo ⊢
  linarith only [hi, lo]

private theorem retained_bound (A : Op) {d : ℝ} (ha : ‖A‖ ≤ d) (R : ℕ) (x y : Lattice) :
    ⟪A (inside R x), inside R y⟫_ℝ +
      ⟪A (checker (inside R x)), checker (inside R y)⟫_ℝ ≤ 2 * d * restrictedMass R x y := by
  have bound (u v : Lattice) : ⟪A u, v⟫_ℝ ≤ d * ‖u‖ * ‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _))
  have he := bound (retainedEven R x) (retainedEven R y)
  have ho := bound (retainedOdd R x) (retainedOdd R y)
  simp only [restrictedMass, retainedEven, retainedOdd, map_smul, map_add, map_sub,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right] at he ho ⊢
  linarith only [he, ho]

private theorem split_pair (h : CommonMetric M m b ρ)
    (outside : ∀ q, exterior R q = q → M q = s • q) (x y : Lattice) :
    2 * ⟪M x, y⟫_ℝ = (m + b) * ⟪x, y⟫_ℝ + (2 * s - (m + b)) * ⟪exterior R x, y⟫_ℝ +
      ⟪((2 : ℝ) • M - (m + b) • ContinuousLinearMap.id ℝ Lattice) (inside R x),
        inside R y⟫_ℝ := by
  have tail (u : Lattice) := outside _ (exterior_idem R u)
  have cross : ⟪M x, exterior R y⟫_ℝ = s * ⟪exterior R x, y⟫_ℝ := by
    rw [h.symm, tail, real_inner_smul_right, exterior_inner]
  have diag : ⟪exterior R x, exterior R y⟫_ℝ = ⟪exterior R x, y⟫_ℝ := by
    rw [← exterior_inner, exterior_idem]
  simp only [inside, sub_apply, id_apply, smul_apply, map_sub, tail, inner_sub_left,
    inner_sub_right, real_inner_smul_left, cross, diag, ← exterior_inner R x y]
  ring

private theorem checker_cut (R : ℕ) (u : Lattice) :
    exterior R (checker u) = checker (exterior R u) := by
  refine lp.ext (funext fun k => ?_)
  simp only [exterior_apply, checker_apply]
  split <;> simp

/-- The scalar exterior contributes one signed trace, shared by both colors. -/
theorem CommonMetric.restricted_signed (h : CommonMetric M m b ρ)
    (outside : ∀ q, exterior R q = q → M q = s • q) (x : Lattice) :
    let y := atAmplitude 20 x - ρ • x
    0 ≤ (m + b) * ⟪x, y⟫_ℝ + (b - m) * restrictedMass R x y +
      (2 * s - (m + b)) * ⟪exterior R x, y⟫_ℝ := by
  intro y
  have flip : checker y = atAmplitude (-20) (checker x) - ρ • checker x := by
    simp only [y, map_sub, checker_amplitude, map_smul]
  have pos : 0 ≤ ⟪M x, y⟫_ℝ := h.dissipation 20 (by norm_num) x
  have neg : 0 ≤ ⟪M (checker x), checker y⟫_ℝ := by
    rw [flip]
    exact h.dissipation (-20) (by norm_num) _
  have cut (u : Lattice) : inside R (checker u) = checker (inside R u) := by
    simp only [inside, sub_apply, id_apply, checker_cut, map_sub]
  have reflected := split_pair h outside (checker x) (checker y)
  rw [cut, cut, checker_cut, checker.inner_map_map, checker.inner_map_map] at reflected
  linarith only [pos, neg, split_pair h outside x y, reflected,
    retained_bound _ (centered_bound h) R x y]

private theorem normalize (h : CommonMetric M m b ρ) {c D : ℝ}
    (test : 0 ≤ (m + b) * c + (b - m) * D) :
    0 ≤ c + (b - m) / (m + b) * D := by
  have pos := add_pos h.positive (h.positive.trans_le h.ordered)
  rw [div_mul_eq_mul_div, add_div' _ _ _ pos.ne', le_div_iff₀ pos]
  linarith only [test]

/-- The exterior scalar equals the midpoint of the specified scale interval. -/
theorem CommonMetric.restricted_centered (h : CommonMetric M m b ρ)
    (outside : ∀ q, exterior R q = q → M q = ((m + b) / 2) • q) (x : Lattice) :
    let y := atAmplitude 20 x - ρ • x
    0 ≤ ⟪x, y⟫_ℝ + (b - m) / (m + b) * restrictedMass R x y := by
  intro y
  apply normalize h
  simpa only [show 2 * ((m + b) / 2) - (m + b) = 0 by ring, zero_mul, add_zero]
    using h.restricted_signed outside x

/-- In normalized coordinates a centered correction vanishes on the exterior. -/
theorem CommonMetric.restricted_identity {δ : ℝ} (h : CommonMetric M (1 - δ) (1 + δ) ρ)
    (outside : ∀ q, exterior R q = q → M q = q) (x : Lattice) :
    let y := atAmplitude 20 x - ρ • x
    0 ≤ ⟪x, y⟫_ℝ + δ * restrictedMass R x y := by
  have bound := h.restricted_centered (R := R) (by
    rw [show (1 - δ + (1 + δ)) / 2 = 1 by ring]
    simpa only [one_smul] using outside) x
  rwa [show (1 + δ - (1 - δ)) / (1 - δ + (1 + δ)) = δ by ring] at bound

/-- A free exterior scalar costs the absolute exterior trace once. -/
theorem CommonMetric.restricted_scalar (h : CommonMetric M m b ρ)
    (outside : ∀ q, exterior R q = q → M q = s • q) (x : Lattice) :
    let y := atAmplitude 20 x - ρ • x
    0 ≤ ⟪x, y⟫_ℝ + (b - m) / (m + b) * (restrictedMass R x y + |⟪exterior R x, y⟫_ℝ|) := by
  intro y
  have charge : (2 * s - (m + b)) * ⟪exterior R x, y⟫_ℝ ≤
      (b - m) * |⟪exterior R x, y⟫_ℝ| := by
    by_cases hx : exterior R x = 0
    · simp [hx]
    have pos := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have scale := h.scale (exterior R x)
    rw [outside _ (exterior_idem R x), real_inner_smul_left, real_inner_self_eq_norm_sq] at scale
    have hs : |2 * s - (m + b)| ≤ b - m := by
      rw [abs_le]
      constructor <;> linarith only [le_of_mul_le_mul_right scale.1 pos,
        le_of_mul_le_mul_right scale.2 pos]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  apply normalize h
  linarith only [h.restricted_signed outside x, charge]

/-- Convert either restriction test using an upper enclosure for its mass. -/
theorem CommonMetric.restricted_conversion (h : CommonMetric M m b ρ) {c D U q : ℝ}
    (test : 0 ≤ c + (b - m) / (m + b) * D) (bound : D ≤ U) (hu : 0 ≤ U)
    (strict : c + (q ^ 2 - 1) / (q ^ 2 + 1) * U < 0) : q < Real.sqrt (b / m) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ h.positive]
  by_contra! hq
  have pos := add_pos h.positive (h.positive.trans_le h.ordered)
  have le : (b - m) / (m + b) ≤ (q ^ 2 - 1) / (q ^ 2 + 1) := by
    rw [div_le_div_iff₀ pos (by positivity)]
    linarith only [hq]
  exact strict.not_ge (test.trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left bound (div_nonneg (sub_nonneg.mpr h.ordered) pos.le)).trans
      (mul_le_mul_of_nonneg_right le hu)) _))

/-- Two sites with weights 3/2 and 1/2. Erasing the exterior term fails for
this pair and its reflection. The pair is independent of the drift. -/
theorem exterior_charge_control :
    let A : Op := (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ Lattice - exterior 0
    ∃ x y : Lattice, 0 < ⟪A x, y⟫_ℝ ∧ 0 < ⟪A (checker x), checker y⟫_ℝ ∧
      ⟪x, y⟫_ℝ + 1 / 2 * restrictedMass 0 x y < 0 := by
  intro A
  let e (k : Wave) : Lattice := lp.single 2 k (EuclideanSpace.single 0 1)
  have unit (k : Wave) : ‖e k‖ = 1 := by
    unfold e
    rw [lp.norm_single (by norm_num), PiLp.norm_single, norm_one]
  have hu : exterior 0 (e 0) = 0 := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    by_cases hk : k = 0
    · simp [hk]
    · unfold e
      rw [lp.single_apply_ne _ _ _ hk]
      simp
  have hv : exterior 0 (e 1) = e 1 := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    by_cases hk : k = 1
    · simp [hk]
    · unfold e
      rw [lp.single_apply_ne _ _ _ hk]
      simp
  let x := e 0 + e 1
  let y := e 0 - (2 : ℝ) • e 1
  have tail : exterior 0 x = e 1 := by simp [x, hu, hv]
  have orth := supported_inner hv hu
  have rev : ⟪e 0, e 1⟫_ℝ = 0 := by rw [real_inner_comm, orth]
  have c : ⟪x, y⟫_ℝ = -1 := by
    norm_num [x, y, inner_add_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, unit, orth, rev]
  have test : 0 < ⟪A x, y⟫_ℝ := by
    unfold A
    rw [sub_apply, smul_apply, id_apply, tail,
      inner_sub_left, real_inner_smul_left, c]
    norm_num [y, inner_sub_right, real_inner_smul_right, orth, real_inner_self_eq_norm_sq, unit]
  refine ⟨x, y, test, ?_, ?_⟩
  · have flip : A (checker x) = checker (A x) := by
      simp only [A, sub_apply, smul_apply, id_apply, checker_cut, map_sub, map_smul]
    rwa [flip, checker.inner_map_map]
  have px : inside 0 x = e 0 := by simp [inside, tail, x]
  have py : inside 0 y = e 0 := by simp [inside, y, hu, hv]
  rw [c, restrictedMass, retainedEven, retainedEven, retainedOdd, retainedOdd, px, py,
    ← sq, ← sq, norm_smul, norm_smul, mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real,
    checker.norm_map, unit, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_signed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_centered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_centered

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_identity

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_scalar

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_conversion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.restricted_conversion

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.exterior_charge_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.exterior_charge_control
