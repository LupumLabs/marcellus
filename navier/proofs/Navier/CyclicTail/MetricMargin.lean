import Navier.CyclicTail.RelaxationCommutator

/-!
#. A physical Schur margin gives a strict common metric

All finite inequalities below are inputs. The exterior estimate for cuts at
or beyond five comes from the lattice stencil. No pivot is used as a bound
on a Rayleigh quotient.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- The two directed contributions to the off-diagonal block of the
symmetric dissipation. Only the adjoint contribution takes a weighted input. -/
def halfCrossing (N : ℕ) (M : Op) (p : Lattice) : Lattice :=
  (1 / 2 : ℝ) • exterior N (adjoint (atAmplitude 20) (M p) + atAmplitude 20 p)

private theorem split_half {N : ℕ} {M : Op} (hs : IsSelfAdjoint M)
    (outside : ∀ q, exterior N q = q → M q = q) (ρ : ℝ)
    {p q : Lattice} (hp : exterior N p = 0) (hq : exterior N q = q) :
    slack M ρ 20 (p + q) = slack M ρ 20 p + 2 * ⟪halfCrossing N M p, q⟫_ℝ +
      ⟪q, atAmplitude 20 q - ρ • q⟫_ℝ := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
  have ortho := supported_inner hq hp
  have vanish : ⟪M p, q⟫_ℝ = 0 := by
    rw [hs, outside q hq, real_inner_comm, ortho]
  rw [halfCrossing, real_inner_smul_left, exterior_inner, hq, inner_add_left,
    adjoint_inner_left, real_inner_comm q (atAmplitude 20 p)]
  simp only [slack, map_add, outside q hq, smul_add, inner_add_left, inner_sub_right,
    inner_add_right, real_inner_smul_right, ortho, vanish]
  ring

/-- Norm estimate for the inverse of the triangular change of variables
`(p,q) ↦ (p,q+z)`, with `‖z‖ ≤ r * ‖p‖` and `z` exterior. -/
private theorem triangular {N : ℕ} {p q z : Lattice} {r : ℝ}
    (hp : exterior N p = 0) (hq : exterior N q = q) (hz : exterior N z = z)
    (hr : 0 ≤ r) (h : ‖z‖ ≤ r * ‖p‖) :
    ‖p + q‖ ^ 2 ≤ (1 + r) ^ 2 * (‖p‖ ^ 2 + ‖q + z‖ ^ 2) := by
  have hy : exterior N (q + z) = q + z := by rw [map_add, hq, hz]
  have e : ‖p + (q + z)‖ ^ 2 = ‖p‖ ^ 2 + ‖q + z‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm, supported_inner hy hp]
    ring
  have hp' : ‖p‖ ≤ ‖p + (q + z)‖ :=
    le_of_sq_le_sq (by rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have b : ‖p + q‖ ≤ (1 + r) * ‖p + (q + z)‖ := by
    have t := norm_sub_le (p + (q + z)) z
    rw [← add_assoc, add_sub_cancel_right, add_assoc] at t
    rw [add_mul, one_mul]
    exact t.trans (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left hp' hr)))
  rw [← e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) b 2

/-- T10 at the positive endpoint. A physical retained slack after the
crossing penalty controls the entire infinite-dimensional quadratic form. -/
theorem schur_margin_endpoint {N : ℕ} {M : Op} {ρ d μ g : ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (hg : 0 ≤ g)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (tail : ∀ q, exterior N q = q → d * ‖q‖ ^ 2 ≤ ⟪q, atAmplitude 20 q - ρ • q⟫_ℝ)
    (core : ∀ p, exterior N p = 0 →
      μ * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / d ≤ slack M ρ 20 p)
    (bound : ∀ p, exterior N p = 0 → ‖halfCrossing N M p‖ ≤ g * ‖p‖)
    (x : Lattice) :
    min μ d / (1 + g / d) ^ 2 * ‖x‖ ^ 2 ≤ slack M ρ 20 x := by
  let p := inside N x
  let q := exterior N x
  let t := halfCrossing N M p
  let z := (1 / d) • t
  have hp : exterior N p = 0 := by simp [p, inside, exterior_idem]
  have hq : exterior N q = q := exterior_idem N x
  have hz : exterior N z = z := by simp only [z, t, halfCrossing, map_smul, exterior_idem]
  have h : ‖z‖ ≤ g / d * ‖p‖ := by
    rw [show z = (1 / d) • t from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (bound p hp) (by positivity : 0 ≤ 1 / d)).trans_eq
      (by ring)
  have sq : d * ‖q + z‖ ^ 2 = ‖t‖ ^ 2 / d + 2 * ⟪t, q⟫_ℝ + d * ‖q‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm, show z = (1 / d) • t from rfl,
      real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  rw [show x = p + q by simp [p, q, inside], split_half hs outside ρ hp hq]
  calc
    _ ≤ min μ d * (‖p‖ ^ 2 + ‖q + z‖ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (1 + g / d) ^ 2)]
      exact (mul_le_mul_of_nonneg_left (triangular hp hq hz (by positivity) h)
        (le_min hμ.le hd.le)).trans_eq (by ring)
    _ ≤ μ * ‖p‖ ^ 2 + d * ‖q + z‖ ^ 2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ _ := by
      rw [sq]
      unfold t
      linarith only [core p hp, tail q hq]

/-- The finite exterior-first test need only see the first omitted layer.
The minimizing exterior vector is supported there by nearest-neighbor transport. -/
theorem schur_margin_of_shell {N : ℕ} {M : Op} {ρ d μ : ℝ} (hd : 0 < d)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (block : ∀ p, exterior N p = 0 → ∀ q, exterior N q = q → exterior (N + 1) q = 0 →
      μ * ‖p‖ ^ 2 ≤ slack M ρ 20 p + 2 * ⟪halfCrossing N M p, q⟫_ℝ + d * ‖q‖ ^ 2)
    (p : Lattice) (hp : exterior N p = 0) :
    μ * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / d ≤ slack M ρ 20 p := by
  have hMp : exterior N (M p) = 0 := by
    rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
    apply ext_inner_right ℝ
    intro y
    rw [exterior_inner, hs, outside _ (exterior_idem N y), ← exterior_inner, hp]
  let t := halfCrossing N M p
  have ht : exterior (N + 1) t = 0 := by
    unfold t halfCrossing
    rw [map_smul, show ∀ x, exterior (N + 1) (exterior N x) = exterior (N + 1) x from by
      intro x
      apply ext_inner_right ℝ
      intro y
      rw [exterior_inner, exterior_inner N, exterior_nested (Nat.le_succ N), exterior_inner]]
    rw [map_add, (amplitude_support 20 hMp).2, (amplitude_support 20 hp).1, add_zero, smul_zero]
  have h := block p hp ((-(1 / d)) • t)
    (by simp only [t, halfCrossing, map_smul, exterior_idem]) (by rw [map_smul, ht, smul_zero])
  have cost : 2 * ⟪t, (-(1 / d)) • t⟫_ℝ + d * ‖(-(1 / d)) • t‖ ^ 2 = -(‖t‖ ^ 2 / d) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  unfold t at cost h
  linarith only [h, cost]

private theorem even_pool {M : Op} (comm : ∀ p, M (checker p) = checker (M p))
    (p : Lattice) : pool M p = (2 : ℝ) • M p := by
  apply ext_inner_right ℝ
  intro y
  rw [pool_pair, comm, checker.inner_map_map, real_inner_smul_left]
  ring

/-- Checkerboard symmetry and affine interpolation preserve the margin. -/
theorem even_margin {M : Op} {ρ γ : ℝ}
    (comm : ∀ p, M (checker p) = checker (M p))
    (pos : ∀ x, γ * ‖x‖ ^ 2 ≤ slack M ρ 20 x) :
    ∀ a : ℝ, |a| ≤ 20 → ∀ x, γ * ‖x‖ ^ 2 ≤ slack M ρ a x := by
  have twice (a : ℝ) (x : Lattice) : slack (pool M) ρ a x = 2 * slack M ρ a x := by
    rw [slack, even_pool comm, real_inner_smul_left, slack]
  have h := (common_iff M ρ (2 * γ)).mpr (fun x => by
    have e := pool_balance M ρ 20 x
    rw [twice] at e
    linarith only [pos x, e])
  intro a ha x
  have b := h a ha x
  rw [twice] at b
  linarith only [b]

/-- The constants T10, conditional on the retained tests and
crossing bound at a common cut. The exterior floor is proved for any N ≥ 5.
The remaining margin at the faster rate is in the original lattice norm. -/
theorem shear_metric_strict {N : ℕ} {M : Op} (hN : 5 ≤ N)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (scale : ∀ p, exterior N p = 0 →
      (1 - 70261 / 2500000) * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧
      ⟪M p, p⟫_ℝ ≤ (1 + 70261 / 2500000) * ‖p‖ ^ 2)
    (core : ∀ p, exterior N p = 0 →
      1 / 10000000 * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / (157 / 300) ≤
        slack M (1 / 20) 20 p)
    (bound : ∀ p, exterior N p = 0 → ‖halfCrossing N M p‖ ≤ ‖p‖) :
    (∀ a : ℝ, |a| ≤ 20 → ∀ x, 24649 / 2088490000000 * ‖x‖ ^ 2 ≤ slack M (1 / 20) a x) ∧
    CommonMetric M (1 - 70261 / 2500000) (1 + 70261 / 2500000) (1 / 20 + 1 / 100000000) ∧
    (∀ a : ℝ, |a| ≤ 20 → ∀ x, 79428560411 / 52212250000000000000 * ‖x‖ ^ 2 ≤
      slack M (1 / 20 + 1 / 100000000) a x) := by
  have tail (q : Lattice) (hq : exterior N q = q) :
      157 / 300 * ‖q‖ ^ 2 ≤ ⟪q, atAmplitude 20 q - (1 / 20 : ℝ) • q⟫_ℝ := by
    have h5 := exterior_nested hN q
    rw [hq] at h5
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith only [StrongTest.exterior_floor (by norm_num : (0 : ℝ) ≤ 20) q h5]
  have margin : ∀ a : ℝ, |a| ≤ 20 → ∀ x,
      24649 / 2088490000000 * ‖x‖ ^ 2 ≤ slack M (1 / 20) a x := by
    apply even_margin comm
    intro x
    have e := schur_margin_endpoint (by norm_num : (0 : ℝ) < 157 / 300)
      (by norm_num : (0 : ℝ) < 1 / 10000000) (by norm_num : (0 : ℝ) ≤ 1)
      hs outside tail core (fun p hp => by rw [one_mul]; exact bound p hp) x
    rw [min_eq_left (by norm_num : (1 : ℝ) / 10000000 ≤ 157 / 300)] at e
    convert e using 2
    norm_num
  have full (x : Lattice) :
      (1 - 70261 / 2500000) * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧
      ⟪M x, x⟫_ℝ ≤ (1 + 70261 / 2500000) * ‖x‖ ^ 2 := by
    have h := cube_scale hs outside (by norm_num : (1 : ℝ) - 70261 / 2500000 ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1 + 70261 / 2500000) scale x
    rw [even_pool comm, real_inner_smul_left] at h
    constructor <;> linarith only [h]
  have faster : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 79428560411 / 52212250000000000000 * ‖x‖ ^ 2 ≤
      slack M (1 / 20 + 1 / 100000000) a x := by
    intro a ha x
    have h := margin a ha x
    simp only [slack, inner_sub_right, real_inner_smul_right] at h ⊢
    linarith only [h, (full x).2]
  refine ⟨margin, ⟨by norm_num, by norm_num, hs, full, ?_⟩, faster⟩
  intro a ha x
  exact le_trans (by positivity) (faster a ha x)

/-- For every proposed positive floor, some positive definite two-by-two
matrix with both elimination pivots equal to one violates that floor. The
quadratic form is `(x + b*y)^2 + y^2`, tested at `(-b,1)`. -/
theorem unit_pivots_no_uniform_margin {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c : ℝ, a = 1 ∧ c - b ^ 2 / a = 1 ∧
      (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ∧
      ∃ x y : ℝ, a * x ^ 2 + 2 * b * x * y + c * y ^ 2 < ε * (x ^ 2 + y ^ 2) := by
  let b := 1 / ε
  refine ⟨1, b, b ^ 2 + 1, rfl, by ring, ?_, -b, 1, ?_⟩
  · intro x y h
    by_cases hy : y = 0
    · subst y
      simpa using sq_pos_of_ne_zero (h.resolve_right (not_not.mpr rfl))
    · linarith only [sq_nonneg (x + b * y), sq_pos_of_ne_zero hy]
  · have h : 1 < ε * (b ^ 2 + 1) := by
      unfold b
      field_simp
      linarith only [sq_nonneg (ε - 1 / 2)]
    linarith only [h]

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.schur_margin_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.schur_margin_endpoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.schur_margin_of_shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.schur_margin_of_shell

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.even_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.even_margin

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.unit_pivots_no_uniform_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.unit_pivots_no_uniform_margin
