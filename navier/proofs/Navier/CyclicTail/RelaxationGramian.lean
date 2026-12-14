import Navier.Analysis.MidpointHistory
import Navier.CyclicTail.Parity
import Navier.CyclicTail.CubeProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A common Lyapunov metric from one finite midpoint history

Use a left inverse of the *shifted* midpoint denominator. Its finite stage
Gramian has a terminal defect, with no steady inverse hypothesis. For opposite
drifts only the checkerboard-odd part of that defect needs to be bounded.
The history is finite in time. A second test for a spatially compressed
metric charges both directed crossings through one exterior norm.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap Navier.Analysis.Relaxation

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- The sum instead of the arithmetic mean keeps all bounds division-free. -/
def pool (M : Op) : Op :=
  M + (adjoint checker.toContinuousLinearMap).comp (M.comp checker.toContinuousLinearMap)

theorem pool_pair (M : Op) (x y : Lattice) :
    ⟪pool M x, y⟫_ℝ = ⟪M x, y⟫_ℝ + ⟪M (checker x), checker y⟫_ℝ := by
  rw [pool, add_apply, inner_add_left, comp_apply, adjoint_inner_left]
  rfl

theorem pool_selfAdjoint (M : Op) (hM : IsSelfAdjoint M) : IsSelfAdjoint (pool M) := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hM ⊢
  intro x y
  rw [pool_pair, real_inner_comm _ x, pool_pair, hM y x, hM (checker y) (checker x),
    real_inner_comm (M x), real_inner_comm (M (checker x))]

theorem pool_bounds {M : Op} {m b : ℝ}
    (h : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (x : Lattice) :
    2 * m * ‖x‖ ^ 2 ≤ ⟪pool M x, x⟫_ℝ ∧ ⟪pool M x, x⟫_ℝ ≤ 2 * b * ‖x‖ ^ 2 := by
  have hc := h (checker x)
  rw [checker.norm_map] at hc
  rw [pool_pair]
  constructor <;> linarith only [h x, hc]

/-- Pairing against the generator after subtracting the desired decay rate. -/
def slack (M : Op) (ρ a : ℝ) (x : Lattice) : ℝ :=
  ⟪M x, atAmplitude a x - ρ • x⟫_ℝ

private theorem affine (M : Op) (ρ a : ℝ) (x : Lattice) :
    slack M ρ a x = (1 - ρ) * ⟪M x, x⟫_ℝ + a / 6 * ⟪M x, drift x⟫_ℝ := by
  simp only [slack, atAmplitude, add_apply, id_apply, smul_apply, inner_sub_right,
    inner_add_right, real_inner_smul_right]
  ring

theorem pool_balance (M : Op) (ρ a : ℝ) (x : Lattice) :
    slack (pool M) ρ a x = slack M ρ a x - slack M ρ a (checker x) +
      2 * (1 - ρ) * ⟪M (checker x), checker x⟫_ℝ := by
  rw [affine, pool_pair, pool_pair, affine, affine, anticommute, inner_neg_right]
  ring

/-- An exact odd-residual test. One endpoint suffices, with arbitrary
checkerboard-even forcing cancelling from the right hand side. -/
theorem common_iff (M : Op) (ρ δ : ℝ) :
    (∀ a : ℝ, |a| ≤ 20 → ∀ x, δ * ‖x‖ ^ 2 ≤ slack (pool M) ρ a x) ↔
    ∀ x, slack M ρ 20 (checker x) - slack M ρ 20 x + δ * ‖x‖ ^ 2 ≤
      2 * (1 - ρ) * ⟪M (checker x), checker x⟫_ℝ := by
  constructor
  · intro h x
    have b := h 20 (by norm_num) x
    rw [pool_balance] at b
    linarith only [b]
  · intro h a ha x
    have plus (y : Lattice) : δ * ‖y‖ ^ 2 ≤ slack (pool M) ρ 20 y := by
      rw [pool_balance]
      linarith only [h y]
    have minus := plus (checker x)
    rw [checker.norm_map, affine, pool_pair, pool_pair, checker_checker, anticommute,
      inner_neg_right, map_neg, checker_checker, inner_neg_right] at minus
    have pos := plus x
    rw [affine, pool_pair, pool_pair] at pos ⊢
    have h₁ := mul_le_mul_of_nonneg_left pos (sub_nonneg.mpr (abs_le.mp ha).1)
    have h₂ := mul_le_mul_of_nonneg_left minus (sub_nonneg.mpr (abs_le.mp ha).2)
    linarith only [h₁, h₂]

/-- Testing the odd part of the terminal square can be strictly cheaper than
demanding small terminal norm. No assumption on intermediate amplification. -/
theorem terminal_iff {R : Op} {ρ t : ℝ} (ht : 0 < t)
    (solve : ∀ x, R (x + t • (atAmplitude 20 x - ρ • x)) = x) (n : ℕ) (δ : ℝ) :
    (∀ a : ℝ, |a| ≤ 20 → ∀ x, δ * ‖x‖ ^ 2 ≤ slack (pool (history R n)) ρ a x) ↔
    ∀ x, ‖(step R ^ n) x‖ ^ 2 - ‖(step R ^ n) (checker x)‖ ^ 2 +
      4 * t * δ * ‖x‖ ^ 2 ≤
      8 * t * (1 - ρ) * ⟪history R n (checker x), checker x⟫_ℝ := by
  rw [common_iff]
  refine forall_congr' fun x => ?_
  have bal (y : Lattice) :
      4 * t * slack (history R n) ρ 20 y = ‖y‖ ^ 2 - ‖(step R ^ n) y‖ ^ 2 :=
    history_balance n _ _ (solve y)
  have neg := bal (checker x)
  rw [checker.norm_map] at neg
  rw [← mul_le_mul_iff_right₀ (show 0 < 4 * t by positivity)]
  constructor <;> intro h <;> linarith only [h, neg, bal x]

/-- A sufficient power test, with a reserve δ for independent errors. For
m > 0, the condition number is at most b / m even after pooling both signs. -/
theorem power_certificate {R : Op} {ρ t m b δ : ℝ} {n : ℕ}
    (ht : 0 < t) (hρ : ρ ≤ 1) (hn : 0 < n)
    (solve : ∀ x, R (x + t • (atAmplitude 20 x - ρ • x)) = x)
    (low : ∀ x, m * ‖x‖ ^ 2 ≤ ‖R x‖ ^ 2)
    (high : (∑ j ∈ Finset.range n, ‖step R ^ j * R‖ ^ 2) ≤ b)
    (terminal : ‖step R ^ n‖ ^ 2 + 4 * t * δ ≤ 8 * t * (1 - ρ) * m) :
    let M := pool (history R n)
    IsSelfAdjoint M ∧
    (∀ x, 2 * m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ 2 * b * ‖x‖ ^ 2) ∧
    ∀ a : ℝ, |a| ≤ 20 → ∀ x, δ * ‖x‖ ^ 2 ≤ slack M ρ a x := by
  have lower (x : Lattice) := (low x).trans (history_bounds R n hn x).1
  refine ⟨pool_selfAdjoint _ (history_selfAdjoint R n), pool_bounds (fun x =>
    ⟨lower x, (history_bounds R n hn x).2.trans
      (mul_le_mul_of_nonneg_right high (sq_nonneg _))⟩), (terminal_iff ht solve n δ).mpr ?_⟩
  intro x
  have h := lower (checker x)
  rw [checker.norm_map] at h
  have u := pow_le_pow_left₀ (norm_nonneg _) ((step R ^ n).le_opNorm x) 2
  rw [mul_pow] at u
  linarith only [u, sq_nonneg ‖(step R ^ n) (checker x)‖,
    mul_le_mul_of_nonneg_right terminal (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * t * (1 - ρ) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hρ))]

/-- One conversion to the original norm, even for a varying amplitude.
This version assumes a classical trajectory on the indicated interval. -/
theorem trajectory_bound {M : Op} {m b ρ T : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hM : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (decay : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack M ρ a x)
    (hT : 0 ≤ T) (a : ℝ → ℝ) (x : ℝ → Lattice)
    (ha : ∀ t ∈ Set.Icc 0 T, |a t| ≤ 20)
    (ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (-(atAmplitude (a t) (x t))) t) :
    ‖x T‖ ≤ Real.sqrt (b / m) * Real.exp (-(ρ * T)) * ‖x 0‖ := by
  let f (t : ℝ) := Real.exp (2 * ρ * t) * ⟪M (x t), x t⟫_ℝ
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hM
  have d (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt f (-2 * Real.exp (2 * ρ * t) * slack M ρ (a t) (x t)) t := by
    have dx := ode t ht
    have de := (M.hasFDerivAt.comp_hasDerivAt t dx).inner ℝ dx
    have dw := ((hasDerivAt_id' t).const_mul (2 * ρ)).exp
    refine (dw.fun_mul de).congr_deriv ?_
    simp only [Function.comp_apply, map_neg, inner_neg_left, inner_neg_right, slack,
      inner_sub_right, real_inner_smul_right, hM (atAmplitude (a t) (x t)),
      real_inner_comm (M (x t)) (atAmplitude (a t) (x t))]
    ring
  have mono : AntitoneOn f (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(d t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by have := Real.exp_pos (2 * ρ * t); linarith)
          (decay _ (ha t (interior_subset ht)) _))
  have e := mono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [f, mul_zero, Real.exp_zero, one_mul] at e
  have k := (mul_le_mul_of_nonneg_left (scale (x T)).1
    (Real.exp_pos (2 * ρ * T)).le).trans (e.trans (scale (x 0)).2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hb hm.le),
    ← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg, Real.exp_neg, ← mul_assoc (2 : ℝ)]
  apply le_of_mul_le_mul_left _ (show 0 < m * Real.exp (2 * ρ * T) by positivity)
  exact le_trans (by linarith only [k] :
    m * Real.exp (2 * ρ * T) * ‖x T‖ ^ 2 ≤ b * ‖x 0‖ ^ 2) (le_of_eq (by field_simp))

theorem semigroup_bound {M : Op} {m b ρ T a : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hM : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (decay : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack M ρ a x)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  refine opNorm_le_bound _ (by positivity) fun y => ?_
  let x (t : ℝ) := NormedSpace.exp (t • (-atAmplitude a)) y
  have ode (t : ℝ) (_ : t ∈ Set.Icc 0 T) :
      HasDerivAt x (-(atAmplitude a (x t))) t := by
    simpa [x, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' (-atAmplitude a) t).clm_apply (hasDerivAt_const t y)
  have h := trajectory_bound hm hb hM scale decay hT (fun _ => a) x (fun _ _ => ha) ode
  rw [show x 0 = y by unfold x; rw [zero_smul, NormedSpace.exp_zero]; rfl] at h
  exact h

private theorem exterior_checker (N : ℕ) (x : Lattice) :
    exterior N (checker x) = checker (exterior N x) := by
  apply lp.ext
  funext k
  simp only [exterior_apply, checker_apply]
  split <;> simp

private theorem pool_tail {M : Op} {N : ℕ}
    (outside : ∀ q, exterior N q = q → M q = q) (q : Lattice) (hq : exterior N q = q) :
    pool M q = (2 : ℝ) • q := by
  have hc : exterior N (checker q) = checker q := by rw [exterior_checker, hq]
  apply ext_inner_right ℝ
  intro y
  rw [pool_pair, outside _ hq, outside _ hc, checker.inner_map_map, real_inner_smul_left]
  ring

/-- Twice the unscaled off-diagonal column of the pooled Lyapunov form.
The adjoint acts on the weighted interior, the forward operator on the input. -/
def crossing (N : ℕ) (M : Op) (p : Lattice) : Lattice :=
  exterior N (adjoint (atAmplitude 20) (pool M p) + (2 : ℝ) • atAmplitude 20 p)

theorem split_slack {N : ℕ} {M : Op} (hM : IsSelfAdjoint M)
    (outside : ∀ q, exterior N q = q → M q = q) (ρ : ℝ)
    {p q : Lattice} (hp : exterior N p = 0) (hq : exterior N q = q) :
    slack (pool M) ρ 20 (p + q) =
      slack (pool M) ρ 20 p + ⟪crossing N M p, q⟫_ℝ +
      2 * ⟪q, atAmplitude 20 q - ρ • q⟫_ℝ := by
  have hs := pool_selfAdjoint M hM
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
  have ortho := supported_inner hq hp
  have vanish : ⟪pool M p, q⟫_ℝ = 0 := by
    rw [hs, pool_tail outside q hq, real_inner_smul_right, real_inner_comm, ortho, mul_zero]
  rw [crossing, exterior_inner, hq, inner_add_left, adjoint_inner_left, real_inner_smul_left,
    real_inner_comm q (atAmplitude 20 p)]
  simp only [slack, map_add, pool_tail outside q hq, smul_add, inner_add_left, inner_sub_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, ortho, vanish]
  ring

/-- A finite odd-residual test with a scalar exterior floor d. The metric is
identity on the exterior before pooling. With a nearest-neighbor stencil the
crossing lives on the first omitted layer. -/
theorem cube_certificate {N : ℕ} {M : Op} {ρ d : ℝ} (hd : 0 < d)
    (hM : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (tail : ∀ q, exterior N q = q → d * ‖q‖ ^ 2 ≤ ⟪q, atAmplitude 20 q - ρ • q⟫_ℝ)
    (core : ∀ p, exterior N p = 0 →
      slack M ρ 20 (checker p) - slack M ρ 20 p + ‖crossing N M p‖ ^ 2 / (8 * d) ≤
        2 * (1 - ρ) * ⟪M (checker p), checker p⟫_ℝ) :
    ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack (pool M) ρ a x := by
  suffices pos : ∀ x, 0 ≤ slack (pool M) ρ 20 x by
    have h := (common_iff M ρ 0).mpr (fun x => by
      have e := pos x
      rw [pool_balance] at e
      linarith only [e])
    simpa only [zero_mul] using h
  intro x
  let p := inside N x
  let q := exterior N x
  have hp : exterior N p = 0 := by simp [p, inside, exterior_idem]
  have hq : exterior N q = q := exterior_idem N x
  have cross : -(‖crossing N M p‖ * ‖q‖) ≤ ⟪crossing N M p, q⟫_ℝ :=
    (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have cost : ‖crossing N M p‖ * ‖q‖ - 2 * d * ‖q‖ ^ 2 ≤
      ‖crossing N M p‖ ^ 2 / (8 * d) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * d)]
    linarith only [sq_nonneg (‖crossing N M p‖ - 4 * d * ‖q‖)]
  rw [show x = p + q by simp [p, q, inside], split_slack hM outside ρ hp hq, pool_balance]
  linarith only [core p hp, tail q hq, cross, cost]

/-- Extend the retained Gramian by identity. The freely chosen weight w
sets the interior scale against the fixed exterior. -/
def cubeMetric (N n : ℕ) (w : ℝ) (R : Op) : Op := w • history R n + exterior N

theorem cubeMetric_selfAdjoint (N n : ℕ) (w : ℝ) (R : Op) :
    IsSelfAdjoint (cubeMetric N n w R) := by
  have hs := history_selfAdjoint R n
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs ⊢
  intro x y
  simp only [cubeMetric, add_apply, smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hs, exterior_inner]

theorem cubeMetric_outside {N : ℕ} {R : Op}
    (cut : ∀ q, exterior N q = q → R q = 0) (n : ℕ) (w : ℝ)
    (q : Lattice) (hq : exterior N q = q) : cubeMetric N n w R q = q := by
  apply ext_inner_right ℝ
  intro y
  simp [cubeMetric, inner_add_left, real_inner_smul_left, history_pair, hq, cut q hq]

/-- A finite midpoint solve on the retained block suffices. The solve need
only read the retained part of its input, so the omitted rows of H are
charged exclusively by the crossing and the exterior floor. The metric scale
bounds, needed for an overshoot estimate, remain a separate test. -/
theorem cube_history_certificate {N : ℕ} {R : Op} {ρ d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (n : ℕ) (w : ℝ)
    (cut : ∀ q, exterior N q = q → R q = 0)
    (solve : ∀ p, exterior N p = 0 → R (p + t • (atAmplitude 20 p - ρ • p)) = p)
    (tail : ∀ q, exterior N q = q → d * ‖q‖ ^ 2 ≤ ⟪q, atAmplitude 20 q - ρ • q⟫_ℝ)
    (core : ∀ p, exterior N p = 0 →
      w * (‖(step R ^ n) p‖ ^ 2 - ‖(step R ^ n) (checker p)‖ ^ 2) +
        4 * t * (‖crossing N (cubeMetric N n w R) p‖ ^ 2 / (8 * d)) ≤
        8 * t * (1 - ρ) * ⟪cubeMetric N n w R (checker p), checker p⟫_ℝ) :
    ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack (pool (cubeMetric N n w R)) ρ a x := by
  refine cube_certificate hd (cubeMetric_selfAdjoint _ _ _ _) (cubeMetric_outside cut n w)
    tail ?_
  intro p hp
  have bal (v : Lattice) (hv : exterior N v = 0) :
      4 * t * slack (cubeMetric N n w R) ρ 20 v =
        w * (‖v‖ ^ 2 - ‖(step R ^ n) v‖ ^ 2) := by
    rw [slack, cubeMetric, add_apply, hv, add_zero, smul_apply, real_inner_smul_left,
      ← history_balance n _ _ (solve v hv)]
    ring
  have neg := bal (checker p) (by rw [exterior_checker, hp, map_zero])
  rw [checker.norm_map] at neg
  apply le_of_mul_le_mul_left _ (show 0 < 4 * t by positivity)
  linarith only [bal p hp, neg, core p hp]

/-- Testing scale on the retained vectors suffices. The two bounds must
straddle the exterior scale one. Pooling doubles both. -/
theorem cube_scale {N : ℕ} {M : Op} {m b : ℝ}
    (hM : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (hm : m ≤ 1) (hb : 1 ≤ b)
    (core : ∀ p, exterior N p = 0 →
      m * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧ ⟪M p, p⟫_ℝ ≤ b * ‖p‖ ^ 2) :
    ∀ x, 2 * m * ‖x‖ ^ 2 ≤ ⟪pool M x, x⟫_ℝ ∧ ⟪pool M x, x⟫_ℝ ≤ 2 * b * ‖x‖ ^ 2 := by
  apply pool_bounds
  intro x
  let p := inside N x
  let q := exterior N x
  have hp : exterior N p = 0 := by simp [p, inside, exterior_idem]
  have hq : exterior N q = q := exterior_idem N x
  have qp := supported_inner hq hp
  have pq : ⟪p, q⟫_ℝ = 0 := by rw [real_inner_comm, qp]
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hM
  rw [show x = p + q by simp [p, q, inside], map_add, norm_add_sq_real, pq,
    inner_add_left, inner_add_right, inner_add_right, hM p q, outside q hq, pq, qp,
    real_inner_self_eq_norm_sq]
  constructor <;> linarith only [core p hp, mul_le_mul_of_nonneg_right hm (sq_nonneg ‖q‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖q‖)]

/-- Converting back to the original norm cancels the common factor of two. -/
theorem pooled_semigroup_bound {N : ℕ} {M : Op} {m b ρ T a : ℝ}
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (scale : ∀ p, exterior N p = 0 →
      m * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧
      ⟪M p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (decay : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack (pool M) ρ a x)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  have bounds := cube_scale hs outside hm' hb scale
  have total := semigroup_bound (by positivity : 0 < 2 * m)
    (by linarith only [hb] : 0 ≤ 2 * b) (pool_selfAdjoint _ hs) bounds decay hT ha
  rwa [mul_div_mul_left b m (by norm_num : (2 : ℝ) ≠ 0)] at total

/-- Close the finite certificate with the bounds on the retained metric.
The dissipation premise is supplied by `cube_history_certificate`. -/
theorem cube_semigroup_bound {N n : ℕ} {R : Op} {w m b ρ T a : ℝ}
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (cut : ∀ q, exterior N q = q → R q = 0)
    (scale : ∀ p, exterior N p = 0 →
      m * ‖p‖ ^ 2 ≤ ⟪cubeMetric N n w R p, p⟫_ℝ ∧
      ⟪cubeMetric N n w R p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (decay : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack (pool (cubeMetric N n w R)) ρ a x)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  exact pooled_semigroup_bound hm hm' hb (cubeMetric_selfAdjoint N n w R)
    (cubeMetric_outside cut n w) scale decay hT ha

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pool_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pool_pair

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pool_selfAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pool_selfAdjoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pool_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pool_bounds

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pool_balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pool_balance

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.common_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.common_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.terminal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.terminal_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.power_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.power_certificate

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.trajectory_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.trajectory_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.semigroup_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.semigroup_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.split_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.split_slack

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.cube_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.cube_certificate

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.cubeMetric_selfAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.cubeMetric_selfAdjoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.cubeMetric_outside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.cubeMetric_outside

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.cube_history_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.cube_history_certificate

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.cube_scale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.cube_scale

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pooled_semigroup_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pooled_semigroup_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.cube_semigroup_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.cube_semigroup_bound
