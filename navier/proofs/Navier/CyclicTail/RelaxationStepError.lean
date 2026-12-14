import Navier.CyclicTail.RelaxationStep

/-!
# A posteriori comparison with the continuous switched flow

The energy test in `RelaxationStep` can ignore a residual orthogonal to
the weighted stage. Accuracy cannot. Here the stage defect uses every row
of the shifted generator, and a quadratic reconstruction cancels the linear
variation in each step. Propagating the defects before taking their norms
pays for the metric conversion only once over the entire grid.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- The shifted generator multiplied by the half-step. -/
def halfGenerator (ρ a t : ℝ) : Op := t • (atAmplitude a - ρ • (1 : Op))

/-- Projection loss, full stage residual and curvature, all measured
in the original norm. No inverse or exponential is needed to evaluate it. -/
def midpointDefect (P : Op) (ρ a t : ℝ) (x z : Lattice) : ℝ :=
  let B := halfGenerator ρ a t
  ‖x - P x‖ + 2 * ‖z + B z - P x‖ + 2 / 3 * ‖B (B (z - P x))‖

variable {M W : Op} {m b ρ a t : ℝ}

private def Contracts (M W : Op) : Prop :=
  ∀ x, ⟪M (W x), W x⟫_ℝ ≤ ⟪M x, x⟫_ℝ

private theorem Contracts.bound (hw : Contracts M W) (h : CommonMetric M m b ρ)
    (x : Lattice) : ‖W x‖ ≤ Real.sqrt (b / m) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg h.upper h.positive.le), div_mul_eq_mul_div,
    le_div_iff₀ h.positive, mul_comm]
  exact (h.scale _).1.trans ((hw x).trans (h.scale x).2)

private theorem shifted_contracts (h : CommonMetric M m b ρ)
    (ha : |a| ≤ 20) (ht : 0 ≤ t) {s : ℝ} (hs : s ≤ 0) :
    Contracts M (NormedSpace.exp (s • halfGenerator ρ a t)) := by
  intro x
  let B := halfGenerator ρ a t
  let y (r : ℝ) := NormedSpace.exp (r • B) x
  have dy (r : ℝ) : HasDerivAt y (B (y r)) r := by
    simpa [y, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' B r).clm_apply (hasDerivAt_const r x)
  let E (r : ℝ) := ⟪M (y r), y r⟫_ℝ
  have dE (r : ℝ) : HasDerivAt E (2 * t * slack M ρ a (y r)) r := by
    refine ((M.hasFDerivAt.comp_hasDerivAt r (dy r)).inner ℝ (dy r)).congr_deriv ?_
    simp only [Function.comp_apply, h.symm (B (y r)), real_inner_comm (M (y r))]
    change ⟪M (y r), t • (atAmplitude a (y r) - ρ • y r)⟫_ℝ +
      ⟪M (y r), t • (atAmplitude a (y r) - ρ • y r)⟫_ℝ = _
    rw [real_inner_smul_right, slack]
    ring
  have inc : MonotoneOn E (Set.Icc s 0) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (dE r).continuousAt.continuousWithinAt)
      (fun r _ => (dE r).differentiableAt.differentiableWithinAt)
      (fun r _ => by
        rw [(dE r).deriv]
        exact mul_nonneg (by positivity) (h.dissipation a ha _))
  have atZero : E 0 = ⟪M x, x⟫_ℝ := by
    unfold E y
    rw [zero_smul, NormedSpace.exp_zero]
    rfl
  exact (inc (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs).trans_eq atZero

private theorem unshifted_flow (ρ a t : ℝ) :
    NormedSpace.exp ((2 * t) • (-atAmplitude a)) =
      Real.exp (-(2 * ρ * t)) • NormedSpace.exp ((-2 : ℝ) • halfGenerator ρ a t) := by
  let B := halfGenerator ρ a t
  let c := -(2 * ρ * t)
  have scalar : NormedSpace.exp (c • (1 : Op)) = Real.exp c • (1 : Op) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one, NormedSpace.algebraMap_exp_comm]
  have eq : (2 * t) • (-atAmplitude a) = c • (1 : Op) + (-2 : ℝ) • B := by
    unfold B halfGenerator c
    module
  have comm := ((Commute.one_left B).smul_left c).smul_right (-2 : ℝ)
  rw [eq, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) comm
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top]), scalar, smul_mul_assoc, one_mul]

/-- Reconstruct between p and 2z - p on the reference interval [0,2].
The correction vanishes at the endpoints and removes the linear defect. -/
private def arc (B : Op) (p z : Lattice) (s : ℝ) : Lattice :=
  p + s • (z - p) + (s * (2 - s) / 2) • B (z - p)

private theorem transported_arc (W B : Op) (p z : Lattice) (s : ℝ) :
    HasDerivAt (fun r : ℝ => W (NormedSpace.exp ((r - 2) • B) (arc B p z r)))
      (W (NormedSpace.exp ((s - 2) • B)
        (z + B z - p + (s * (2 - s) / 2) • B (B (z - p))))) s := by
  have ds := hasDerivAt_id' s
  have dc : HasDerivAt (fun r : ℝ => r * (2 - r) / 2) (1 - s) s := by
    refine ((ds.fun_mul (ds.const_sub 2)).div_const 2).congr_deriv ?_
    ring
  have dA : HasDerivAt (arc B p z) (z - p + (1 - s) • B (z - p)) s := by
    simpa only [one_smul] using!
      (((ds.smul_const (z - p)).const_add p).add (dc.smul_const (B (z - p))))
  have de := (hasDerivAt_exp_smul_const B (s - 2)).scomp s (ds.sub_const 2)
  refine (W.hasFDerivAt.comp_hasDerivAt s (de.clm_apply dA)).congr_deriv ?_
  simp only [Function.comp_apply, one_smul, mul_apply_eq_comp, ← map_add]
  congr 2
  simp only [arc, map_add, map_smul, map_sub]
  module

private theorem arc_difference (W B : Op) (p z : Lattice) {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ s : ℝ, s ≤ 0 → ∀ v, ‖W (NormedSpace.exp (s • B) v)‖ ≤ K * ‖v‖) :
    ‖W ((2 : ℝ) • z - p) - W (NormedSpace.exp ((-2 : ℝ) • B) p)‖ ≤
      K * (2 * ‖z + B z - p‖ + 2 / 3 * ‖B (B (z - p))‖) := by
  let F (s : ℝ) := W (NormedSpace.exp ((s - 2) • B) (arc B p z s))
  let G (s : ℝ) := K * (s * ‖z + B z - p‖ + (s ^ 2 / 2 - s ^ 3 / 6) * ‖B (B (z - p))‖)
  have dG (s : ℝ) : HasDerivAt G
      (K * (‖z + B z - p‖ + (s * (2 - s) / 2) * ‖B (B (z - p))‖)) s := by
    have ds := hasDerivAt_id' s
    have dp := ((ds.pow 2).div_const 2).sub ((ds.pow 3).div_const 6)
    refine (((ds.mul_const _).add (dp.mul_const _)).const_mul K).congr_deriv ?_
    ring
  have est : ∀ ⦃s⦄, s ∈ Set.Icc (0 : ℝ) 2 → ‖F s - F 0‖ ≤ G s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ => ((transported_arc W B p z s).sub_const (F 0)).continuousAt.continuousWithinAt)
      (fun s _ => ((transported_arc W B p z s).sub_const (F 0)).hasDerivWithinAt)
      (by simp [F, G]) dG ?_
    intro s hs
    have h₂ := sub_nonneg.mpr hs.2.le
    have h₀ := hs.1
    refine (bound (s - 2) (sub_nonpos.mpr hs.2.le) _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hK)
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ s * (2 - s) / 2 by positivity)]
  have eq₀ : F 0 = W (NormedSpace.exp ((-2 : ℝ) • B) p) := by simp [F, arc]
  have eq₂ : F 2 = W ((2 : ℝ) • z - p) := by
    unfold F arc
    rw [sub_self, zero_smul, NormedSpace.exp_zero, mul_zero, zero_div, zero_smul, add_zero]
    change W (p + (2 : ℝ) • (z - p)) = _
    congr 1
    module
  have e := est (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
  rw [eq₀, eq₂] at e
  exact e.trans_eq (by unfold G; ring)

private theorem local_error (h : CommonMetric M m b ρ) (hw : Contracts M W)
    (ha : |a| ≤ 20) (ht : 0 ≤ t) (P : Op) (x z v : Lattice) :
    ‖W (advance P ρ t x z - NormedSpace.exp ((2 * t) • (-atAmplitude a)) v)‖ ≤
      Real.exp (-(2 * ρ * t)) * (‖W (NormedSpace.exp ((-2 : ℝ) • halfGenerator ρ a t) (x - v))‖ +
        Real.sqrt (b / m) * midpointDefect P ρ a t x z) := by
  let B := halfGenerator ρ a t
  let S := NormedSpace.exp ((-2 : ℝ) • B)
  let K := Real.sqrt (b / m)
  have bound (s : ℝ) (hs : s ≤ 0) (w : Lattice) : ‖W (NormedSpace.exp (s • B) w)‖ ≤ K * ‖w‖ := by
    have hc : Contracts M (W.comp (NormedSpace.exp (s • B))) :=
      fun y => (hw _).trans (shifted_contracts h ha ht hs y)
    exact hc.bound h w
  have curve := arc_difference W B (P x) z (Real.sqrt_nonneg _) bound
  have drop : ‖W (S (P x)) - W (S x)‖ ≤ K * ‖x - P x‖ := by
    rw [norm_sub_rev, ← map_sub, ← map_sub]
    exact bound _ (by norm_num : (-2 : ℝ) ≤ 0) _
  rw [advance, unshifted_flow, smul_apply, ← smul_sub, map_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [map_sub W, map_sub S, map_sub W (S x) (S v)]
  have tri (u v w : Lattice) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  refine (tri _ (W (S x)) _).trans ?_
  have localBound := (tri (W ((2 : ℝ) • z - P x)) (W (S (P x))) (W (S x))).trans
    (add_le_add curve drop)
  unfold midpointDefect
  dsimp only [K, S, B] at localBound ⊢
  linarith only [localBound]

/-- Exact continuous evolution sampled at the grid nodes. On interval j
the amplitude is constant and the elapsed relaxation time is 2 τⱼ. -/
def sampledFlow (amp τ : ℕ → ℝ) (x : Lattice) : ℕ → Lattice
  | 0 => x
  | j + 1 => NormedSpace.exp ((2 * τ j) • (-atAmplitude (amp j))) (sampledFlow amp τ x j)

/-- Error to the actual continuous flow with the same piecewise constant
amplitudes. No exact solve or orthogonality is required. The norm conversion
is global. For positive ρ, older defects decay over subsequent intervals. -/
theorem CommonMetric.midpoint_error (h : CommonMetric M m b ρ)
    {n : ℕ} {proj : ℕ → Op} {amp τ : ℕ → ℝ} {u z : ℕ → Lattice}
    (x : Lattice) (ha : ∀ j < n, |amp j| ≤ 20) (ht : ∀ j < n, 0 ≤ τ j)
    (update : ∀ j < n, u (j + 1) = advance (proj j) ρ (τ j) (u j) (z j)) :
    ‖u n - sampledFlow amp τ x n‖ ≤
      Real.sqrt (b / m) * Real.exp (-(2 * ρ * ∑ j ∈ Finset.range n, τ j)) *
        (‖u 0 - x‖ + ∑ j ∈ Finset.range n, Real.exp (2 * ρ * ∑ i ∈ Finset.range j, τ i) *
          midpointDefect (proj j) ρ (amp j) (τ j) (u j) (z j)) := by
  let D (j : ℕ) := midpointDefect (proj j) ρ (amp j) (τ j) (u j) (z j)
  let weight (j : ℕ) := Real.exp (2 * ρ * ∑ i ∈ Finset.range j, τ i)
  let K := Real.sqrt (b / m)
  have est (k : ℕ) (hk : k ≤ n) (W : Op) (hw : Contracts M W) :
      weight k * ‖W (u k - sampledFlow amp τ x k)‖ ≤
        K * (‖u 0 - x‖ + ∑ j ∈ Finset.range k, weight j * D j) := by
    induction k generalizing W with
    | zero => simpa [weight, sampledFlow] using hw.bound h (u 0 - x)
    | succ j ih =>
      let S := NormedSpace.exp ((-2 : ℝ) • halfGenerator ρ (amp j) (τ j))
      have hS : Contracts M (W.comp S) := fun y =>
        (hw _).trans (shifted_contracts h (ha j hk) (ht j hk) (by norm_num) y)
      have prev := ih (Nat.le_of_succ_le hk) _ hS
      rw [update j hk, sampledFlow, Finset.sum_range_succ]
      refine (mul_le_mul_of_nonneg_left
        (local_error h hw (ha j hk) (ht j hk) _ _ _ _) (Real.exp_pos _).le).trans ?_
      have cancel : weight (j + 1) * Real.exp (-(2 * ρ * τ j)) = weight j := by
        unfold weight
        rw [← Real.exp_add, Finset.sum_range_succ, mul_add, add_neg_cancel_right]
      rw [← mul_assoc, cancel]
      change weight j * (‖W (S (u j - sampledFlow amp τ x j))‖ + K * D j) ≤ _
      rw [comp_apply] at prev
      linarith only [prev]
  have total := est n le_rfl 1 (fun _ => le_rfl)
  rw [mul_comm (Real.sqrt _), mul_assoc, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr total

/-- On a full, exactly solved step the entire defect is cubic in the
half-generator applied to the stage. -/
theorem midpointDefect.exact {x z : Lattice} (solve : stageResidual 1 ρ a t x z = 0) :
    midpointDefect 1 ρ a t x z =
      2 / 3 * ‖halfGenerator ρ a t (halfGenerator ρ a t (halfGenerator ρ a t z))‖ := by
  let B := halfGenerator ρ a t
  change z + B z - x = 0 at solve
  change ‖x - x‖ + 2 * ‖z + B z - x‖ + 2 / 3 * ‖B (B (z - x))‖ = _
  have delta : z - x = -(B z) := by
    rw [← sub_eq_zero.mp solve]
    abel
  rw [delta, map_neg, map_neg, norm_neg, solve, sub_self, norm_zero, mul_zero, zero_add, zero_add]

private theorem half_support {N : ℕ} (ρ a t : ℝ) {z : Lattice} (hz : exterior N z = 0) :
    exterior (N + 1) (halfGenerator ρ a t z) = 0 := by
  change exterior (N + 1) (t • (atAmplitude a z - ρ • z)) = 0
  rw [map_smul, map_sub, (amplitude_support a hz).1, map_smul,
    exterior_eq_zero_of_le (Nat.le_succ N) hz, smul_zero, sub_zero, smul_zero]

/-- The full residual adds one omitted shell orthogonally to the retained
residual. The curvature needs at most two extra shells. No support hypothesis
on the old state x is needed, as projection loss is charged separately. -/
theorem midpointDefect.cube {N : ℕ} (ρ a t : ℝ) (x z : Lattice) (hz : exterior N z = 0) :
    let B := halfGenerator ρ a t
    let r := z + B z - inside N x
    ‖r‖ ^ 2 = ‖stageResidual (inside N) ρ a t x z‖ ^ 2 +
        ‖t • exterior N (atAmplitude a z)‖ ^ 2 ∧
      exterior (N + 1) r = 0 ∧ exterior (N + 2) (B (B (z - inside N x))) = 0 := by
  let B := halfGenerator ρ a t
  let r := z + B z - inside N x
  have cut : exterior N (inside N x) = 0 := by simp [inside, exterior_idem]
  have tail : exterior N r = t • exterior N (atAmplitude a z) := by
    change exterior N (z + t • (atAmplitude a z - ρ • z) - inside N x) = _
    rw [map_sub, cut, map_add, hz, map_smul, map_sub, map_smul, hz, smul_zero,
      sub_zero, zero_add, sub_zero]
  have core : r - exterior N r = stageResidual (inside N) ρ a t x z := by
    rw [tail]
    change z + t • (atAmplitude a z - ρ • z) - inside N x - _ = _
    simp only [stageResidual, inside, sub_apply, id_apply, map_sub, map_smul, hz,
      sub_zero, smul_sub]
    abel
  refine ⟨?_, ?_, half_support ρ a t (half_support ρ a t (by rw [map_sub, hz, cut, sub_zero]))⟩
  · have ortho : ⟪r - exterior N r, exterior N r⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact supported_inner (exterior_idem N r) (by rw [map_sub, exterior_idem, sub_self])
    have eq := norm_add_sq_real (r - exterior N r) (exterior N r)
    rw [sub_add_cancel, ortho, mul_zero, add_zero, core, tail] at eq
    exact eq
  · rw [map_sub, map_add, half_support ρ a t hz, exterior_eq_zero_of_le (Nat.le_succ N) hz,
      exterior_eq_zero_of_le (Nat.le_succ N) cut, add_zero, sub_zero]

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.midpoint_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.midpoint_error

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.midpointDefect.exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.midpointDefect.exact

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.midpointDefect.cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.midpointDefect.cube
