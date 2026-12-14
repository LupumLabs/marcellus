import Navier.CyclicTail.DynamicMargin
import Navier.CyclicTail.RelaxationGramian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Quadratic interpolation of the transient peak

, Theorem 8. We control the second derivative of squared length along
each orbit on the full lattice. Only after interpolating on a closed time
cell do we take the operator norm.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

/-- Amplitude twenty relaxation with the target decay divided out. -/
def weightedFlow (t : ℝ) : Lattice →L[ℝ] Lattice :=
  Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude 20))

private def skew (x : Lattice) : Lattice := drift x - symDrift x

private theorem skew_cap (x : Lattice) : ‖skew x‖ ≤ 8 * ‖x‖ := by
  have eq : skew x = (1 / 2 : ℝ) • (drift x - adjoint drift x) := by
    simp only [skew, symDrift, smul_apply, add_apply]
    module
  rw [eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have ha : ‖adjoint drift‖ ≤ 8 := by rw [adjoint.norm_map]; exact DynamicMargin.drift_cap
  linarith only [norm_sub_le (drift x) (adjoint drift x),
    drift.le_of_opNorm_le DynamicMargin.drift_cap x, (adjoint drift).le_of_opNorm_le ha x]

/-- Polarize the certified two-sided quadratic bound at the scale of the
skew stencil. This avoids choosing a maximizing eigenvector. -/
private theorem mixed_lower (x : Lattice) :
    -(311547 / 1000000 * 8) * ‖x‖ ^ 2 ≤ ⟪symDrift x, skew x⟫_ℝ := by
  have b (y : Lattice) : |⟪symDrift y, y⟫_ℝ| ≤ 311547 / 1000000 * ‖y‖ ^ 2 := by
    rw [symDrift_energy]
    exact five_direct.radius y
  have lo := (abs_le.mp (b ((8 : ℝ) • x + skew x))).1
  have hi := (abs_le.mp (b ((8 : ℝ) • x - skew x))).2
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, symDrift_inner (skew x) x,
    real_inner_comm (symDrift x) (skew x), norm_add_sq_real, norm_sub_sq_real, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at lo hi
  linarith only [lo, hi, pow_le_pow_left₀ (norm_nonneg _) (skew_cap x) 2]

private def symPart : Lattice →L[ℝ] Lattice :=
  (19 / 20 : ℝ) • ContinuousLinearMap.id ℝ Lattice + (20 / 6 : ℝ) • symDrift

private def shifted (x : Lattice) : Lattice := symPart x + (20 / 6 : ℝ) • skew x

private theorem symPart_inner (x y : Lattice) :
    ⟪symPart x, y⟫_ℝ = ⟪x, symPart y⟫_ℝ := by
  simp only [symPart, add_apply, smul_apply, id_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, symDrift_inner]

private theorem skew_orthogonal (x : Lattice) : ⟪x, skew x⟫_ℝ = 0 := by
  rw [real_inner_comm, skew, inner_sub_left, symDrift_energy, sub_self]

private theorem shifted_lower (x : Lattice) :
    -(207698 / 1875) * ‖x‖ ^ 2 + 4 * ‖symPart x‖ ^ 2 ≤ 4 * ⟪symPart x, shifted x⟫_ℝ := by
  have h : ⟪symPart x, skew x⟫_ℝ = 20 / 6 * ⟪symDrift x, skew x⟫_ℝ := by
    rw [symPart, add_apply, smul_apply, smul_apply, id_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, skew_orthogonal, mul_zero, zero_add]
  rw [shifted, inner_add_right, real_inner_smul_right, h, real_inner_self_eq_norm_sq]
  linarith only [mixed_lower x]

private theorem weighted_ode (x : Lattice) (t : ℝ) :
    HasDerivAt (fun s => weightedFlow s x) (-(shifted (weightedFlow t x))) t := by
  let y (s : ℝ) := NormedSpace.exp (s • (-atAmplitude 20)) x
  have dy : HasDerivAt y (-(atAmplitude 20 (y t))) t := by
    simpa [y, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' (-atAmplitude 20) t).clm_apply (hasDerivAt_const t x)
  refine ((((hasDerivAt_id' t).div_const 20).exp).smul dy).congr_deriv ?_
  simp only [shifted, symPart, skew, atAmplitude, smul_apply, add_apply, id_apply,
    weightedFlow, map_smul, y]
  module

private theorem energy_deriv (x : Lattice) (t : ℝ) :
    HasDerivAt (fun s => ‖weightedFlow s x‖ ^ 2)
      (-2 * ⟪symPart (weightedFlow t x), weightedFlow t x⟫_ℝ) t := by
  refine (weighted_ode x t).norm_sq.congr_deriv ?_
  rw [inner_neg_right, shifted, inner_add_right, real_inner_smul_right, skew_orthogonal,
    real_inner_comm (weightedFlow t x)]
  ring

private theorem energy_second (x : Lattice) (t : ℝ) :
    HasDerivAt (deriv (fun s => ‖weightedFlow s x‖ ^ 2))
      (4 * ⟪symPart (weightedFlow t x), shifted (weightedFlow t x)⟫_ℝ) t := by
  have d : deriv (fun s => ‖weightedFlow s x‖ ^ 2) =
      fun s => -2 * ⟪symPart (weightedFlow s x), weightedFlow s x⟫_ℝ :=
    funext fun s => (energy_deriv x s).deriv
  have dy := weighted_ode x t
  have h := ((symPart.hasFDerivAt.comp_hasDerivAt t dy).inner ℝ dy).const_mul (-2)
  rw [d]
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, map_neg, inner_neg_left, inner_neg_right,
    symPart_inner (shifted _), real_inner_comm (symPart _) (shifted _)]
  ring

/-- Lower curvature for a fixed input, including non-unit inputs. -/
theorem weightedFlow_curvature (x : Lattice) (t : ℝ) :
    -(207698 / 1875) * ‖weightedFlow t x‖ ^ 2 ≤
      deriv (deriv (fun s => ‖weightedFlow s x‖ ^ 2)) t := by
  rw [(energy_second x t).deriv]
  exact (le_add_of_nonneg_right (by positivity)).trans (shifted_lower _)

theorem weightedFlow_energy_smooth (x : Lattice) (t : ℝ) :
    let E := fun s => ‖weightedFlow s x‖ ^ 2;
    DifferentiableAt ℝ E t ∧ DifferentiableAt ℝ (deriv E) t :=
  ⟨(energy_deriv x t).differentiableAt, (energy_second x t).differentiableAt⟩

/-- The square in the symmetric part pays for the logarithmic derivative.
The same curvature constant survives before division by the squared energy. -/
theorem weightedFlow_log_numerator (x : Lattice) (t : ℝ) :
    let E := fun s => ‖weightedFlow s x‖ ^ 2;
    -(207698 / 1875) * E t ^ 2 ≤ deriv (deriv E) t * E t - (deriv E t) ^ 2 := by
  dsimp only
  rw [(energy_second x t).deriv, (energy_deriv x t).deriv]
  let y := weightedFlow t x
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (symPart y) y) 2
  rw [sq_abs] at cs
  linarith only [cs, mul_le_mul_of_nonneg_right (shifted_lower y) (sq_nonneg ‖y‖)]

/-- Correct the scalar energy by a quadratic vanishing at both endpoints.
Its curvature is the worst allowed loss at the maximum of this orbit. -/
private theorem scalar_cell {f : ℝ → ℝ} {l r k b : ℝ} (hlr : l ≤ r) (hk : 0 ≤ k)
    (small : k * (r - l) ^ 2 < 8) (df : Differentiable ℝ f)
    (ddf : Differentiable ℝ (deriv f)) (pos : ∀ t, 0 ≤ f t)
    (curv : ∀ t, -k * f t ≤ deriv (deriv f) t)
    (left : f l ≤ b) (right : f r ≤ b) {t : ℝ} (ht : t ∈ Set.Icc l r) :
    f t ≤ b / (1 - k * (r - l) ^ 2 / 8) := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlr)
    df.continuous.continuousOn
  let p := k * f u / 2
  let g (s : ℝ) := f s + p * ((s - l) * (s - r))
  let g' (s : ℝ) := deriv f s + p * ((s - r) + (s - l))
  have dg (s : ℝ) : HasDerivAt g (g' s) s := by
    have ds := hasDerivAt_id' s
    simpa only [one_mul, mul_one, g, g'] using (df s).hasDerivAt.fun_add
      (((ds.sub_const l).fun_mul (ds.sub_const r)).const_mul p)
  have ddg (s : ℝ) : HasDerivAt g' (deriv (deriv f) s + p * (1 + 1)) s := by
    have ds := hasDerivAt_id' s
    exact (ddf s).hasDerivAt.add (((ds.sub_const r).add (ds.sub_const l)).const_mul p)
  have convex : ConvexOn ℝ (Set.Icc l r) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun s _ => (dg s).continuousAt.continuousWithinAt)
      (fun s _ => (dg s).hasDerivWithinAt) (fun s _ => (ddg s).hasDerivWithinAt) ?_
    intro s hs
    unfold p
    linarith only [curv s, mul_le_mul_of_nonneg_left (hmax (interior_subset hs)) hk]
  have bound : g u ≤ b :=
    (convex.le_max_of_mem_Icc (Set.left_mem_Icc.mpr hlr) (Set.right_mem_Icc.mpr hlr) hu).trans
      (max_le (by simpa [g] using left) (by simpa [g] using right))
  refine (hmax ht).trans ((le_div_iff₀ (by linarith only [small] :
    0 < 1 - k * (r - l) ^ 2 / 8)).mpr ?_)
  unfold g p at bound
  linarith only [bound, mul_nonneg (mul_nonneg hk (pos u)) (sq_nonneg (2 * u - l - r))]

/-- Only the two endpoint energies of the same vector are needed. -/
theorem cell_bound_vector {l r b : ℝ} (hlr : l ≤ r)
    (small : (207698 / 1875 : ℝ) * (r - l) ^ 2 < 8) (x : Lattice)
    (left : ‖weightedFlow l x‖ ^ 2 ≤ b) (right : ‖weightedFlow r x‖ ^ 2 ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc l r) :
    ‖weightedFlow t x‖ ^ 2 ≤ b / (1 - (207698 / 1875) * (r - l) ^ 2 / 8) :=
  scalar_cell hlr (by norm_num) small (fun s => (energy_deriv x s).differentiableAt)
    (fun s => (energy_second x s).differentiableAt) (fun _ => sq_nonneg _)
    (weightedFlow_curvature x) left right ht

/-- The cell estimate holds independently on every unit input. -/
theorem cell_bound_input {l r c : ℝ} (hlr : l ≤ r)
    (small : (207698 / 1875 : ℝ) * (r - l) ^ 2 < 8)
    (left : ‖weightedFlow l‖ ≤ c) (right : ‖weightedFlow r‖ ≤ c)
    {t : ℝ} (ht : t ∈ Set.Icc l r) (x : Lattice) (hx : ‖x‖ = 1) :
    ‖weightedFlow t x‖ ^ 2 ≤ c ^ 2 / (1 - (207698 / 1875) * (r - l) ^ 2 / 8) := by
  have node (s : ℝ) (h : ‖weightedFlow s‖ ≤ c) : ‖weightedFlow s x‖ ^ 2 ≤ c ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [hx, mul_one] using (weightedFlow s).le_of_opNorm_le h x
  exact cell_bound_vector hlr small x (node l left) (node r right) ht

/-- Rational interpolation across one cell, without a singular-value gap. -/
theorem cell_bound {l r c : ℝ} (hlr : l ≤ r)
    (small : (207698 / 1875 : ℝ) * (r - l) ^ 2 < 8)
    (left : ‖weightedFlow l‖ ≤ c) (right : ‖weightedFlow r‖ ≤ c)
    {t : ℝ} (ht : t ∈ Set.Icc l r) :
    ‖weightedFlow t‖ ^ 2 ≤ c ^ 2 / (1 - (207698 / 1875) * (r - l) ^ 2 / 8) := by
  have hd : 0 < 1 - (207698 / 1875) * (r - l) ^ 2 / 8 := by linarith only [small]
  have hp := div_nonneg (sq_nonneg c) hd.le
  apply (Real.le_sqrt (norm_nonneg _) hp).mp
  refine opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
  exact (Real.le_sqrt (norm_nonneg _) hp).mpr (cell_bound_input hlr small left right ht x hx)

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_curvature

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_energy_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_energy_smooth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_log_numerator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_log_numerator

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.cell_bound_vector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.cell_bound_vector

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.cell_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.cell_bound
