import Navier.Analysis.ShearColumnPhaseProposal
import Navier.Analysis.ShearColumnCell
import Navier.Analysis.ShearColumnPhaseDensity

/-!
# Real and imaginary trials on the same mesh

One interpolation parameter gives the three arrays on an open cell.
Both the detector seed and the vanishing correction are checked on
the packed initial node.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Set Replay

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (trial : Trial)

private def xNode (d : ℝ) (i : ℕ) :=
  lift (values (packed trial i) false) + d • imagLift (values (correction (packed trial i)) false)

private def pNode (i : ℕ) := lift (values (packed trial i) true)

def primal (T d : ℝ) := interpolate T count (xNode trial d)

def dual (T : ℝ) := interpolate T count (pNode trial)

def der (T : ℝ) (l r : ℕ) (dual : Bool) :=
  ((count:ℝ)/T) • (values r dual - values l dual)

private theorem count_pos : 0 < count := by decide

theorem primal_support (peak : LinearPeak T) (d : ℝ) :
    ∀ t ∈ Ioo 0 T, ∀ j : strip.waves, 6 < |j.val.1| → primal trial T d t j = 0 := by
  apply interpolate_guard (positive peak) count_pos
  intro i j hj
  simp only [xNode, PiLp.add_apply, PiLp.smul_apply, guard _ (off _ _) _ hj,
    imagGuard _ (off _ _) _ hj, smul_zero, add_zero]

theorem dual_support (peak : LinearPeak T) :
    ∀ t ∈ Ioo 0 T, ∀ j : strip.waves, 6 < |j.val.1| → dual trial T t j = 0 :=
  interpolate_guard (positive peak) count_pos _ (fun i => guard _ (off (packed trial i) true))

theorem primal_cont (peak : LinearPeak T) (d : ℝ) :
    ContinuousOn (primal trial T d) (Icc 0 T) :=
  interpolate_cont (positive peak) count_pos _

theorem dual_cont (peak : LinearPeak T) :
    ContinuousOn (dual trial T) (Icc 0 T) :=
  interpolate_cont (positive peak) count_pos _

theorem seed (peak : LinearPeak T) (d : ℝ) : primal trial T d 0 = strip.detector := by
  have digits : ∀ i : Fin 13,
      packed trial 0 / radix^i.val % radix = (if i.val = 7 then bias+scale else bias) ∧
      correction (packed trial 0) / radix^i.val % radix = bias := by
    cases trial <;> decide +kernel
  have data (j : ℤ) : values (packed trial 0) false j = (if j = 1 then 1 else 0) ∧
      values (correction (packed trial 0)) false j = 0 := by
    by_cases h : j.natAbs ≤ 6
    · have e := digits ⟨(j+6).toNat,by omega⟩
      change packed trial 0 / radix^(j+6).toNat % radix =
        (if (j+6).toNat = 7 then bias+scale else bias) ∧
        correction (packed trial 0) / radix^(j+6).toNat % radix = bias at e
      simp only [show (j+6).toNat = 7 ↔ j = 1 by omega] at e
      simp only [values, Replay.sample, if_pos h, Bool.false_eq_true, ↓reduceIte, add_zero,
        Ball.center, e.1, e.2]
      split <;> norm_num [bias, scale]
    have out : 6 < |j| := by rw [← Int.natCast_natAbs]; omega
    rw [off _ _ _ out, off _ _ _ out, if_neg (by omega)]
    exact ⟨rfl,rfl⟩
  have h := interpolate_node (positive peak) count_pos (xNode trial d) 0 (Nat.zero_le _)
  rw [show knotAt T count 0 = 0 by simp [knotAt]] at h
  have zero : values (correction (packed trial 0)) false = 0 := funext fun j => (data j).2
  rw [primal, h, xNode, zero, map_zero, smul_zero, add_zero, ← lift_seed]
  exact congrArg lift (funext fun j => (data j).1)

theorem check (peak : LinearPeak T) (a b c d : ℝ) {i : ℕ} (hi : i < count) {t : ℝ}
    (ht : t ∈ Ioo (knotAt T count i) (knotAt T count (i+1))) :
    DifferentiableAt ℝ (primal trial T d) t ∧ DifferentiableAt ℝ (dual trial T) t ∧
    ∃ k ∈ Icc (0:ℝ) 1, Phased.density (Phased.velocity a b c d) T (primal trial T d) (dual trial T) t =
      ∑ j ∈ Finset.range 17, Phased.row a b c d T t
        (blend (packed trial i) (packed trial (i+1)) false k) (blend (packed trial i) (packed trial (i+1)) true k)
        (blend (correction (packed trial i)) (correction (packed trial (i+1))) false k)
        (der T (packed trial i) (packed trial (i+1)) false) (der T (packed trial i) (packed trial (i+1)) true)
        (der T (correction (packed trial i)) (correction (packed trial (i+1))) false) ((j : ℤ)-8) := by
  have dx := (interpolate_cell (positive peak) count_pos (xNode trial d) i hi ht).2
  have dp := (interpolate_cell (positive peak) count_pos (pNode trial) i hi ht).2
  obtain ⟨hk,hx⟩ := on_cell (positive peak) count_pos (xNode trial d) i hi ht
  have hp := (on_cell (positive peak) count_pos (pNode trial) i hi ht).2
  refine ⟨dx.differentiableAt, dp.differentiableAt, _, hk,
    Phased.density_eq a b c d T t (blend_off _ _ _ _) (blend_off _ _ _ _)
      (blend_off _ _ _ _) ?_ ?_ ?_ ?_⟩
  · rw [primal, hx]
    simp only [xNode, blend, map_add, map_smul]
    simp only [smul_add, smul_sub, sub_smul (1 : ℝ), one_smul, smul_comm d]
    abel
  · rw [dual, hp]
    simp only [pNode, blend, map_add, map_smul]
    simp only [smul_sub, sub_smul (1 : ℝ), one_smul]
    abel
  · rw [primal, dx.deriv]
    simp only [xNode, der, map_smul, map_sub, smul_sub, smul_add, smul_comm d]
    abel
  rw [dual, dp.deriv, der, map_smul, map_sub]
  rfl

theorem endpoint_trial (peak : LinearPeak T) (d : ℝ) :
    endpoint T (primal trial T d) (dual trial T) =
      ∑ i ∈ Finset.range 17, (endpointRow T (values (packed trial count) false)
        (values (packed trial count) true) ((i:ℤ)-8) +
        (2 * massPrice 0.192 T + 4*T*(2*massPrice 0.192 T)^2) *
          (values (correction (packed trial count)) false ((i:ℤ)-8))^2 * d^2) := by
  have last : knotAt T count count = T := by
    rw [knotAt, mul_div_cancel₀ _ (by norm_num [count])]
  have hx := interpolate_node (positive peak) count_pos (xNode trial d) count le_rfl
  have hp := interpolate_node (positive peak) count_pos (pNode trial) count le_rfl
  rw [last] at hx hp
  exact Phased.endpoint_eq d T hx hp

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.seed

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.check

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.endpoint_trial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.endpoint_trial
