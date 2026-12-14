import Navier.Analysis.ShearEvolution
import Navier.Analysis.ShearNonlinear

/-!
# Global selection by the coupled real branch

Only the reference belongs to the contraction box. Competitors are
quantified as paths, including distinct continuations of the same datum.
The comparison controls both unused energy and distance from the input.
-/

namespace Navier.Shear.Nonlinear

open Set NormedSpace
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X V H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {T ε : ℝ} {W ψ v : ℝ → H} {ℓ : H}

def competitors (P : EnergyForms V H) (T ε : ℝ) : Set (ℝ → H) :=
  {v | ‖v 0‖ ≤ ε ∧ ∃ u, WeakCompetitor P v u T}

/-- Quantitative selection on the entire closed energy ball. -/
structure Selected (P : EnergyForms V H) (T ε : ℝ) (ℓ : H) (W : ℝ → H) : Prop where
  witness : W ∈ competitors P T ε
  saturated : ‖W 0‖ = ε
  gap : ∀ v ∈ competitors P T ε, 0.99 * ‖v 0 - W 0‖^2 + (ε^2 - ‖v 0‖^2) ≤
    2 * ε * (⟪ℓ, W T⟫_ℝ - ⟪ℓ, v T⟫_ℝ)
  relative : ∀ v ∈ competitors P T ε, ∀ s ∈ Icc 0 T,
    ‖v s - W s‖^2 ≤ Real.exp (10.001 * s) * ‖v 0 - W 0‖^2

namespace Selected

variable (r : Selected P T ε ℓ W)
include r

theorem greatest (hε : 0 < ε) :
    IsGreatest ((fun v : ℝ → H => ⟪ℓ, v T⟫_ℝ) '' competitors P T ε) ⟪ℓ, W T⟫_ℝ := by
  refine ⟨⟨W, r.witness, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2 * ε)
  exact le_trans (add_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hv.1 2))) (r.gap v hv)

theorem unique (hv : v ∈ competitors P T ε) (tie : ⟪ℓ, v T⟫_ℝ = ⟪ℓ, W T⟫_ℝ) :
    EqOn v W (Icc 0 T) := by
  have h := r.gap v hv
  rw [tie, sub_self, mul_zero] at h
  have zero : ‖v 0 - W 0‖^2 = 0 := by
    linarith only [h, pow_le_pow_left₀ (norm_nonneg _) hv.1 2, sq_nonneg ‖v 0 - W 0‖]
  intro s hs
  have bound := r.relative v hv s hs
  rw [zero, mul_zero] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v s - W s)]))

/-- Phase alignment is needed only to pass from a real detector to its modulus. -/
theorem modulus (hε : 0 < ε) {C : H → ℂ} (terminal : ∀ x, ⟪ℓ, x⟫_ℝ = (C x).re)
    (align : ∀ v ∈ competitors P T ε, ∃ u ∈ competitors P T ε, ‖C (v T)‖ = ⟪ℓ, u T⟫_ℝ) :
    IsGreatest (energies (competitors P T ε) C T) (⟪ℓ, W T⟫_ℝ ^ 2) := by
  have bound (v) (hv : v ∈ competitors P T ε) : ‖C (v T)‖ ≤ ⟪ℓ, W T⟫_ℝ := by
    obtain ⟨u, hu, eq⟩ := align v hv
    exact (r.greatest hε).2 ⟨u, hu, eq.symm⟩
  constructor
  · have eq := (bound W r.witness).antisymm (by rw [terminal]; exact Complex.re_le_norm _)
    exact ⟨W, r.witness, congrArg (· ^ 2) eq⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (bound v hv) 2

end Selected

/-- No division by the amplitude or the competitor's norm. -/
theorem radial_identity {w p : H} (v : H) (hw : ‖w‖ = ε)
    (rad : w = ε • normalize p) :
    2 * ε * ⟪p, v - w⟫_ℝ = ‖p‖ * (‖v‖^2 - ε^2 - ‖v-w‖^2) := by
  have scaled : ε • p = ‖p‖ • w := by rw [rad, smul_comm, norm_smul_normalize]
  rw [mul_assoc, ← real_inner_smul_left, scaled, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm v w, hw]
  ring

theorem RegularPair.select (pair : RegularPair P W ψ T) (hT : T ∈ Icc (0 : ℝ) 0.7)
    (hε : ε ∈ Icc (0 : ℝ) 0.0000025) (rad : W 0 = ε • normalize (ψ 0))
    (floor : 1 ≤ ‖ψ 0‖) : Selected P T ε (ψ T) W := by
  have sat : ‖W 0‖ = ε := by
    rw [rad, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1,
      norm_normalize (norm_pos_iff.mp (by linarith)), mul_one]
  refine ⟨⟨sat.le, pair.w, pair.competitor hT.1⟩, sat, ?_, ?_⟩
  · rintro v ⟨ball, u, hv⟩
    have stress := hv.endpoint_le pair hT (branch_stress hT.2)
    rw [inner_sub_right (ψ T)] at stress
    have slack : ‖v 0‖^2 - ε^2 - ‖v 0-W 0‖^2 ≤ 0 :=
      sub_nonpos.mpr ((sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) ball 2)).trans
        (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left stress (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε.1),
      radial_identity (v 0) sat rad, mul_le_mul_of_nonpos_right floor slack,
      mul_le_mul_of_nonneg_right hε.2 (sq_nonneg ‖v 0-W 0‖)]
  · rintro v ⟨_, u, hv⟩
    exact fun _ hs => hv.relative pair hT hs

namespace Evolution

variable (E : Evolution X P T)

theorem select (hT : T ∈ Icc (0 : ℝ) 0.7) (hε : 0 ≤ ε) (checks : MildSystem.RealChecks ε)
    {z : X × X} (hz : E.system.InRealBall z) (sol : E.system.Solves ε z) :
    Selected P T ε (E.eval T E.seed.p) (E.path (ε • z.1)) := by
  rw [← E.terminal sol]
  apply (E.pair hT hε checks hz sol).select hT ⟨hε, by linarith only [checks.backward]⟩
    (E.radial sol)
  rw [path, E.initial]
  exact E.seed.floor hz.2

theorem branch [CompleteSpace X] (hT : T ∈ Icc (0 : ℝ) 0.7) (hε : 0 ≤ ε)
    (checks : MildSystem.RealChecks ε) :
    ∃! z, E.system.InRealBall z ∧ E.system.Solves ε z ∧
      Selected P T ε (E.eval T E.seed.p) (E.path (ε • z.1)) := by
  obtain ⟨z, ⟨hz, sol⟩, unique⟩ := E.system.existsUnique_real (E.bounds hT) hε checks
  exact ⟨z, ⟨hz, sol, E.select hT hε checks hz sol⟩,
    fun y hy => unique y ⟨hy.1, hy.2.1⟩⟩

end Evolution
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.Selected.greatest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Selected.greatest

/-- info: 'Navier.Shear.Nonlinear.Selected.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Selected.unique

/-- info: 'Navier.Shear.Nonlinear.Selected.modulus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Selected.modulus

/-- info: 'Navier.Shear.Nonlinear.RegularPair.select' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RegularPair.select

/-- info: 'Navier.Shear.Nonlinear.Evolution.branch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Evolution.branch
