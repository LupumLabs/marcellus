import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.RawResidual

/-! The native weak Radau rows and their unweighted transpose. -/

namespace Navier.FreeSurfaceResponseCurl.VelocityMemory

open ReciprocalGraph
open ContinuousLinearMap (adjoint_comp adjoint_inner_right adjoint_inner_left)
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

variable (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ)

omit [CompleteSpace V] [CompleteSpace H] in
theorem unscale_state (z : Z) : s.unscale (s.state z) = z := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.state, Metric.unscale]

omit [CompleteSpace V] [CompleteSpace H] in
theorem state_sub (x y : Z) : s.state (x - y) = s.state x - s.state y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.state, map_sub]

omit [CompleteSpace V] [CompleteSpace H] in
theorem unscale_sub (x y : Z) : s.unscale (x - y) = s.unscale x - s.unscale y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.unscale, map_sub]

theorem raw_riesz (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z) (j : Fin 2) :
    s.riesz (s.rawResidual K B D old wind stages j) =
      inverseTableau (fun i => s.state (stages i) - s.state old) j +
        D • coupled (s.viscous K) (s.flux B) (s.state (stages j)) -
        D • WithLp.toLp 2 (s.dual (wind j), 0) := by
  have dual_mass (v : V) : s.dual (s.mass v) = s.velocity v := by
    apply ext_inner_left ℝ
    intro u
    simp [Metric.dual, Metric.mass, adjoint_inner_right]
  have flux_adjoint (h : H) : (s.flux B).adjoint (s.height h) = s.dual (B.adjoint (s.stiffness h)) := by
    simp [Metric.flux, Metric.dual, Metric.stiffness, adjoint_comp]
  have temporal : inverseTableau (fun i => s.state (stages i) - s.state old) j =
      s.state (inverseTableau (fun i => stages i - old) j) := by
    unfold inverseTableau
    split_ifs <;> (apply WithLp.ofLp_injective 2; apply Prod.ext) <;>
      simp [Metric.state, map_add, map_smul, map_sub]
  rw [temporal]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp only [Metric.rawResidual, Metric.riesz, Metric.state, coupled, WithLp.ofLp_fst,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.sub_fst, WithLp.add_fst, WithLp.smul_fst,
      map_add, map_smul, map_sub, dual_mass, Metric.viscous, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, flux_adjoint]
    module
  · simp [Metric.rawResidual, Metric.riesz, Metric.state, coupled, Metric.flux, sub_eq_add_neg]

theorem raw_sub (carry reset : Z) (carryWind resetWind : Fin 2 → V)
    (carryStage resetStage : Fin 2 → Z) (j : Fin 2) :
    s.rawResidual K B D (carry - reset) (fun i => carryWind i - resetWind i)
      (fun i => carryStage i - resetStage i) j =
      s.rawResidual K B D carry carryWind carryStage j -
        s.rawResidual K B D reset resetWind resetStage j := by
  have source : (fun i => (carryStage i - resetStage i) - (carry - reset)) =
      (fun i => (carryStage i - carry) - (resetStage i - reset)) := by
    funext i
    abel
  simp only [Metric.rawResidual, source, inverseTableau_sub]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change s.mass (WithLp.fst _) + D • (K (WithLp.fst _) + B.adjoint (s.stiffness (WithLp.snd _)) -
        (carryWind j - resetWind j)) = WithLp.fst (_ - _ : Z)
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, map_sub]
    module
  · change WithLp.snd _ - D • B (WithLp.fst _) = WithLp.snd (_ - _ : Z)
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_snd, map_sub]
    module

def weakTranspose (dual : Fin 2 → Z) (j : Fin 2) : Z :=
  let t := if j = 0 then (3 / 2 : ℝ) • dual 0 + (-9 / 2 : ℝ) • dual 1
    else (1 / 2 : ℝ) • dual 0 + (5 / 2 : ℝ) • dual 1
  WithLp.toLp 2 (s.mass t.fst + D • (K.adjoint (dual j).fst - B.adjoint (dual j).snd),
    t.snd + D • s.stiffness (B (dual j).fst))

/-- The multipliers test the two weak rows directly, before any mass or
stiffness scaling. The transpose in the native residual is unweighted. -/
theorem weak_transpose_pair (dual stage : Fin 2 → Z) :
    inner ℝ (dual 0) (s.rawResidual K B D 0 (fun _ => 0) stage 0) +
        inner ℝ (dual 1) (s.rawResidual K B D 0 (fun _ => 0) stage 1) =
      inner ℝ (weakTranspose s K B D dual 0) (stage 0) +
        inner ℝ (weakTranspose s K B D dual 1) (stage 1) := by
  have mass_swap (u v : V) : inner ℝ (s.mass u) v = inner ℝ u (s.mass v) := by
    simp [Metric.mass, adjoint_inner_right, adjoint_inner_left]
  have stiffness_swap (u v : H) : inner ℝ (s.stiffness u) v = inner ℝ u (s.stiffness v) := by
    simp [Metric.stiffness, adjoint_inner_right, adjoint_inner_left]
  simp only [weakTranspose, Metric.rawResidual, inverseTableau, if_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide), sub_zero, WithLp.prod_inner_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
    WithLp.smul_snd, map_add, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, mass_swap, stiffness_swap,
    adjoint_inner_left, adjoint_inner_right]
  ring

/-- Converts an endpoint functional or dual residual into energy coordinates. -/
def dualRiesz (row : Z) : Z :=
  WithLp.toLp 2 (s.dual row.fst, s.height.symm.toContinuousLinearMap.adjoint row.snd)

theorem dual_riesz_pair (row sample : Z) : inner ℝ (dualRiesz s row) (s.state sample) = inner ℝ row sample := by
  simp [dualRiesz, Metric.dual, Metric.state, adjoint_inner_left, WithLp.prod_inner_apply]

def weakSourceSquare (rhs : Fin 2 → Z) : ℝ :=
  (3 / 4 : ℝ) * s.normSquare (rhs 0) + (1 / 4 : ℝ) * s.normSquare (rhs 1)

def weakDualResidual (observer : Z) (dual : Fin 2 → Z) (j : Fin 2) : Z :=
  (if j = 1 then observer else 0) - weakTranspose s K B D dual j

def weakDualSquare (residual : Fin 2 → Z) : ℝ :=
  (4 / 3 : ℝ) * ‖dualRiesz s (residual 0)‖ ^ 2 + 4 * ‖dualRiesz s (residual 1)‖ ^ 2

def weakPair (dual rhs : Fin 2 → Z) : ℝ :=
  inner ℝ (dual 0) (rhs 0) + inner ℝ (dual 1) (rhs 1)

omit [CompleteSpace V] [CompleteSpace H] in
theorem weighted_pair_square (dual stages : Fin 2 → Z) :
    (weakPair dual stages) ^ 2 ≤
      ((3 / 4 : ℝ) * ‖stages 0‖ ^ 2 + (1 / 4 : ℝ) * ‖stages 1‖ ^ 2) *
        ((4 / 3 : ℝ) * ‖dual 0‖ ^ 2 + 4 * ‖dual 1‖ ^ 2) := by
  let d := fun j => ‖dual j‖
  let x := fun j => ‖stages j‖
  have absBound : |weakPair dual stages| ≤ d 0 * x 0 + d 1 * x 1 :=
    (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have square := pow_le_pow_left₀ (abs_nonneg _) absBound 2
  rw [sq_abs] at square
  refine square.trans ?_
  change (d 0 * x 0 + d 1 * x 1) ^ 2 ≤
    ((3 / 4 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 2) * ((4 / 3 : ℝ) * d 0 ^ 2 + 4 * d 1 ^ 2)
  nlinarith only [sq_nonneg (d 0 * x 1 - 3 * d 1 * x 0)]

theorem weak_source_nonneg (rhs : Fin 2 → Z) : 0 ≤ weakSourceSquare s rhs := by
  simp only [weakSourceSquare, ← Metric.riesz_norm_square]
  positivity

theorem weak_primal_bound (stage rhs : Fin 2 → Z)
    (duration : 0 ≤ D) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v))
    (rows : ∀ j, s.rawResidual K B D 0 (fun _ => 0) stage j = rhs j) :
    (3 / 4 : ℝ) * ‖s.state (stage 0)‖ ^ 2 + (1 / 4 : ℝ) * ‖s.state (stage 1)‖ ^ 2 ≤
      weakSourceSquare s rhs := by
  let term := fun j => D • coupled (s.viscous K) (s.flux B) (s.state (stage j))
  have energy (j : Fin 2) : inverseTableau (fun i => s.state (stage i)) j + term j = s.riesz (rhs j) := by
    have scaled := raw_riesz s K B D 0 (fun _ => 0) stage j
    rw [rows j] at scaled
    have source : s.state (0 : Z) = 0 := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [Metric.state]
    have load : WithLp.toLp 2 (s.dual (0 : V), (0 : H)) = (0 : Z) := by simp
    simpa only [source, sub_zero, load, smul_zero, term] using scaled.symm
  have passive (j : Fin 2) : 0 ≤ inner ℝ (s.state (stage j)) (term j) := by
    simp only [term, real_inner_smul_right, coupled_work]
    exact mul_nonneg duration (s.viscous_nonneg K viscosity _)
  have first := energy 0
  have last := energy 1
  simp only [inverseTableau, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at first last
  have bounds := radau_passive_stage_bound _ _ _ _ _ _ first last (passive 0) (passive 1)
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg _))).trans
    (by simpa only [weakSourceSquare, Metric.riesz_norm_square] using bounds)

/-- The signed center uses only the weak right-hand side and the proposed
transpose multipliers. The native product of the two squared weighted norms
bounds the remainder of any exact solve for that source. -/
theorem weak_signed_remainder (stage rhs : Fin 2 → Z) (observer : Z) (dual : Fin 2 → Z)
    (duration : 0 ≤ D) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v))
    (rows : ∀ j, s.rawResidual K B D 0 (fun _ => 0) stage j = rhs j) :
    (inner ℝ observer (stage 1) - weakPair dual rhs) ^ 2 ≤
      weakSourceSquare s rhs * weakDualSquare s (weakDualResidual s K B D observer dual) := by
  let residual := weakDualResidual s K B D observer dual
  have transpose := weak_transpose_pair s K B D dual stage
  rw [rows 0, rows 1] at transpose
  have signed : inner ℝ observer (stage 1) - weakPair dual rhs = weakPair residual stage := by
    simp only [weakPair, residual, weakDualResidual, if_neg (show (0 : Fin 2) ≠ 1 by decide),
      if_true, inner_sub_left, inner_zero_left]
    linarith only [transpose]
  let x := fun j => ‖s.state (stage j)‖
  rw [signed]
  have cs : (weakPair residual stage) ^ 2 ≤
      ((3 / 4 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 2) * weakDualSquare s residual := by
    simpa only [weakPair, dual_riesz_pair, weakDualSquare, x] using
      weighted_pair_square (fun j => dualRiesz s (residual j)) (fun j => s.state (stage j))
  have bound := weak_primal_bound s K B D stage rhs duration viscosity rows
  exact cs.trans (mul_le_mul_of_nonneg_right bound (by unfold weakDualSquare; positivity))

end
end Navier.FreeSurfaceResponseCurl.VelocityMemory
