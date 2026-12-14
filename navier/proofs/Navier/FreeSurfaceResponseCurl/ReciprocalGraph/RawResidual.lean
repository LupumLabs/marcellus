import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Stages

/-! Weak momentum and kinematic residuals in the native coefficient coordinates. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint_inner_right adjoint_inner_left)
open NavierReciprocalGraphDecisionSource (weight weight_words)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

/-- The two coordinates are scaled by a kinetic mass factor and by the
physical stiffness factor. The raw momentum force uses the dual factor. -/
structure Metric (V H : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  velocity : V ≃L[ℝ] V
  height : H ≃L[ℝ] H

namespace Metric

variable (s : Metric V H)

def mass : V →L[ℝ] V := s.velocity.toContinuousLinearMap.adjoint.comp s.velocity.toContinuousLinearMap

def dual : V →L[ℝ] V := s.velocity.symm.toContinuousLinearMap.adjoint

def massInverse : V →L[ℝ] V := s.velocity.symm.toContinuousLinearMap.comp s.dual

def stiffness : H →L[ℝ] H := s.height.toContinuousLinearMap.adjoint.comp s.height.toContinuousLinearMap

def state (z : Z) : Z := WithLp.toLp 2 (s.velocity z.fst, s.height z.snd)

def unscale (z : Z) : Z := WithLp.toLp 2 (s.velocity.symm z.fst, s.height.symm z.snd)

omit [CompleteSpace V] [CompleteSpace H] in
theorem state_unscale (z : Z) : s.state (s.unscale z) = z := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [state, unscale]

def riesz (r : Z) : Z := WithLp.toLp 2 (s.dual r.fst, s.height r.snd)

def viscous (K : V →L[ℝ] V) : V →L[ℝ] V :=
  s.dual.comp (K.comp s.velocity.symm.toContinuousLinearMap)

def flux (B : V →L[ℝ] H) : V →L[ℝ] H :=
  s.height.toContinuousLinearMap.comp (B.comp s.velocity.symm.toContinuousLinearMap)

omit [CompleteSpace H] in
private theorem dual_mass (u : V) : s.dual (s.mass u) = s.velocity u := by
  apply ext_inner_left ℝ
  intro v
  simp [dual, mass, adjoint_inner_right]

omit [CompleteSpace H] in
theorem viscous_nonneg (K : V →L[ℝ] V) (positive : ∀ v, 0 ≤ inner ℝ v (K v)) (v : V) :
    0 ≤ inner ℝ v (s.viscous K v) := by
  simpa [viscous, dual, adjoint_inner_right] using positive (s.velocity.symm v)

private theorem flux_adjoint (B : V →L[ℝ] H) (h : H) :
    (s.flux B).adjoint (s.height h) = s.dual (B.adjoint (s.stiffness h)) := by
  simp [flux, dual, stiffness, ContinuousLinearMap.adjoint_comp]

private theorem riesz_rows (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (z d : Z) (f : V) :
    s.riesz (WithLp.toLp 2
      (s.mass d.fst + D • (K z.fst + B.adjoint (s.stiffness z.snd) - f),
        d.snd - D • B z.fst)) =
      s.state d + D • coupled (s.viscous K) (s.flux B) (s.state z) -
        D • WithLp.toLp 2 (s.dual f, 0) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp only [riesz, state, coupled, WithLp.ofLp_fst, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.sub_fst, WithLp.add_fst, WithLp.smul_fst, map_add, map_smul, map_sub,
      dual_mass, viscous, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, flux_adjoint]
    module
  · change s.height (d.snd - D • B z.fst) =
      s.height d.snd + D • (-(s.flux B) (s.velocity z.fst)) - D • (0 : H)
    simp [flux, sub_eq_add_neg]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem state_tableau (stages : Fin 2 → Z) (old : Z) (j : Fin 2) :
    s.state (inverseTableau (fun i => stages i - old) j) =
      inverseTableau (fun i => s.state (stages i) - s.state old) j := by
  unfold inverseTableau
  split_ifs <;> (apply WithLp.ofLp_injective 2; apply Prod.ext) <;>
    simp [state, map_add, map_smul, map_sub]

/-- The decoded source, decoded approximate stages, exact weak load and
one graph projection define both raw residual rows. -/
def rawResidual (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ)
    (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z) (j : Fin 2) : Z :=
  let d := inverseTableau (fun i => stages i - old) j
  let z := stages j
  WithLp.toLp 2 (s.mass d.fst + D • (K z.fst + B.adjoint (s.stiffness z.snd) - wind j),
    d.snd - D • B z.fst)

def normSquare (r : Z) : ℝ :=
  inner ℝ r.fst (s.massInverse r.fst) + inner ℝ r.snd (s.stiffness r.snd)

/-- In native coordinates the weak force uses the dual mass and the
height row uses the primal stiffness. -/
theorem riesz_norm_square (r : Z) : ‖s.riesz r‖ ^ 2 = s.normSquare r := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [riesz, normSquare, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [massInverse, stiffness, ContinuousLinearMap.comp_apply, dual,
    ← adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearEquiv.coe_coe]
  rw [real_inner_comm (s.velocity.symm _) r.fst]

def budget (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ)
    (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z) : ℝ :=
  weight 0 * s.normSquare (s.rawResidual K B D old wind stages 0) +
    weight 1 * s.normSquare (s.rawResidual K B D old wind stages 1)

theorem raw_zero_of_exact_stages (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ)
    (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) stages) (j : Fin 2) :
    s.rawResidual K B D old wind (fun i => s.unscale (stages i)) j = 0 := by
  let r := s.rawResidual K B D old wind (fun i => s.unscale (stages i)) j
  have zero : s.riesz r = 0 := by
    have row := solves j
    dsimp [r, rawResidual]
    rw [riesz_rows, state_tableau]
    simp only [state_unscale]
    exact sub_eq_zero.mpr row
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change r.fst = 0
    have velocityRow : s.dual r.fst = 0 := congrArg WithLp.fst zero
    apply ext_inner_left ℝ
    intro v
    have test := congrArg (inner ℝ (s.velocity v)) velocityRow
    simpa [dual, adjoint_inner_right] using test
  · change r.snd = 0
    have heightRow : s.height r.snd = s.height 0 := by
      have row := congrArg WithLp.snd zero
      change s.height r.snd = (0 : H) at row
      rw [map_zero]
      exact row
    exact s.height.injective heightRow

/-- The exact scaled stage equation has the same initial state and load as
the raw residual. The stage error is forced by that residual. -/
theorem endpoint_error (K : V →L[ℝ] V) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (B : V →L[ℝ] H)
    (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → V) (approximate exactStage : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) exactStage) :
    ‖s.state (approximate 1) - exactStage 1‖ ^ 2 ≤ 4 * s.budget K B D old wind approximate := by
  let e := fun j => s.state (approximate j) - exactStage j
  let visc := s.viscous K
  let b := s.flux B
  let r := fun j => s.riesz (s.rawResidual K B D old wind approximate j)
  have row (j : Fin 2) : inverseTableau e j + D • coupled visc b (e j) = r j := by
    have exactRow := solves j
    dsimp only at exactRow
    dsimp [e, r, rawResidual, visc, b]
    rw [riesz_rows, state_tableau, coupled_sub,
      show (fun i => s.state (approximate i) - exactStage i) =
        (fun i => (s.state (approximate i) - s.state old) - (exactStage i - s.state old)) by
          funext i; abel, inverseTableau_sub]
    rw [← exactRow]
    module
  have passive (j : Fin 2) : 0 ≤ inner ℝ (e j) (D • coupled visc b (e j)) := by
    rw [real_inner_smul_right, coupled_work]
    exact mul_nonneg duration (s.viscous_nonneg K viscosity _)
  have h₀ := row 0
  have h₁ := row 1
  simp only [inverseTableau, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at h₀ h₁
  have endpoint := radau_passive_endpoint_bound (e 0) (e 1) _ _ (r 0) (r 1)
    h₀ h₁ (passive 0) (passive 1)
  simpa only [e, r, riesz_norm_square, budget, weight_words.1, weight_words.2] using endpoint

theorem observer_error (K : V →L[ℝ] V) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (B : V →L[ℝ] H)
    (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → V) (approximate exactStage : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) exactStage) (observer : H) :
    (inner ℝ observer ((s.state (approximate 1)).snd - (exactStage 1).snd)) ^ 2 ≤
      4 * s.budget K B D old wind approximate * ‖observer‖ ^ 2 := by
  let e := s.state (approximate 1) - exactStage 1
  have bound := s.endpoint_error K viscosity B D duration old wind approximate exactStage solves
  have heightBound : ‖e.snd‖ ^ 2 ≤ ‖e‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm observer e.snd) 2
  rw [sq_abs, mul_pow] at cs
  rw [mul_comm (4 * _) (‖observer‖ ^ 2)]
  exact cs.trans (mul_le_mul_of_nonneg_left (heightBound.trans bound) (sq_nonneg _))

end Metric
end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
