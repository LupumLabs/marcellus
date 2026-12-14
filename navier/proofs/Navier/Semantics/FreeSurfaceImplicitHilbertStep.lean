import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! An implicit step from concrete Hilbert maps and their proved energy algebra. -/

namespace Navier.Semantics.FreeSurfaceImplicitHilbertStep

open ContinuousLinearMap
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {W X V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def pivot (I : W →L[ℝ] X) : X →L[ℝ] StrongDual ℝ W :=
  ((ContinuousLinearMap.compL ℝ W X ℝ).flip I).comp
    (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap

theorem pivot_apply (I : W →L[ℝ] X) (x : X) (w : W) :
    pivot I x w = inner ℝ x (I w) := rfl

theorem pivot_norm_le (I : W →L[ℝ] X) (x : X) :
    ‖pivot I x‖ ≤ ‖I‖ * ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [pivot_apply]
  calc
    ‖inner ℝ x (I w)‖ ≤ ‖x‖ * ‖I w‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖I‖ * ‖w‖) := mul_le_mul_of_nonneg_left (I.le_opNorm w) (norm_nonneg x)
    _ = _ := by ring

def gram (I : W →L[ℝ] X) : W →L[ℝ] StrongDual ℝ W := (pivot I).comp I

theorem gram_apply (I : W →L[ℝ] X) (w v : W) :
    gram I w v = inner ℝ (I w) (I v) := rfl

theorem gram_norm_le (I : W →L[ℝ] X) (w : W) :
    ‖gram I w‖ ≤ ‖I‖ ^ 2 * ‖w‖ := by
  calc
    ‖gram I w‖ ≤ ‖I‖ * ‖I w‖ := pivot_norm_le I (I w)
    _ ≤ ‖I‖ * (‖I‖ * ‖w‖) := mul_le_mul_of_nonneg_left (I.le_opNorm w) (norm_nonneg I)
    _ = _ := by ring

def momentum (P : W →L[ℝ] V) : StrongDual ℝ V →L[ℝ] StrongDual ℝ W :=
  (ContinuousLinearMap.compL ℝ W V ℝ).flip P

theorem momentum_apply (P : W →L[ℝ] V) (f : StrongDual ℝ V) (w : W) :
    momentum P f w = f (P w) := rfl

theorem momentum_norm_le (P : W →L[ℝ] V) (f : StrongDual ℝ V) :
    ‖momentum P f‖ ≤ ‖P‖ * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [momentum_apply]
  calc
    ‖f (P w)‖ ≤ ‖f‖ * ‖P w‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖P‖ * ‖w‖) := mul_le_mul_of_nonneg_left (P.le_opNorm w) (norm_nonneg f)
    _ = _ := by ring

def resolventForm (I : W →L[ℝ] X) (A : W →L[ℝ] StrongDual ℝ W) (h : ℝ) :
    W →L[ℝ] StrongDual ℝ W := h⁻¹ • gram I + A

def resolventLoad (I : W →L[ℝ] X) (P : W →L[ℝ] V) (h : ℝ)
    (x : X) (f : StrongDual ℝ V) : StrongDual ℝ W := h⁻¹ • pivot I x + momentum P f

theorem resolventForm_apply (I : W →L[ℝ] X) (A : W →L[ℝ] StrongDual ℝ W)
    (h : ℝ) (w v : W) :
    resolventForm I A h w v = h⁻¹ * inner ℝ (I w) (I v) + A w v := rfl

theorem resolventLoad_apply (I : W →L[ℝ] X) (P : W →L[ℝ] V) (h : ℝ)
    (x : X) (f : StrongDual ℝ V) (w : W) :
    resolventLoad I P h x f w = h⁻¹ * inner ℝ x (I w) + f (P w) := rfl

theorem resolventForm_lower (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) (w : W) :
    min 1 h⁻¹ * ‖w‖ ^ 2 ≤ resolventForm I A h w w := by
  rw [resolventForm_apply, self, real_inner_self_eq_norm_sq]
  have coefficient : 0 ≤ min (1 : ℝ) h⁻¹ := (lt_min zero_lt_one (inv_pos.mpr positive)).le
  have lower := mul_le_mul_of_nonneg_left (shifted w) coefficient
  have viscous := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) h⁻¹) (sq_nonneg ‖P w‖)
  have mass := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) h⁻¹) (sq_nonneg ‖I w‖)
  nlinarith

theorem resolventForm_isCoercive (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) : IsCoercive (resolventForm I A h) := by
  refine ⟨min 1 h⁻¹, lt_min zero_lt_one (inv_pos.mpr positive), fun w => ?_⟩
  simpa only [pow_two, mul_assoc] using resolventForm_lower I P A self shifted positive w

variable [CompleteSpace W]

def resolventEquiv (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) : W ≃L[ℝ] StrongDual ℝ W :=
  (resolventForm_isCoercive I P A self shifted positive).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv

theorem resolventEquiv_apply (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (w : W) :
    resolventEquiv I P A self shifted h positive w = resolventForm I A h w := by
  ext v
  exact (resolventForm_isCoercive I P A self shifted positive).continuousLinearEquivOfBilin_apply w v

def resolvent (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) : W :=
  (resolventEquiv I P A self shifted h positive).symm (resolventLoad I P h x f)

theorem resolvent_spec (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) :
    resolventForm I A h (resolvent I P A self shifted h positive x f) = resolventLoad I P h x f := by
  rw [← resolventEquiv_apply I P A self shifted h positive]
  exact (resolventEquiv I P A self shifted h positive).apply_symm_apply _

theorem resolvent_unique (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V)
    (w : W) (equation : resolventForm I A h w = resolventLoad I P h x f) :
    w = resolvent I P A self shifted h positive x f := by
  apply (resolventEquiv I P A self shifted h positive).injective
  rw [resolventEquiv_apply, resolventEquiv_apply, equation, resolvent_spec]

theorem resolvent_existsUnique (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) :
    ∃! w : W, h⁻¹ • gram I w + A w = h⁻¹ • pivot I x + momentum P f :=
  ⟨resolvent I P A self shifted h positive x f,
    resolvent_spec I P A self shifted h positive x f,
    fun w equation => resolvent_unique I P A self shifted h positive x f w equation⟩

omit [CompleteSpace W] in
theorem discrete_energy_identity (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) (x : X) (f : StrongDual ℝ V) (w : W)
    (equation : resolventForm I A h w = resolventLoad I P h x f) :
    ‖I w‖ ^ 2 - ‖x‖ ^ 2 + ‖I w - x‖ ^ 2 + 2 * h * ‖P w‖ ^ 2 = 2 * h * f (P w) := by
  have tested := congrArg (fun ell : StrongDual ℝ W => ell w) equation
  rw [resolventForm_apply, resolventLoad_apply, self, real_inner_self_eq_norm_sq] at tested
  have scaled := congrArg (fun value : ℝ => h * value) tested
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul] at scaled
  rw [norm_sub_sq_real]
  nlinarith [scaled, real_inner_comm x (I w)]

omit [CompleteSpace W] in
theorem discrete_energy_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) (x : X) (f : StrongDual ℝ V) (w : W)
    (equation : resolventForm I A h w = resolventLoad I P h x f) :
    ‖I w‖ ^ 2 + ‖I w - x‖ ^ 2 ≤ ‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2 := by
  have action : f (P w) ≤ ‖f‖ * ‖P w‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.le_opNorm (P w))
  have square : f (P w) - ‖P w‖ ^ 2 ≤ ‖f‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖P w‖ - ‖f‖ / 2)]
  have scaled := mul_le_mul_of_nonneg_left square (show 0 ≤ 2 * h by positivity)
  have energy := discrete_energy_identity I P A self positive x f w equation
  nlinarith

def stateStep (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) : X :=
  I (resolvent I P A self shifted h positive x f)

theorem stateStep_norm_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) :
    ‖stateStep I P A self shifted h positive x f‖ ≤ Real.sqrt (‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2) := by
  have energy := discrete_energy_bound I P A self positive x f _
    (resolvent_spec I P A self shifted h positive x f)
  exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans energy)

theorem resolvent_sub (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x y : X) (f g : StrongDual ℝ V) :
    resolvent I P A self shifted h positive (x - y) (f - g) =
      resolvent I P A self shifted h positive x f - resolvent I P A self shifted h positive y g := by
  symm
  apply resolvent_unique I P A self shifted h positive (x - y) (f - g)
  rw [map_sub, resolvent_spec, resolvent_spec]
  simp only [resolventLoad, map_sub, smul_sub]
  abel

theorem stateStep_comparison (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x y : X) (f g : StrongDual ℝ V) :
    ‖stateStep I P A self shifted h positive x f - stateStep I P A self shifted h positive y g‖ ^ 2 +
      ‖(stateStep I P A self shifted h positive x f - stateStep I P A self shifted h positive y g) -
        (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 + h / 2 * ‖f - g‖ ^ 2 := by
  have energy := discrete_energy_bound I P A self positive (x - y) (f - g) _
    (resolvent_spec I P A self shifted h positive (x - y) (f - g))
  rw [resolvent_sub, map_sub] at energy
  exact energy

theorem stateStep_same_load_contraction (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x y : X) (f : StrongDual ℝ V) :
    ‖stateStep I P A self shifted h positive x f - stateStep I P A self shifted h positive y f‖ ≤ ‖x - y‖ := by
  have comparison := stateStep_comparison I P A self shifted h positive x y f f
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at comparison
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    ((le_add_of_nonneg_right (sq_nonneg _)).trans comparison)

end
end Navier.Semantics.FreeSurfaceImplicitHilbertStep
