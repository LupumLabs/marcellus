import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticLine

/-! # Signed normalization at a real quartic peak

An absolute maximum may have either sign. Divide by its signed
value and align the maximizing direction with coordinate 1. The
reciprocal is charged to a single lower bound on the real sphere.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPeak

open BranchQuarticTensor BranchQuarticLine HeightMomentFrame NormedSpace Metric
open BranchBinarySlice
open BranchHarmonicCubic (unit)
open BranchHarmonicPeak (orthogonal)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {u : Fin n → Space} {b : Fin n → ℝ}

/-- Detecting just one large real response suffices. -/
def Large (u : Fin n → Space) (b : Fin n → ℝ) (K : ℕ) : Prop :=
  ∃ v, ‖v‖ = 1 ∧ 1 ≤ 2^K * |quart u b v|

structure Peak (u : Fin n → Space) (b : Fin n → ℝ) : Prop where
  value : quart u b (basis 1) = 1
  bound : ∀ v, |quart u b v| ≤ ‖v‖^4

theorem Peak.transport (h : Peak u b) (U : Frame) (fix : U (basis 1) = basis 1) :
    Peak (U ∘ u) b := by
  constructor
  · rw [← fix,rotate,h.value]
  intro w
  obtain ⟨v,rfl⟩ := U.surjective w
  rw [rotate,U.norm_map]
  exact h.bound v

theorem normalize (high : Large u b K) :
    ∃ (U : Frame) (r : ℝ), |r| ≤ 2^K ∧ Peak (U ∘ u) (r • b) := by
  obtain ⟨v,unitv,lower⟩ := high
  have hv : v ∈ sphere (0:Space) 1 := by rw [mem_sphere,dist_zero_right,unitv]
  obtain ⟨e,mem,best⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨v,hv⟩
    (continuous_quart u b).abs.continuousOn
  rw [mem_sphere,dist_zero_right] at mem
  have test (w : Space) (one : ‖w‖ = 1) : |quart u b w| ≤ |quart u b e| :=
    best (show w ∈ sphere (0:Space) 1 by rw [mem_sphere,dist_zero_right,one])
  have hi := lower.trans (mul_le_mul_of_nonneg_left (test v unitv) (by positivity))
  have pos : 0 < |quart u b e| := pos_of_mul_pos_right (zero_lt_one.trans_le hi) (by positivity)
  let U := Submodule.reflection (ℝ ∙ (e-basis 1))ᗮ
  have hit : U e = basis 1 := Submodule.reflection_sub (mem.trans (unit 1).symm)
  refine ⟨U,(quart u b e)⁻¹,?_,?_,?_⟩
  · rwa [abs_inv,← one_div,div_le_iff₀ pos]
  · rw [← hit,rotate,adjust,inv_mul_cancel₀ (abs_pos.mp pos)]
  intro w
  obtain ⟨z,rfl⟩ := U.surjective w
  rw [rotate,adjust,U.norm_map,abs_mul,abs_inv,inv_mul_le_iff₀ pos]
  by_cases zero : z = 0
  · rw [zero]
    simp [quart,form,piece]
  have h := mul_le_mul_of_nonneg_left (test _ (norm_normalize zero)) (pow_nonneg (norm_nonneg z) 4)
  rw [← abs_of_nonneg (pow_nonneg (norm_nonneg z) 4),← abs_mul,← BranchQuarticTensor.scale,
    norm_smul_normalize,
    abs_of_nonneg (pow_nonneg (norm_nonneg z) 4),mul_comm] at h
  exact h

theorem Peak.stationary (h : Peak u b) {w : Space} (one : ‖w‖ = 1)
    (perp : ⟪basis 1,w⟫ = 0) :
    form u b (basis 1) (basis 1) (basis 1) w = 0 := by
  let e := basis 1
  let B := form u b e e e w
  let C := form u b e e w w
  let D := form u b e w w w
  let E := quart u b w
  let F (t : ℝ) := 1 + 4*t*B + 6*t^2*C + 4*t^3*D + t^4*E - (1+t^2)^2
  have mx : IsLocalMax F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have sq : ‖e + t • w‖^2 = 1 + t^2 := by
      rw [norm_add_sq_real,real_inner_smul_right,perp,unit,norm_smul,one,mul_one,
        Real.norm_eq_abs,sq_abs]
      ring
    have high : quart u b ((1:ℝ) • e + t • w) ≤ (1+t^2)^2 := by
      rw [one_smul,← sq,← pow_mul]
      exact (le_abs_self _).trans (h.bound _)
    rw [line,show quart u b e = 1 from h.value] at high
    change F t ≤ F 0
    unfold F B C D E
    linarith only [high]
  have d : HasDerivAt F (4*B) 0 := by
    have id := hasDerivAt_id' (0:ℝ)
    have a := ((id.const_mul 4).mul_const B).const_add 1
    have c := (((id.fun_pow 2).const_mul 6).mul_const C)
    have f := (((id.fun_pow 3).const_mul 4).mul_const D)
    have t := (id.fun_pow 4).mul_const E
    have r := ((id.fun_pow 2).const_add 1).fun_pow 2
    simpa [F] using! ((((a.fun_add c).fun_add f).fun_add t).fun_sub r)
  exact (mul_eq_zero.mp (mx.hasDerivAt_eq_zero d)).resolve_left (by norm_num)

theorem Peak.axis (h : Peak u b) (a : Fin 3) (other : a ≠ 1) :
    form u b (basis 1) (basis 1) (basis 1) (basis a) = 0 :=
  h.stationary (unit a) (orthogonal other.symm)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPeak
