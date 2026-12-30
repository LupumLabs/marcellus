import Max.Hypotheses.PolyMax.Splitting.Crossing
import Max.Hypotheses.PolyMax.Splitting.Selection
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # A fixed target for a strength perturbation

Write F for the old field and G for the field of the perturbation.
Fix b = G(x). Near x a rank-one correction sends G(y) to b while
fixing the hyperplane orthogonal to b. Thus F + sG = 0 becomes a
line condition with fixed target −b and the same principal part.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics OneSite Filter Topology Set MeasureTheory Asymptotics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q e : Fin n → ℝ} {x : Space}

theorem add_strength (p : Fin n → Space) (q e : Fin n → ℝ) (a : ℝ) (y : Space) :
    field p (q + a • e) y = field p q y + a • field p e y := by
  simp only [field,weight,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,mul_div_assoc,
    add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

private def adjust (b u v : Space) := u + (⟪b,u⟫ / ⟪b,v⟫) • (b - v)

private theorem adjust_eq {b u v : Space} (hb : b ≠ 0) (hv : ⟪b,v⟫ ≠ 0) (a : ℝ) :
    u + a • v = 0 ↔ adjust b u v = a • (-b) := by
  unfold adjust
  constructor
  · intro eq
    rw [eq_neg_of_add_eq_zero_left eq,inner_neg_right,real_inner_smul_right,neg_div,
      mul_div_cancel_right₀ _ hv,neg_smul,smul_sub,smul_neg]
    abel
  intro eq
  have dot := congrArg (fun z : Space => ⟪b,z⟫) eq
  simp only [inner_add_right,real_inner_smul_right,inner_sub_right,inner_neg_right] at dot
  have coeff : ⟪b,u⟫ / ⟪b,v⟫ = -a := by
    apply mul_right_cancel₀ (inner_self_ne_zero.mpr hb)
    rw [mul_sub,div_mul_cancel₀ _ hv] at dot
    linarith only [dot]
  rw [coeff,neg_smul,smul_sub,smul_neg] at eq
  rw [eq_sub_of_add_eq eq]
  abel

private def response (p : Fin n → Space) (q e : Fin n → ℝ) (x y : Space) :=
  adjust (field p e x) (field p q y) (field p e y)

private theorem chart (hx : x ∈ isolatedLocus p q) (ne : field p e x ≠ 0) :
    LineChart p 0 q e x (-field p e x) (response p q e x) := by
  refine ⟨by simp [response,adjust,hx.1.2],?_⟩
  have cont (r : Fin n → ℝ) {y : Space} (off : ∀ i, y ≠ p i) :
      ContinuousAt (field p r) y := (analyticAt_field off r).continuousAt
  have away : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1.1 i)
  have clear : ∀ᶠ y in 𝓝 x, ⟪field p e x,field p e y⟫ ≠ 0 :=
    (continuousAt_const.inner (cont e hx.1.1)).eventually_ne (inner_self_ne_zero.mpr ne)
  filter_upwards [away,clear,hx.2] with y off hv iso
  have eq (a : ℝ) :
      Equilibrium (p + a • (0 : Fin n → Space)) (q + a • e) y ↔
        response p q e x y = a • (-field p e x) := by
    rw [smul_zero,add_zero,Equilibrium,and_iff_right off,add_strength]
    exact adjust_eq ne hv a
  refine ⟨off,?_,fun h => iso ?_,eq⟩
  · exact (cont q off).add (((continuousAt_const.inner (cont q off)).div
      (continuousAt_const.inner (cont e off)) hv).smul (continuousAt_const.sub (cont e off)))
  · simpa using (eq 0).mpr (by rw [h,zero_smul])

private theorem error (off : ∀ i, x ≠ p i) (ne : field p e x ≠ 0) (q : Fin n → ℝ) :
    (fun y => response p q e x y - field p q y) =o[𝓝 x] field p q := by
  let b := field p e x
  have hg := (analyticAt_field off e).continuousAt
  have cont : ContinuousAt (fun y =>
      ‖b‖ / |⟪b,field p e y⟫| * ‖b-field p e y‖) x :=
    (continuousAt_const.div (continuousAt_const.inner hg).abs
      (abs_ne_zero.mpr (inner_self_ne_zero.mpr ne))).mul (continuousAt_const.sub hg).norm
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [cont.eventually (gt_mem_nhds (a := ε) (by simpa [b] using hε))] with y h
  rw [response,adjust,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_div]
  calc
    _ ≤ ‖b‖ * ‖field p q y‖ / |⟪b,field p e y⟫| * ‖b-field p e y‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _)
        (abs_nonneg _)) (norm_nonneg _)
    _ = ‖b‖ / |⟪b,field p e y⟫| * ‖b-field p e y‖ * ‖field p q y‖ := by ring
    _ ≤ ε * ‖field p q y‖ := mul_le_mul_of_nonneg_right (le_of_lt h) (norm_nonneg _)

/-- Either sign of the same perturbation is allowed at each point. -/
def Paired (p : Fin n → Space) (q : Fin n → ℝ) :=
  Opposite.Pair (fun h => Equilibrium p (q + h))

theorem paired_of_section {H : Space → Space} {k : ℕ} {U : Set Space}
    (hx : x ∈ isolatedLocus p q) (hU : U ∈ 𝓝 x) (ne : field p e x ≠ 0)
    (principal : Principal (field p q) x H k)
    (s : PowerSection H (-field p e x)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Paired p q U e t := by
  have hit := (chart hx ne).opposite_hits (A := ContinuousLinearEquiv.refl ℝ Space)
    hU (neg_ne_zero.mpr ne) principal (error hx.1.1 ne q) s
  simp only [smul_zero,add_zero] at hit
  filter_upwards [hit] with t h
  obtain ⟨y,hy,z,hz,pos,neg,fy,fz⟩ := h
  exact ⟨y,hy,z,hz,fun eq => (eq ▸ pos : 0 < s.height x z).not_ge neg.le,fy,fz⟩

end
end Max.Hypotheses.PolyMax.Strength
