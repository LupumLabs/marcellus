import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTerms

/-! # The first variation has order zero, one or three, or vanishes

The vanishing alternative is a joint condition on three signed
moments of the same direction of perturbation. No uniform separation
from that exceptional subspace is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrder

open BranchCircleFrame BranchCircleTerms Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {a b z : ℝ} {f g : ℝ → ℝ} {k : ℕ}

def Coeff (f : ℝ → ℝ) (k : ℕ) (c : ℝ) : Prop :=
  (∀ j < k, iteratedDeriv j f 0 = 0) ∧ iteratedDeriv k f 0 = (k.factorial:ℝ) * c

theorem leading (eq : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^k*g t) (cd : ContDiffAt ℝ ω g 0) :
    Coeff f k (g 0) := by
  have matchg : f =ᶠ[𝓝 0] fun t => t^k*g t := eq
  have dep (j : ℕ) : iteratedDeriv j f 0 =
      ∑ i ∈ range (j+1), (j.choose i : ℝ)*(if i = k then (k.factorial:ℝ) else 0)*
        iteratedDeriv (j-i) g 0 := by
    rw [matchg.iteratedDeriv_eq,iteratedDeriv_fun_mul
      (show ContDiffAt ℝ (j:ℕ) (fun t : ℝ => t^k) 0 by fun_prop) (cd.of_le (by simp))]
    simp only [iteratedDeriv_fun_pow_zero,apply_ite Nat.cast,Nat.cast_zero]
  constructor
  · intro j hj
    rw [dep]
    exact sum_eq_zero fun i hi => by
      rw [if_neg (show i ≠ k by rw [mem_range] at hi; omega),mul_zero,zero_mul]
  rw [dep,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  exact fun i _ hi => by rw [if_neg hi,mul_zero,zero_mul]

theorem smooth_bump : ContDiffAt ℝ ω bump 0 := by
  unfold bump
  have c : ContDiffAt ℝ ω (fun t : ℝ => 1-64*t^2) 0 := by fun_prop
  exact (contDiffAt_const.sub (c.sqrt (by norm_num))).div_const 8

theorem smooth_den : ContDiffAt ℝ ω den 0 := by
  have c : ContDiffAt ℝ ω (fun t : ℝ => 1-7*bump t/4) 0 :=
    contDiffAt_const.sub ((contDiffAt_const.mul smooth_bump).div_const 4)
  exact (contDiffAt_const.sub (contDiffAt_const.mul smooth_bump)).mul
    ((c.sqrt (by norm_num [bump])).pow 5)

theorem den_one : den 0 = 1 := by norm_num [den,BranchCircleFrame.scale,bump]

theorem den_live : ∀ᶠ t in 𝓝 (0:ℝ), den t ≠ 0 :=
  smooth_den.continuousAt.eventually_ne (by rw [den_one]; norm_num)

variable (eq : ∀ᶠ t in 𝓝 (0:ℝ), den t * f t = numerator a b z t)

include eq in
theorem constant : Coeff f 0 (-z) := by
  have h := eq.self_of_nhds
  simpa [Coeff,den_one,numerator,bump] using h

include eq in
theorem linear (hz : z = 0) : Coeff f 1 (-(21*a+8*b)) := by
  let g := fun t => -(21*a+8*b+7*b*bump t) / den t
  have hg : ContDiffAt ℝ ω g 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul smooth_bump)).neg.div smooth_den
      den_live.self_of_nhds
  have h : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^1*g t := by
    filter_upwards [eq,den_live] with t he ne
    apply mul_left_cancel₀ ne
    rw [he,numerator,hz]
    unfold g
    field_simp
    ring
  simpa [g,den_one,bump] using leading h hg

include eq in
theorem cubic (hz : z = 0) (line : 21*a+8*b = 0) : Coeff f 3 (-28*b) := by
  let g := fun t => -7*b / ((1/4-bump t)*den t)
  have st : ContDiffAt ℝ ω (fun t => (1/4-bump t)*den t) 0 :=
    (contDiffAt_const.sub smooth_bump).mul smooth_den
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), (1/4-bump t)*den t ≠ 0 :=
    st.continuousAt.eventually_ne (by norm_num [den_one,bump])
  have hg : ContDiffAt ℝ ω g 0 := contDiffAt_const.div st hp.self_of_nhds
  have h : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^3*g t := by
    filter_upwards [eq,hp,eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num),
      eventually_gt_nhds (show (-1:ℝ)/8 < 0 by norm_num)] with t he ne hi lo
    have rel := (arc (show |t| ≤ 1/8 from abs_le.mpr ⟨by linarith,hi.le⟩)).2.2
    apply mul_left_cancel₀ ne
    rw [mul_assoc,he,numerator,hz,line]
    unfold g
    rw [mul_left_comm _ (t^3),mul_div_cancel₀ _ ne]
    linear_combination 7*b*t*rel
  convert leading h hg using 1
  norm_num [g,den_one,bump]
  ring

include eq in
theorem quiet (ha : a = 0) (hb : b = 0) (hz : z = 0) : ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
  filter_upwards [eq,den_live] with t h ne
  exact (mul_eq_zero.mp (by simpa [numerator,ha,hb,hz] using h)).resolve_left ne

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrder
