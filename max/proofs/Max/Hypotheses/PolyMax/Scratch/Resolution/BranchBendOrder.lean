import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Vanishing measured by a real power on a neighborhood

For a real analytic curve, a bound by |t|^d is equivalent to exact
vanishing of all coefficients of degree below d. This form allows
norm estimates on a bent inverse branch to recover coefficients of
a straight field restriction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendOrder

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : ℝ → E} {d k : ℕ} {A : ℝ}

def Quiet (f : ℝ → E) (d : ℕ) := ∀ k < d, iteratedDeriv k f 0 = 0

theorem upper (an : AnalyticAt ℝ f 0) (low : Quiet f d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝 (0:ℝ), ‖f t‖ ≤ A*|t|^d := by
  obtain ⟨g,hg,eq⟩ := (natCast_le_analyticOrderAt an).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mpr low)
  refine ⟨‖g 0‖+1,by positivity,?_⟩
  have le : ∀ᶠ t in 𝓝 (0:ℝ), ‖g t‖ < ‖g 0‖+1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (by linarith)
  filter_upwards [eq,le] with t ht small
  rw [ht,sub_zero,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right small.le (by positivity)

theorem recover (an : AnalyticAt ℝ f 0)
    (le : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t‖ ≤ A*|t|^d) : Quiet f d := by
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mp
  by_contra! small
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_lt small)
  obtain ⟨g,hg,nz,eq⟩ := an.analyticOrderAt_eq_natCast.mp hm.symm
  have md : m < d := ENat.coe_lt_coe.mp (hm.trans_lt small)
  have right : ContinuousAt (fun t : ℝ => A * |t|^(d-m)) 0 := by fun_prop
  have endpt : ‖g 0‖ ≤ A * |(0:ℝ)|^(d-m) := by
    apply le_of_tendsto_of_tendsto (hg.continuousAt.norm.continuousWithinAt
      (s := {0}ᶜ)) right.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,le.filter_mono nhdsWithin_le_nhds,
      eq.filter_mono nhdsWithin_le_nhds] with t nt h same
    have h0 : t ≠ 0 := nt
    rw [same,sub_zero,norm_smul,Real.norm_eq_abs,abs_pow] at h
    apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr h0) m)
    refine h.trans_eq ?_
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le md.le]
  simp only [abs_zero,zero_pow (Nat.sub_ne_zero_of_lt md),mul_zero] at endpt
  exact nz (norm_le_zero_iff.mp endpt)

omit [CompleteSpace E] in
theorem lower (low : Quiet f (d+1)) : Quiet (deriv f) d := by
  intro k hk
  rw [← iteratedDeriv_succ']
  exact low _ (by omega)

theorem agree (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (le : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t-g t‖ ≤ A*|t|^d) (hk : k < d) :
    iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  have zero := recover (hf.sub hg) le k hk
  rwa [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_eq_zero] at zero

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendOrder
