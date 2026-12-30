import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsOuter
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMixed
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # Positive derivative on both sides outside the cluster

For sufficiently small t>0, the height derivative dominates
(t h²)^m whenever |z| lies between Ah and a fixed radius. This
costs one less power of h than the perturbation of the response.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSteep

open BranchPairsOuter BranchPairsScale BranchCircleMixed Filter Topology Metric
open scoped ContDiff

set_option autoImplicit false
noncomputable section

theorem near (m : ℕ) :
    ∀ᶠ w : Params in 𝓝 0, 0 < w.1.1 → w.2 ≠ 0 →
      (w.1.1*w.2^2)^m < deriv (axial m w.1.1 (w.1.2*w.2)) w.2 := by
  obtain ⟨U,cu,base,eq⟩ := joint m
  have one : 1 < vertical U 1 (0,1) := by
    rw [value cu,iteratedDeriv_one,show (fun y => U (0,y)) = fun y => 2*y^(2*m+1)
      from funext base,deriv_const_mul_field,
      ((hasDerivAt_id' (1:ℝ)).fun_pow (2*m+1)).deriv]
    push_cast
    simp
    linarith
  have lim : Tendsto (fun w : Params => (w,(1:ℝ))) (𝓝 0) (𝓝 (0,1)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [lim.eventually eq.eventually_nhds,
    lim.eventually ((regular cu 1).continuousAt.eventually (lt_mem_nhds one)),
    lim.eventually (cu.eventually (by simp))] with w hw high c tp nz
  have line : Tendsto (fun y => (w,y)) (𝓝 (1:ℝ)) (𝓝 (w,1)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have same : (fun y => axial m w.1.1 (w.1.2*w.2) (w.2*y)) =ᶠ[𝓝 1]
      fun y => w.1.1^m * w.2^(2*m+1) * U (w,y) := line.eventually hw
  have rate := same.deriv_eq
  rw [deriv_comp_mul_left w.2 (axial m w.1.1 (w.1.2*w.2)),mul_one,smul_eq_mul,
    deriv_const_mul_field] at rate
  rw [value c,iteratedDeriv_one] at high
  have e : deriv (axial m w.1.1 (w.1.2*w.2)) w.2 =
      (w.1.1*w.2^2)^m * deriv (fun y => U (w,y)) 1 := by
    apply mul_left_cancel₀ nz
    rw [rate,mul_pow]
    ring
  rw [e]
  exact lt_mul_of_one_lt_right (pow_pos (mul_pos tp (sq_pos_of_ne_zero nz)) m) high

theorem outside (m : ℕ) :
    ∃ A > 1, ∃ r > 0, ∀ t h z : ℝ, 0 < t → t < r → 0 < h → A*h ≤ |z| → |z| ≤ r →
      (t*h^2)^m < deriv (axial m t h) z := by
  obtain ⟨d,dp,ok⟩ := Metric.eventually_nhds_iff.mp (near m)
  let A := 1+2/d
  have large : 1 < A := by unfold A; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨A,large,d/2,half_pos dp,fun t h z tp sm hp lo hi => ?_⟩
  have hz := (lt_mul_of_one_lt_left hp large).trans_le lo
  have nz := abs_pos.mp (hp.trans hz)
  have low : |h/z| < d := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ (hp.trans hz)]
    have k := mul_le_mul_of_nonneg_left lo dp.le
    unfold A at k
    field_simp at k
    nlinarith
  have inside : dist (((t,h/z),z) : Params) 0 < d := by
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff,
      abs_of_pos tp]
    exact ⟨⟨by linarith,low⟩,by linarith⟩
  have high : (t*z^2)^m < deriv (axial m t (h/z*z)) z := ok inside tp nz
  rw [div_mul_cancel₀ _ nz] at high
  have le := pow_le_pow_left₀ (by positivity : 0 ≤ t*h^2)
    (mul_le_mul_of_nonneg_left (show h^2 ≤ z^2 by
      simpa using pow_le_pow_left₀ hp.le hz.le 2) tp.le) m
  exact le.trans_lt high

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSteep
