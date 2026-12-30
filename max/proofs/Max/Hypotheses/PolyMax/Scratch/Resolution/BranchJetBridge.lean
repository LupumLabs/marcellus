import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk
import Mathlib.Analysis.Complex.RealDeriv

/-! # The measured scalar is intrinsic to the physical inverse chart

Every compatible continuation has the same derivatives at the center.
The coefficient test can be performed entirely on the real residual.
Any second disk then gives an independent upper bound on that test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBridge

open Electrostatics BranchChartLine BranchJetDisk Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {n L M k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ A σ B : ℝ} {f g : ℂ → ℂ} {C : Param p q x e L M}

theorem transfer {u : ℝ → ℝ} (an : AnalyticAt ℂ f 0)
    (eq : ∀ᶠ t : ℝ in 𝓝 0, f t = (u t : ℂ)) (k : ℕ) :
    iteratedDeriv k f 0 = Complex.ofReal (iteratedDeriv k u 0) := by
  induction k generalizing f u with
  | zero => simpa using eq.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    apply ih an.deriv
    have h : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℂ f t :=
      Complex.continuous_ofReal.continuousAt.eventually
        (by simpa only [Complex.ofReal_zero] using an.eventually_analyticAt)
    filter_upwards [h,eq.eventually_nhds] with t ht same
    have complex := ht.differentiableAt.hasDerivAt
    have real : HasDerivAt u (deriv f t).re t := by
      refine complex.real_of_complex.congr_of_eventuallyEq ?_
      filter_upwards [same] with s hs
      simp only [hs,Complex.ofReal_re]
    exact complex.comp_ofReal.unique
      (real.differentiableAt.hasDerivAt.ofReal_comp.congr_of_eventuallyEq same)

theorem derivative (h : Disk C f ρ A) (k : ℕ) :
    iteratedDeriv k f 0 = Complex.ofReal (iteratedDeriv k (residual C) 0) := by
  refine transfer (h.hol.analyticAt (closedBall_mem_nhds _ (by linarith [h.pos]))) ?_ k
  filter_upwards [closedBall_mem_nhds 0 h.pos] with t ht
  exact h.physical _ (by simpa [Real.norm_eq_abs] using ht)

theorem measured (h : Disk C f ρ A) :
    Signal f ρ A k J ↔ 0 < A ∧
      (k.factorial:ℝ)*A ≤ 2^J * ((5*ρ)^k * |iteratedDeriv k (residual C) 0|) := by
  rw [Signal,derivative h,Complex.norm_real,Real.norm_eq_abs]

theorem payment (h : Disk C f ρ A) (test : Signal f ρ A k J)
    (other : Disk C g σ B) (smaller : ρ ≤ σ) : A ≤ 2^J * B := by
  have sp := other.pos
  have rate := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by positivity : 0 < 5*σ) (other.hol.diffContOnCl_ball (Set.Subset.refl _)) other.bound
  rw [le_div_iff₀' (by positivity),derivative other] at rate
  have pay := test.2
  rw [derivative h] at pay
  have le : (5*ρ)^k ≤ (5*σ)^k :=
    pow_le_pow_left₀ (by linarith [h.pos]) (by linarith) k
  have bound := (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans rate
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k.factorial:ℝ))
  exact pay.trans ((mul_le_mul_of_nonneg_left bound (by positivity)).trans (le_of_eq (by ring)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBridge
