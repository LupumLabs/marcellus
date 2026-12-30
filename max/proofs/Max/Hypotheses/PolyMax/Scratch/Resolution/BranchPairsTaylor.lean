import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellMoment
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrder
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendOrder

/-! # Real inverse-cube response to a change of squared distance

The actual Taylor multiplier is the same alternating factor as for
signed axial shell data. Its magnitude is at least one in every
order, so normalizing the j-th moment never introduces a pole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTaylor

open BranchJetShellMoment Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

def atom (x t : ℝ) := 1 / Real.sqrt (1+x*t)^3

theorem live (k : ℕ) : factor k ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le (gain k))

theorem smooth (x : ℝ) : ContDiffAt ℝ ω (atom x) 0 := by
  have c : ContDiffAt ℝ ω (fun t : ℝ => 1+x*t) 0 := by fun_prop
  exact contDiffAt_const.div ((c.sqrt (by simp)).pow 3) (by simp)

def term (x : ℝ) (k : ℕ) (t : ℝ) :=
  (k.factorial:ℝ) * factor k * x^k / Real.sqrt (1+x*t)^(2*k+3)

theorem step {x t : ℝ} (pos : 0<1+x*t) (k : ℕ) :
    HasDerivAt (term x k) (term x (k+1) t) t := by
  have d := (((hasDerivAt_id' t).const_mul x).const_add 1).sqrt pos.ne'
  have p := Real.sqrt_pos.mpr pos
  have h := (hasDerivAt_const t ((k.factorial:ℝ)*factor k*x^k)).fun_div
    (d.fun_pow (2*k+3)) (pow_ne_zero _ p.ne')
  apply h.congr_deriv
  rw [term,BranchJetShellMoment.step,Nat.factorial_succ]
  simp only [show 2*k+3-1=2*k+2 by omega,show 2*(k+1)+3 = 2*k+2+3 by omega,
    show 2*k+3=2*k+2+1 by omega]
  push_cast
  rw [pow_add _ (2*k+2) 3,pow_add _ (2*k+2) 1]
  field_simp
  ring

theorem derivative (x : ℝ) (k : ℕ) :
    iteratedDeriv k (atom x) =ᶠ[𝓝 0] term x k := by
  induction k with
  | zero =>
    filter_upwards with t
    norm_num [term,atom,factor,HeightAdaptiveOrder.poly]
  | succ k ih =>
    have c : Continuous (fun t : ℝ => 1+x*t) := by fun_prop
    filter_upwards [ih.eventuallyEq_nhds,
      c.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+x*0))] with t eq pos
    rw [iteratedDeriv_succ,eq.deriv_eq,(step pos k).deriv]

theorem at_zero (x : ℝ) (k : ℕ) :
    iteratedDeriv k (atom x) 0 = (k.factorial:ℝ)*factor k*x^k := by
  simpa [term] using (derivative x k).self_of_nhds

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTaylor
