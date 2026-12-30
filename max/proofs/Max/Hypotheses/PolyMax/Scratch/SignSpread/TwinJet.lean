import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayCalculus

/-! # Partial derivatives along a moving rescaled axis

Keep both small physical parameters when testing smoothness. Only the
last coordinate varies in a scalar derivative.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinJet

open Filter Topology

set_option autoImplicit false
noncomputable section

abbrev Box := ℝ × ℝ × ℝ

def slice (f : Box → ℝ) (δ ε : ℝ) (u : ℝ) := f (δ,ε,u)

def rate (f : Box → ℝ) (x : Box) := deriv (slice f x.1 x.2.1) x.2.2

variable {f : Box → ℝ} {x : Box}

theorem along (h : DifferentiableAt ℝ f x) :
    HasDerivAt (slice f x.1 x.2.1) (fderiv ℝ f x (0,0,1)) x.2.2 := by
  have d : HasDerivAt (fun u => (x.1,x.2.1,u)) (0,0,1) x.2.2 :=
    (hasDerivAt_const _ x.1).prodMk ((hasDerivAt_const _ x.2.1).prodMk (hasDerivAt_id' _))
  exact h.hasFDerivAt.comp_hasDerivAt _ d

theorem scalar (h : DifferentiableAt ℝ f x) :
    HasDerivAt (slice f x.1 x.2.1) (rate f x) x.2.2 :=
  (along h).differentiableAt.hasDerivAt

theorem smooth {m : ℕ} (h : ContDiffAt ℝ (m+1) f x) :
    ContDiffAt ℝ m (rate f) x := by
  have d := h.fderiv_right (m := m) le_rfl
  have a : ContDiffAt ℝ m (fun y => fderiv ℝ f y (0,0,1)) x := d.clm_apply contDiffAt_const
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by simp)] with y hy
  exact (along (hy.differentiableAt (by simp))).deriv

theorem both (h : ContDiffAt ℝ 2 f x) :
    HasDerivAt (slice f x.1 x.2.1) (rate f x) x.2.2 ∧
    HasDerivAt (deriv (slice f x.1 x.2.1)) (rate (rate f) x) x.2.2 :=
  ⟨scalar (h.differentiableAt (by decide)),scalar ((smooth (m := 1) h).differentiableAt (by simp))⟩

theorem continuous (h : ContDiffAt ℝ 2 f x) :
    ContinuousAt (rate f) x ∧ ContinuousAt (rate (rate f)) x :=
  ⟨(smooth (m := 1) h).continuousAt,
    (smooth (m := 0) (smooth (m := 1) h)).continuousAt⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinJet
