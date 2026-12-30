import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceOnto
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldHeight

/-! # A fixed spatial ball with an exact real quadratic model

Use the same signed square-root coordinate on all nearby parameter slices.
The smaller interval for the reverse inclusion is chosen after the ball.
The chart covers every spatial zero in that ball, including a possible
zero at the singular value. This statement is about the real fibers.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceChart

open Set Filter Topology FoldParameter FoldAcceleration TraceValley TraceSignature

set_option autoImplicit false
noncomputable section


variable {F : X → Space} {u b : ℝ} {x v : Space} {A : X →L[ℝ] ℝ} {γ : ℝ → X}

def level (b : ℝ) : X →L[ℝ] ℝ := b • ContinuousLinearMap.fst ℝ ℝ Space

theorem test (c : Chart F (u,x) v A γ) (up : 0 < b * (acc γ (A (u,x))).1) :
    ∃ l r, Valley (level b ∘ γ) (A (u,x)) l r := by
  have d := (level b).hasFDerivAt.comp_hasDerivAt _ c.speed
  apply TraceValley.choose ((level b).contDiff.contDiffAt.comp _ c.smooth)
  · rw [d.deriv]
    exact mul_zero _
  rw [coordinate c.smooth]
  exact up

def fiber (F : X → Space) (s R : ℝ) (x : Space) :=
  {y | y ∈ Metric.ball x R ∧ F (s,y) = 0}

theorem normal (c : Chart F (u,x) v A γ) (up : 0 < b * (acc γ (A (u,x))).1) :
    ∃ code : X → ℝ, ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 u,
      BijOn (fun y => code (s,y)) (fiber F s R x) (realRoots (b*(s-u))) := by
  let a := A (u,x)
  let g := level b ∘ γ
  obtain ⟨l,r,V⟩ := test c up
  have near : Icc l r ∈ 𝓝 a := Icc_mem_nhds V.lo V.hi
  have inv := c.back.and (A.continuous.continuousAt.eventually near)
  obtain ⟨U,hU,W,hW,back⟩ := mem_nhds_prod_iff.mp inv
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp hW
  have center : g a = b*u := by
    change level b (γ (A (u,x))) = _
    rw [c.center]
    rfl
  refine ⟨coord g a ∘ A,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with R (pos : 0 < R) le
  have tail : ∀ᶠ t in 𝓝 a, (γ t).2 ∈ Metric.ball x R :=
    c.speed.continuousAt.snd.eventually (by
      change Metric.ball x R ∈ 𝓝 (γ (A (u,x))).2
      rw [c.center]
      exact Metric.ball_mem_nhds _ pos)
  have hit := TraceOnto.near V (tail.and c.branch)
  have shift : Tendsto (fun s => b*(s-u)) (𝓝 u) (𝓝 0) := by
    have h : Continuous (fun s => b * (s-u)) := by fun_prop
    simpa using h.tendsto u
  filter_upwards [hU,shift.eventually hit] with s hs surj
  have recover (y) (hy : y ∈ fiber F s R x) :
      γ (A (s,y)) = (s,y) ∧ A (s,y) ∈ Icc l r := by
    have inc := ball (Metric.ball_subset_ball (le_of_lt le) hy.1)
    have k := back (show (s,y) ∈ U ×ˢ W from ⟨hs,inc⟩)
    exact ⟨k.1 hy.2,k.2⟩
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨e,m⟩ := recover y hy
    change coord g a (A (s,y)) ^ 2 = _
    rw [square V m]
    change g (A (s,y)) - g a = _
    rw [show g (A (s,y)) = b*s by change level b (γ (A (s,y))) = _; rw [e]; rfl,
      center,mul_sub]
  · intro y hy z hz eq
    obtain ⟨e,m⟩ := recover y hy
    obtain ⟨f,n⟩ := recover z hz
    exact congrArg Prod.snd (e.symm.trans ((congrArg γ (injective V m n eq)).trans f))
  intro z hz
  obtain ⟨t,⟨mem,h,zero⟩,e,q⟩ := surj z hz
  change g t = g a + b*(s-u) at e
  rw [center,mul_sub,add_sub_cancel] at e
  have w : (γ t).1 = s := mul_left_cancel₀ (left_ne_zero_of_mul up.ne') e
  refine ⟨(γ t).2,⟨mem,?_⟩,?_⟩
  · rw [← w,Prod.mk.eta]
    exact zero
  change coord g a (A (s,(γ t).2)) = z
  rw [← w,Prod.mk.eta,h]
  exact q

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceChart
