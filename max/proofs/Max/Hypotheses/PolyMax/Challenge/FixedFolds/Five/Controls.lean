import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Avoid

/-! # Constructing the two auxiliary variations -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x y v a b : Space}

private theorem along (X v w : Space) (s : ℝ) :
    tidal (v+s • w) X = tidal v X + s • tidal w X := by
  rw [tidal_eq,tidal_eq,tidal_eq,inner_add_right,real_inner_smul_right]
  module

theorem scale (X v : Space) (s : ℝ) : tidal (s • v) X = s • tidal v X := by
  rw [tidal_eq,tidal_eq,real_inner_smul_right]
  module

theorem invert {X : Space} (hx : X ≠ 0) (r : Space) : ∃ w, tidal w X = r := by
  refine ⟨‖X‖^3 • r - (3*‖X‖*⟪X,r⟫/2) • X,?_⟩
  have hn := norm_ne_zero_iff.mpr hx
  rw [tidal_eq,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  match_scalars <;> field_simp
  ring

private theorem opposite_scaling {X : Space} (hx : X ≠ 0) (v b : Space)
    {c : ℝ} (hc : c ≠ 0) : quad (c • v) (c⁻¹ • b) X = quad v b X := by
  rw [quad_eq hx,quad_eq hx,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right]
  congr 1
  simp only [smul_smul]
  match_scalars <;> field_simp

theorem valid_one (span : affineSpan ℝ (Set.range p) = ⊤)
    (crit : Critical (p,q) x v) (ne : a ≠ 0 ∨ b ≠ 0)
    (zero : ∀ i, one (x,v,a,b) (p i) = 0) : Valid p q one (x,v,a,b) := by
  refine ⟨⟨crit.root,crit.unit,zero,fun i => one_smooth (crit.root.1 i) _ _ _,
    fun i => one_rank (crit.root.1 i) crit.ne ne (zero i)⟩,span,crit.ker,?_,?_⟩
  · intro i r
    obtain ⟨w,hw⟩ := invert (sub_ne_zero.mpr (crit.root.1 i)) r
    refine ⟨fun s => (x,v,a+s • w,b),by simp,by fun_prop,fun s => ?_⟩
    have h : tidal a (x-p i) + quad v b (x-p i) = 0 := zero i
    change tidal (a+s • w) (x-p i) + quad v b (x-p i) = _
    rw [along,hw,add_right_comm,h,zero_add]
  refine ⟨fun s => (x,(1+s) • v,a,(1+s)⁻¹ • b),by simp,by fun_prop (disch := norm_num),?_⟩
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), 1+s ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by simp)
  filter_upwards [near] with s hs
  refine ⟨rfl,rfl,fun i => ?_⟩
  change tidal a (x-p i) + quad ((1+s) • v) ((1+s)⁻¹ • b) (x-p i) = 0
  rw [opposite_scaling (sub_ne_zero.mpr (crit.root.1 i)) v b hs]
  exact zero i

theorem valid_two (span : affineSpan ℝ (Set.range p) = ⊤)
    (crit : Critical (p,q) x v) (away : ∀ i, y ≠ p i) (ne : x ≠ y)
    (zero : ∀ i, two (x,v,y,b) (p i) = 0) : Valid p q two (x,v,y,b) := by
  refine ⟨⟨crit.root,crit.unit,zero,fun i => two_smooth (crit.root.1 i) (away i) _ _,
    fun i => two_rank (crit.root.1 i) (away i) ne crit.ne (zero i)⟩,span,crit.ker,?_,?_⟩
  · intro i r
    obtain ⟨w,hw⟩ := invert (sub_ne_zero.mpr (crit.root.1 i)) r
    refine ⟨fun s => (x,v+s • w,y,b),by simp,by fun_prop,fun s => ?_⟩
    have h : tidal v (x-p i) - tidal b (y-p i) = 0 := zero i
    change tidal (v+s • w) (x-p i) - tidal b (y-p i) = _
    rw [along,hw,sub_eq_add_neg,add_right_comm,← sub_eq_add_neg,h,zero_add]
  refine ⟨fun s => (x,(1+s) • v,y,(1+s) • b),by simp,by fun_prop,?_⟩
  exact Eventually.of_forall fun s => ⟨rfl,rfl,fun i => by
    change tidal ((1+s) • v) (x-p i) - tidal ((1+s) • b) (y-p i) = 0
    rw [scale,scale,← smul_sub,show tidal v (x-p i) - tidal b (y-p i) = 0 from zero i,
      smul_zero]⟩

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
