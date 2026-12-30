import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPhysical

/-! # Departure from an original regular root

Use the exact implicit branch for positive physical time. The
spatial derivative v at time zero solves D F v + F_(Q-q) = 0.
The conclusion concerns a germ only.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTangent

open Electrostatics SignSpread EventModel Set Filter Topology
open JointWeakDeleteSpine JointWeakDeleteMerge JointMixedSliceMap JointMixedLocus

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {x : Space}

theorem branch (reg : Nondegenerate p q x) (Q : Fin n → ℝ) :
    ∃ g : ℝ → Space, g 0 = x ∧ ContDiffAt ℝ 1 g 0 ∧
      ∀ᶠ t in 𝓝 0, Equilibrium p (load q Q t) (g t) := by
  let F := fun t => field p (load q Q t)
  have eq : F 0 = field p q := by simp [F,load]
  have smooth : ContDiffAt ℝ 1 (Function.uncurry F) (0,x) := by
    let f := fun z : Point => (load q Q z.1,z.2)
    have cf : ContDiff ℝ 1 f := by unfold f load; fun_prop
    change ContDiffAt ℝ 1 (Function.uncurry (field p) ∘ f) (0,x)
    exact (Transport.smooth (load q Q 0) reg.1.1).comp (0,x) cf.contDiffAt
  have hd : fderiv ℝ (F 0) x =
      fderiv ℝ (Function.uncurry F) (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ Space := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).prodMk (hasFDerivAt_id x)
    exact ((smooth.differentiableAt one_ne_zero).hasFDerivAt.comp x hi).fderiv
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr reg.2
  have hinv : (fderiv ℝ (Function.uncurry F) (0,x) ∘L
      ContinuousLinearMap.inr ℝ ℝ Space).IsInvertible := by
    rw [← hd,eq]
    exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, hu.unit_spec⟩
  let g := smooth.implicitFunction one_ne_zero hinv
  have hg : g 0 = x := smooth.implicitFunction_apply_self one_ne_zero hinv
  have cg : ContDiffAt ℝ 1 g 0 := smooth.contDiffAt_implicitFunction one_ne_zero hinv
  have away : ∀ᶠ t in 𝓝 0, ∀ l, g t ≠ p l :=
    eventually_all.mpr fun l => cg.continuousAt.eventually_ne (hg.trans_ne (reg.1.1 _))
  refine ⟨g,hg,cg,?_⟩
  filter_upwards [smooth.eventually_apply_implicitFunction one_ne_zero hinv,away] with t ht off
  exact ⟨off,ht.trans ((congrFun eq x).trans reg.1.2)⟩

theorem derivative (reg : Nondegenerate p q x) {g : ℝ → Space}
    (e : g 0 = x) (cg : ContDiffAt ℝ 1 g 0)
    (ok : ∀ᶠ t in 𝓝 0, Equilibrium p (load q Q t) (g t)) :
    fderiv ℝ (field p q) x (deriv g 0) + field p (Q-q) x = 0 := by
  have dg := (cg.differentiableAt one_ne_zero).hasDerivAt
  have off : ∀ l, g 0 ≠ p l := fun l => e.trans_ne (reg.1.1 _)
  have follow (a : Fin n → ℝ) :=
    (analyticAt_field off a).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dg
  have total := (follow q).add ((hasDerivAt_id' (0:ℝ)).smul (follow (Q-q)))
  have solved : HasDerivAt (fun _ : ℝ => (0:Space))
      (fderiv ℝ (field p q) x (deriv g 0) + field p (Q-q) x) 0 := by
    simp only [e,zero_smul,one_smul,zero_add,Function.comp_apply] at total
    refine total.congr_of_eventuallyEq ?_
    filter_upwards [ok] with t ht
    change 0 = field p q (g t) + t • field p (Q-q) (g t)
    rw [← JointMixedImpulse.affine]
    exact ht.2.symm
  exact solved.unique (hasDerivAt_const _ _)

theorem germ (reg : Nondegenerate p q x) (i j : Fin n) :
    ∃ g : ℝ → Space, g 0 = x ∧ HasDerivAt g (deriv g 0) 0 ∧
      fderiv ℝ (field p q) x (deriv g 0) + field p (merge q i j-q) x = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (t,g t) ∈ component p q i j x := by
  obtain ⟨g,e,cg,ok⟩ := branch reg (merge q i j)
  refine ⟨g,e,(cg.differentiableAt one_ne_zero).hasDerivAt,derivative reg e cg ok,?_⟩
  have good := (ok.and (cg.eventually (by simp))).and
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ t : ℝ in 𝓝 0, t < 1)
  obtain ⟨l,b,⟨lo,hi⟩,all⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with t ht lt
  have during (u) (hu : u ∈ Icc (0:ℝ) t) := all (show u ∈ Ioo l b from
    ⟨lo.trans_le hu.1,hu.2.trans_lt lt⟩)
  let f := fun s => (s,g s)
  have cf : ContinuousOn f (Icc 0 t) := continuousOn_id.prodMk
    (fun u hu => (during u hu).1.2.continuousAt.continuousWithinAt)
  have sub : f '' Icc 0 t ⊆ surface p q (merge q i j) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨⟨hs.1,(during s hs).2.le⟩,Or.inl (during s hs).1.1⟩
  exact (isPreconnected_Icc.image f cf).subset_connectedComponentIn
    (show ((0:ℝ),x) ∈ f '' Icc 0 t from ⟨0,left_mem_Icc.mpr (le_of_lt ht),Prod.ext rfl e⟩)
    sub ⟨t,right_mem_Icc.mpr (le_of_lt ht),rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTangent
