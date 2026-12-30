import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldResponse

/-! # The determinant derivative along the critical axis holds charge fixed

The demanded increment is stationary in the kernel direction.
The chain rule therefore gives the same first variation when the
strength is frozen at its event value. This identity is directional.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDemand

open Electrostatics Challenge Folds Prepared Polar FoldSection EventPhysical EventModel

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x v : Space}

def det (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := (coeff p q x).det

theorem physical (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    det p q x = LinearMap.det (fderiv ℝ (field p q) x).toLinearMap := by
  rw [det,coeff,LinearMap.det_toMatrix]

def joint (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (s : ℝ × Space) :=
  det p (line p q i s.1).2 s.2

theorem diff (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    DifferentiableAt ℝ (joint p q i) (u,x) := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have entry (a b : Axis) : DifferentiableAt ℝ
      (fun s : ℝ × Space => coeff p (line p q i s.1).2 s.2 a b) (u,x) := by
    let e := EuclideanSpace.single b (1:ℝ)
    have test := smooth_test (e := (u,x)) (f := fun s : ℝ × Space => line p q i s.1)
      (g := Prod.snd) (h := fun _ => e) (sm.contDiffAt.comp _ contDiffAt_fst) contDiffAt_snd
      contDiffAt_const (by simpa only [line,Generic.sites] using off)
    have slot := (EuclideanSpace.proj a : Space →L[ℝ] ℝ).differentiableAt.comp (u,x)
      (test.snd.snd.differentiableAt one_ne_zero)
    refine slot.congr_of_eventuallyEq ?_
    have away : ∀ᶠ s : ℝ × Space in 𝓝 (u,x), ∀ j, s.2 ≠ p j :=
      eventually_all.mpr fun j => continuousAt_snd.eventually_ne (off j)
    filter_upwards [away] with s hs
    simp only [Function.comp_apply,coeff,LinearMap.toMatrix_apply,basis,
      OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe,fderiv_field hs,Folds.test,e,line,Generic.sites]
    rfl
  unfold joint det
  simp only [Matrix.det_fin_three]
  fun_prop

def moving (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (y : Space) :=
  det p (adjusted p q i y) y

theorem freeze (crit : Critical (height p q i x) x v) :
    DifferentiableAt ℝ (moving p q i) x ∧
      fderiv ℝ (moving p q i) x v = fderiv ℝ (det p (adjusted p q i x)) x v := by
  obtain ⟨di,stat⟩ := PolarRegular.stationary crit
  have off : ∀ j, x ≠ p j := by simpa only [FoldSection.shifted] using crit.root.1
  have d := (diff off q i (increment p q i x)).hasFDerivAt
  have a := d.comp (f := fun y => (increment p q i y,id y)) x
    (di.hasFDerivAt.prodMk (hasFDerivAt_id x))
  have b := d.comp x (hasFDerivAt_prodMk_right (increment p q i x) x)
  refine ⟨a.differentiableAt,?_⟩
  have ma : fderiv ℝ (moving p q i) x = _ := a.fderiv
  have mb : fderiv ℝ (det p (adjusted p q i x)) x = _ := b.fderiv
  rw [ma,mb,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,stat]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDemand
