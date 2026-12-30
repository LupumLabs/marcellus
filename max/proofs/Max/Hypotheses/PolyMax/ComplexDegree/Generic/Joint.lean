import Max.Hypotheses.PolyMax.ComplexRoots.Jacobian

/-! # Polynomial dependence of the spatial Jacobian on all coefficients -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι κ σ : Type} {F : Vec ι → Vec κ → Vec κ}

/-- Polynomial dependence on parameters and spatial coordinates jointly. -/
def Joint (F : Vec ι → Vec κ → Vec κ) : Prop :=
  ∀ i, CPoly (fun z : Vec (ι ⊕ κ) => F (z ∘ Sum.inl) (z ∘ Sum.inr) i)

namespace Joint

theorem substitute (h : Joint F) {a : Vec σ → Vec ι} {x : Vec σ → Vec κ}
    (ha : ∀ i, CPoly (fun z => a z i)) (hx : ∀ i, CPoly (fun z => x z i)) (i) :
    CPoly (fun z => F (a z) (x z) i) := by
  apply (h i).comp (v := fun z => Sum.elim (a z) (x z))
  rintro (j|k)
  · exact ha j
  exact hx k

variable [Fintype ι] [Fintype κ]

private theorem direction (h : Joint F) (v : Vec κ) (i : κ) :
    CPoly (fun z : Vec (ι ⊕ κ) => fderiv ℂ (F (z ∘ Sum.inl)) (z ∘ Sum.inr) v i) := by
  let f := fun z : Vec (ι ⊕ κ) => F (z ∘ Sum.inl) (z ∘ Sum.inr) i
  have eq (z : Vec (ι ⊕ κ)) :
      fderiv ℂ (F (z ∘ Sum.inl)) (z ∘ Sum.inr) v i =
        fderiv ℂ f z (Sum.elim 0 v) := by
    have ins : HasFDerivAt (Sum.elim (z ∘ Sum.inl)) (ContinuousLinearMap.pi
        (Sum.elim (fun _ => 0) (fun k => ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : κ => ℂ) k))) (z ∘ Sum.inr) := by
      apply hasFDerivAt_pi.mpr
      rintro (j|k)
      · exact hasFDerivAt_const _ _
      exact hasFDerivAt_apply _ _
    have base : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      funext k; cases k <;> rfl
    have diff : DifferentiableAt ℂ f (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
      ((h i).analytic _).differentiableAt
    have act := congrArg (fun L : Vec κ →L[ℂ] ℂ => L v)
      (diff.hasFDerivAt.comp _ ins).fderiv
    rw [base] at act
    have row : fderiv ℂ (fun w => F (z ∘ Sum.inl) w i) (z ∘ Sum.inr) v =
        fderiv ℂ f z (Sum.elim 0 v) := by
      rw [show (fun w => F (z ∘ Sum.inl) w i) = f ∘ Sum.elim (z ∘ Sum.inl) from rfl,
        act, ContinuousLinearMap.comp_apply]
      apply congrArg (fderiv ℂ f z)
      funext k; cases k <;> rfl
    have d : DifferentiableAt ℂ (F (z ∘ Sum.inl)) (z ∘ Sum.inr) :=
      differentiableAt_pi.mpr fun k =>
        ((h.substitute (a := fun _ => z ∘ Sum.inl) (x := id)
          (fun _ => CPoly.const _) CPoly.coord k).analytic _).differentiableAt
    rw [fderiv_apply d] at row
    exact row
  simp_rw [eq]
  exact (h i).direction _

def det (F : Vec ι → Vec κ → Vec κ) (a : Vec ι) (z : Vec κ) :=
  jacobian (fun _ => F a) 0 z

theorem determinant (h : Joint F) :
    CPoly (fun z : Vec (ι ⊕ κ) => det F (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  classical
  simp only [det, jacobian, Matrix.det_apply',LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe]
  refine CPoly.sum _ fun s _ => (CPoly.const _).mul ?_
  exact CPoly.prod _ fun i _ => h.direction _ _

end Joint

end
end Max.Hypotheses.PolyMax.ComplexDegree
