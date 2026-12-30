import Max.Hypotheses.PolyMax.Balance.Lattice.Global.Generic
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Passing from the two meridional systems to the full derivative -/

namespace Max.Hypotheses.PolyMax.Balance.Lattice.Family

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

private def embedL (b : Bool) : ℝ × ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (radial b) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0,1,0] : Space)

private def verticalL : ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (!₂[0,1,0] : Space)

private theorem fixed {b : Bool} {x : Space} (h : x (coord (!b)) = 0) :
    embed b (x (coord b),x 1) = x := by
  ext k
  cases b <;> fin_cases k <;> simp [coord,embed,vertical,radial] at h ⊢ <;> exact h.symm

private theorem on_axis {x : Space} (h : x 0 = 0) (g : x 2 = 0) :
    vertical (x 1) = x := by
  ext k
  fin_cases k <;> simp [vertical,h,g]

variable {m : ℕ} {D : Family m} {x v : Space} {t : ℝ × ℝ}

private theorem factor_at (b : Bool) (t : ℝ × ℝ) (h : D.Away x) :
    field D.p (D.q t) x (coord b) = x (coord b) * D.N b t x := by
  cases b
  · exact (D.factors t h).2
  · exact (D.factors t h).1

private theorem factor_zero (b : Bool) (hit : Equilibrium D.p (D.q t) x) :
    x (coord b) * D.N b t x = 0 := by
  rw [← factor_at b t hit.1,hit.2]
  rfl

private theorem kernel_y (hit : Equilibrium D.p (D.q t) x)
    (ker : fderiv ℝ (field D.p (D.q t)) x v = 0) : fderiv ℝ (D.Y t) x v = 0 := by
  have d := (hasStrictFDerivAt_field (q := D.q t) hit.1).hasFDerivAt
  have e := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp x d
  change HasFDerivAt (D.Y t) _ x at e
  rw [e.fderiv,ContinuousLinearMap.comp_apply,← d.fderiv,ker,map_zero]

private theorem kernel_normal (b : Bool) (hit : Equilibrium D.p (D.q t) x)
    (ker : fderiv ℝ (field D.p (D.q t)) x v = 0) :
    x (coord b) * fderiv ℝ (D.N b t) x v + D.N b t x * v (coord b) = 0 := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj (coord b)
  have d := (hasStrictFDerivAt_field (q := D.q t) hit.1).hasFDerivAt
  have a := L.hasFDerivAt.comp x d
  have n : DifferentiableAt ℝ (D.N b t) x := (D.spatial hit.1 b t).snd
  have e : (L ∘ field D.p (D.q t)) =ᶠ[𝓝 x] fun y => L y * D.N b t y := by
    have off : ∀ᶠ y in 𝓝 x, D.Away y :=
      eventually_all.mpr fun k => continuousAt_id.eventually_ne (hit.1 k)
    exact off.mono fun _ hy => factor_at b t hy
  have eq := (L.hasFDerivAt.fun_mul n.hasFDerivAt).congr_of_eventuallyEq e
  have h := congrArg (fun A : Space →L[ℝ] ℝ => A v) (eq.unique a)
  rw [ContinuousLinearMap.comp_apply,← d.fderiv,ker,map_zero] at h
  exact h

private theorem transverse (b : Bool) (hit : Equilibrium D.p (D.q t) x)
    (ker : fderiv ℝ (field D.p (D.q t)) x v = 0) (nz : D.N b t x ≠ 0) :
    v (coord b) = 0 := by
  have h := kernel_normal b hit ker
  rw [(mul_eq_zero.mp (factor_zero b hit)).resolve_right nz,zero_mul,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left nz

private theorem axis_kernel (g : D.Generic t) (hit : Equilibrium D.p (D.q t) x)
    (ker : fderiv ℝ (field D.p (D.q t)) x v = 0) (hx : x 0 = 0) (hz : x 2 = 0) : v = 0 := by
  have X := on_axis hx hz
  have h : D.Away (vertical (x 1)) := X.symm ▸ hit.1
  have e : D.Y t (vertical (x 1)) = 0 := by rw [X,Y,hit.2]; rfl
  have z (b : Bool) : D.N b t x ≠ 0 := by simpa only [X] using g.normal b _ h e
  have V := on_axis (transverse true hit ker (z true)) (transverse false hit ker (z false))
  have d : DifferentiableAt ℝ (D.Y t) (vertical (x 1)) := (D.spatial h true t).fst
  have a := d.hasFDerivAt.comp (x 1) (show HasFDerivAt vertical verticalL (x 1)
    from verticalL.hasFDerivAt)
  have r := g.axis _ h e
  have eq : v 1 = 0 := by
    apply r
    rw [map_zero]
    change fderiv ℝ (D.Y t ∘ vertical) (x 1) (v 1) = 0
    rw [a.fderiv,ContinuousLinearMap.comp_apply,X,show verticalL (v 1) = v from V]
    exact kernel_y hit ker
  rw [← V,eq]
  exact zero_smul _ _

private theorem slice_kernel (b : Bool) (g : D.Generic t) (hit : Equilibrium D.p (D.q t) x)
    (ker : fderiv ℝ (field D.p (D.q t)) x v = 0) (h : x (coord b) ≠ 0)
    (nz : D.N (!b) t x ≠ 0) : v = 0 := by
  let z := (x (coord b),x 1)
  let w := (v (coord b),v 1)
  have X : embed b z = x := fixed ((mul_eq_zero.mp (factor_zero (!b) hit)).resolve_right nz)
  have V : embed b w = v := fixed (transverse (!b) hit ker nz)
  have hy : D.Y t x = 0 := by rw [Y,hit.2]; rfl
  have hn := (mul_eq_zero.mp (factor_zero b hit)).resolve_left h
  have off : D.Away (embed b z) := by rw [X]; exact hit.1
  have eq : D.equations b t (embed b z) = 0 := by rw [X]; exact Prod.ext hy hn
  have a := kernel_normal b hit ker
  rw [hn,zero_mul,add_zero] at a
  have ds : DifferentiableAt ℝ (D.Y t) (embed b z) := (D.spatial off b t).fst
  have dn : DifferentiableAt ℝ (D.N b t) (embed b z) := (D.spatial off b t).snd
  have der := (ds.hasFDerivAt.prodMk dn.hasFDerivAt).comp z
    (show HasFDerivAt (embed b) (embedL b) z from (embedL b).hasFDerivAt)
  have zero : w = 0 := by
    apply g.slice b z off eq
    rw [map_zero]
    change fderiv ℝ ((fun y => (D.Y t y,D.N b t y)) ∘ embed b) z w = 0
    rw [der.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,X,
      show embedL b w = v from V]
    exact Prod.ext (kernel_y hit ker) ((mul_eq_zero.mp a).resolve_left h)
  rw [← V,zero]
  exact map_zero (embedL b)

theorem Generic.regular (g : D.Generic t) (hit : Equilibrium D.p (D.q t) x)
    (outside : Exceptional D.p (D.q t) x → x 0 = 0 ∧ 0 < correction D.s D.u x) :
    Nondegenerate D.p (D.q t) x := by
  have inj : Function.Injective (fderiv ℝ (field D.p (D.q t)) x) := by
    rw [injective_iff_map_eq_zero]
    intro v ker
    by_cases hx : x 0 = 0
    · by_cases hz : x 2 = 0
      · exact axis_kernel g hit ker hx hz
      have zero : gross D.s D.u (D.row t) x = 0 := by
        simpa [N] using (mul_eq_zero.mp (factor_zero false hit)).resolve_left hz
      have good := (outside ⟨hit,zero⟩).2
      apply slice_kernel false g hit ker hz
      simpa [N,zero] using good.ne'
    · apply slice_kernel true g hit ker hx
      intro h
      have z : gross D.s D.u (D.row t) x = 0 := by simpa [N] using h
      exact hx (outside ⟨hit,z⟩).1
  exact ⟨hit,inj,LinearMap.injective_iff_surjective.mp inj⟩

end
end Max.Hypotheses.PolyMax.Balance.Lattice.Family
