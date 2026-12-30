import Max.Hypotheses.PolyMax.Angular.Kernel

/-! # The real field as an average of absolutely convergent null series -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Electrostatics Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {x b : Space} {h t : ℝ}

namespace Frame

variable (F : Frame)

def generating (p : ι → Space) (q : ι → ℝ) (x b : Space) (h : ℝ) (ζ : ℂ) :=
  ∑ i, fderiv ℝ (fun y => F.kernel (p i) (q i) h y ζ) x (-b)

theorem reconstruct (far : ∀ i, |h| < dist x (p i)) (q : ι → ℝ) (b : Space) :
    mean (F.generating p q x b h) = (⟪b, field p q (F.shift h x)⟫ : ℂ) ∧
    ContinuousOn (F.generating p q x b h) (sphere 0 1) := by
  have mk (i : ι) := F.mean_kernel (far i) (q i) (-b)
  let A (i : ι) := weight (p i) (q i) ∘ F.shift h
  have away (i) := dist_pos.mp (F.shifted (far i))
  have d (i : ι) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (A i) x :=
    (weight_diff (away i) _).comp x (F.shift_diff h x)
  have eq : (fun y => ∑ i, A i y) = ofRealCLM ∘ Kelvin.potential p q ∘ F.shift h := by
    funext y
    simp [A,weight,Kelvin.potential]
  have dv : DifferentiableAt ℝ (Kelvin.potential p q) (F.shift h x) := by
    have hc : ContDiffAt ℝ 1 (Kelvin.potential p q) (F.shift h x) := by
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
        (dist_ne_zero.mpr (away i))
    exact hc.differentiableAt one_ne_zero
  have ds : fderiv ℝ (F.shift h) x = ContinuousLinearMap.id ℝ Space := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (h • F.u)).fderiv
  refine ⟨?_,continuousOn_finsetSum _ fun i _ => (mk i).2⟩
  calc
    _ = ∑ i, fderiv ℝ (A i) x (-b) := by
      unfold generating mean
      rw [Real.circleAverage_fun_sum (fun i _ => (mk i).2.circleIntegrable zero_le_one)]
      exact Finset.sum_congr rfl fun i _ => (mk i).1
    _ = _ := by
      rw [← sum_apply, ← fderiv_fun_sum d, eq, fderiv_comp x ofRealCLM.differentiableAt
        (dv.comp x (F.shift_diff h x)), ofRealCLM.fderiv, fderiv_comp x dv (F.shift_diff h x),
        fderiv_kelvin_potential away, ds]
      simp [real_inner_comm b]

theorem series (far : ∀ i, |h| < dist x (p i)) (q : ι → ℝ) (b : Space)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    HasSum ((F.null ζ hζ).componentMoment p q x b h) (F.generating p q x b h ζ) := by
  have away (i) := dist_pos.mp ((abs_nonneg h).trans_lt (far i))
  have d (i : ι) := weight_diff (away i) (q i)
  have dw (i : ι) := F.ratio_diff (away i) h ζ
  have g (i : ι) (_ : i ∈ Finset.univ) :=
    derivative_series (d i) (dw i) (F.ratio_bound (far i) hζ) (-b)
  refine (hasSum_sum g).congr_fun fun k => ?_
  rw [NullDirection.componentMoment_eq _ away]
  have a (i : ι) : (F.null ζ hζ).scaledNode h (p i) = F.ratio (p i) h ζ := by
    funext y
    rw [NullDirection.scaledNode, NullDirection.node_eq]
    rfl
  simp only [a]
  have di (i : ι) (_ : i ∈ Finset.univ) := (d i).fun_mul ((dw i).fun_pow k)
  exact congrArg (fun L : Space →L[ℝ] ℂ => L (-b)) (fderiv_fun_sum di) |>.trans
    (sum_apply ..)

end Frame

/-- The scale is homogeneous in the jet order and independent of the sign
of a real radial parameter. -/
theorem rescale (p : ι → Space) (q : ι → ℝ) (x b : Space) (z : NullDirection)
    (s t : ℝ) (k : ℕ) :
    z.componentMoment p q x b (s*t) k =
      (s : ℂ)^k * z.componentMoment p q x b t k := by
  simp only [NullDirection.componentMoment, ofReal_mul, ← mul_neg, mul_pow]
  ring

end
end Max.Hypotheses.PolyMax.Angular
