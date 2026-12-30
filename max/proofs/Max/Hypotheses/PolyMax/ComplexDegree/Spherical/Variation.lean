import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Rotation

/-! # Integration by parts from rotational symmetry -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

def monomial (s : Finset ι) (v : ι → Space) : C(UnitSphere, ℝ) :=
  ∏ i ∈ s, linear (v i)

private theorem rotate (g : Space ≃ₗᵢ[ℝ] Space) (b : Space) (s : Finset ι) (v : ι → Space) :
    mean (linear (g b) * monomial s (g ∘ v)) = mean (linear b * monomial s v) := by
  apply mean_invariant g.symm
  intro w
  simp only [ContinuousMap.mul_apply,monomial,ContinuousMap.prod_apply,linear_apply,
    Function.comp_apply,LinearIsometryEquiv.inner_map_eq_flip,act]

variable [DecidableEq ι]

/-- The derivative along the rotation acts once on each linear factor. -/
def variation (s : Finset ι) (v : ι → Space) (a b : Space) : C(UnitSphere, ℝ) :=
  linear (velocity a b b) * monomial s v +
    linear b * ∑ i ∈ s, monomial (s.erase i) v * linear (velocity a b (v i))

theorem mean_variation (s : Finset ι) (v : ι → Space) (a b : Space) (hb : ‖b‖ = 1) :
    mean (variation s v a b) = 0 := by
  let f (t : ℝ) := linear (turn a b t b) * monomial s (turn a b t ∘ v)
  have hp := HasDerivAt.fun_finsetProd (u := s)
    (f := fun i t => linear (turn a b t (v i))) (f' := fun i => linear (velocity a b (v i)))
    (fun i _ => linear_turn_deriv a b (v i) hb)
  have d : HasDerivAt f (variation s v a b) 0 := by
    simpa only [turn_zero,smul_eq_mul,variation,monomial,f,Function.comp_apply] using!
      (linear_turn_deriv a b b hb).mul hp
  have constant : mean ∘ f = fun _ => mean (linear b * monomial s v) :=
    funext (fun t => rotate (turn a b t) b s v)
  have df := mean.hasFDerivAt.comp_hasDerivAt 0 d
  rw [constant] at df
  exact df.unique (hasDerivAt_const 0 _)

private abbrev axes := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem sum_velocity (a : Space) (w : UnitSphere) :
    ∑ k, linear (velocity a (axes k) (axes k)) w = 4 * linear a w := by
  have id := axes.sum_inner_mul_inner a (w:Space)
  simp only [linear_apply,velocity,real_inner_smul_left,inner_sub_left,
    real_inner_self_eq_norm_sq,axes.orthonormal.1,one_pow,one_mul,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,id]
  ring

private theorem sum_pair (a v : Space) (w : UnitSphere) :
    ∑ k, linear (axes k) w * linear (velocity a (axes k) v) w =
      2 * (linear a w * linear v w - ⟪a,v⟫) := by
  have id := axes.sum_inner_mul_inner v (w:Space)
  have size := axes.sum_inner_mul_inner (w:Space) (w:Space)
  rw [real_inner_self_eq_norm_sq,unit,one_pow] at size
  calc
    _ = ∑ k, 2 * (⟪v,axes k⟫ * ⟪axes k,(w:Space)⟫ * linear a w -
        ⟪(w:Space),axes k⟫ * ⟪axes k,(w:Space)⟫ * ⟪a,v⟫) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [linear_apply,velocity,real_inner_smul_left,inner_sub_left,
        real_inner_comm (axes k) v,real_inner_comm (w:Space) (axes k)]
      ring
    _ = _ := by
      rw [← mul_sum,sum_sub_distrib,← sum_mul,← sum_mul,id,size,linear_apply,linear_apply]
      ring

private theorem variation_sum (s : Finset ι) (v : ι → Space) (a : Space) :
    ∑ k, variation s v a (axes k) =
      (2:ℝ) • ((((s.card:ℝ)+2) • (linear a * monomial s v)) -
        ∑ i ∈ s, ⟪a,v i⟫ • monomial (s.erase i) v) := by
  ext w
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    variation,ContinuousMap.add_apply,ContinuousMap.mul_apply,smul_eq_mul]
  rw [sum_add_distrib,← sum_mul,sum_velocity]
  simp_rw [mul_sum]
  rw [sum_comm]
  have one (i) (hi : i ∈ s) :
      (∑ k, linear (axes k) w * (monomial (s.erase i) v w *
        linear (velocity a (axes k) (v i)) w)) =
        2 * linear a w * monomial s v w -
          2 * (⟪a,v i⟫ * monomial (s.erase i) v w) := by
    have prod : monomial s v = linear (v i) * monomial (s.erase i) v :=
      (mul_prod_erase s (fun i => linear (v i)) hi).symm
    simp_rw [mul_left_comm (linear (axes _) w) (monomial (s.erase i) v w)]
    rw [← mul_sum,sum_pair,prod,ContinuousMap.mul_apply]
    ring
  rw [sum_congr rfl one,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

/-- Mixed spherical moments reduce to pairings, with denominator
`s.card + 2` when the first vector has `s.card` possible partners. -/
theorem moment (s : Finset ι) (v : ι → Space) (a : Space) :
    ((s.card:ℝ)+2) * mean (linear a * monomial s v) =
      ∑ i ∈ s, ⟪a,v i⟫ * mean (monomial (s.erase i) v) := by
  have zero : mean (∑ k, variation s v a (axes k)) = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun k _ => mean_variation s v a _ (axes.orthonormal.1 k)
  rw [variation_sum,map_smul,map_sub,map_smul,map_sum] at zero
  simp only [map_smul,smul_eq_mul] at zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left two_ne_zero)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
