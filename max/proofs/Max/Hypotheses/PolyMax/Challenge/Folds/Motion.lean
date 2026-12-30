import Max.Hypotheses.PolyMax.Challenge.Folds.Support

/-! # Testing each source separately in the parameter derivative -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

variable {n : ℕ} {z : P n}

/-- Flatness of the derivative at a point tested along arbitrary curves. -/
def Flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (a : E) : Prop :=
  ∀ g : ℝ → E, g 0 = a → DifferentiableAt ℝ g 0 → HasDerivAt (f ∘ g) 0 0

theorem flat_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) a) : Flat f a := by
  rintro g rfl hg
  exact hf.comp_hasDerivAt _ hg.hasDerivAt

theorem split_sources (good : Good z) (f : Space → ℝ)
    (flat : Flat (fun a : P n => ∑ i, a.2 i * f (a.1 i)) z) (i : Fin n) :
    f (z.1 i) = 0 ∧ Flat f (z.1 i) := by
  let R := ∑ j ∈ Finset.univ.erase i, z.2 j * f (z.1 j)
  have split (a : P n) (other : ∀ j, j ≠ i → a.1 j = z.1 j ∧ a.2 j = z.2 j) :
      ∑ j, a.2 j * f (a.1 j) = a.2 i * f (a.1 i) + R := by
    rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hp,hq⟩ := other j (Finset.mem_erase.mp hj).1
    rw [hp,hq]
  constructor
  · let g (t : ℝ) : P n := (z.1,z.2 + t • Pi.single i 1)
    have hg : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
    have hs := flat g (by simp [g]) hg
    have eq : (fun a : P n => ∑ j, a.2 j * f (a.1 j)) ∘ g =
        fun t => (z.2 i + t) * f (z.1 i) + R := by
      funext t
      rw [Function.comp_apply,split (g t) (fun j hj => by simp [g,Pi.single_eq_of_ne hj])]
      simp [g]
    rw [eq] at hs
    have hd : HasDerivAt (fun t => z.2 i + t) 1 (0 : ℝ) :=
      (hasDerivAt_id' (0 : ℝ)).const_add (z.2 i)
    have hd' : HasDerivAt (fun t => (z.2 i + t) * f (z.1 i) + R) (1 * f (z.1 i)) 0 :=
      (hd.mul_const (f (z.1 i))).add_const R
    simpa using hd'.unique hs
  intro g base dg
  let a (t : ℝ) : P n := ((fun j => if j = i then g t else z.1 j),z.2)
  have da : DifferentiableAt ℝ a 0 := by
    refine DifferentiableAt.prodMk (differentiableAt_pi.mpr fun j => ?_) (differentiableAt_const _)
    by_cases e : j = i
    · simp only [e, if_true]
      exact dg
    · simp only [if_neg e]
      exact differentiableAt_const _
  have start : a 0 = z := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases e : j = i <;> simp [a,e,base]
  have hs := flat a start da
  have eq : f ∘ g = fun t =>
      ((∑ j, (a t).2 j * f ((a t).1 j)) - R) / z.2 i := by
    funext t
    rw [Function.comp_apply,split (a t) (fun j hj => by simp [a,hj]),add_sub_cancel_right]
    simpa [a] using (mul_div_cancel_left₀ (f (g t)) (good.active i)).symm
  rw [eq]
  have hd : HasDerivAt (fun t => (∑ j, (a t).2 j * f ((a t).1 j)) - R) 0 0 := hs.sub_const R
  simpa only [zero_div] using! hd.div_const (z.2 i)

theorem field_scalar (z : P n) (x v : Space) :
    ⟪field z.1 z.2 x,v⟫ = ∑ i, z.2 i * dipole (x-z.1 i) v := by
  rw [field,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, weight, dipole, dist_eq_norm]
  ring

theorem jacobian_scalar (z : P n) (x v b : Space) :
    ⟪jacobian z.1 z.2 x v,b⟫ = ∑ i, z.2 i * ⟪action (x-z.1 i) v,b⟫ := by
  rw [jacobian_apply,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [action,dipole,inner_sub_left,real_inner_smul_left,dist_eq_norm,div_eq_mul_inv,
    ← inv_pow]
  ring

end
end Max.Hypotheses.PolyMax.Challenge.Folds
