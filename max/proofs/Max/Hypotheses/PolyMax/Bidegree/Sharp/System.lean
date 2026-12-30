import Max.Hypotheses.PolyMax.Bidegree.Sharp.Cube

/-! # Separated quadratics with positive coordinates and Jacobians -/

namespace Max.Hypotheses.PolyMax.Bidegree.Sharp

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

abbrev Domain (m : ℕ) := Point Empty (Fin m)

/-- Coordinates are one and two. The selected half has Jacobian one. -/
def point (t : Selected m) : Domain m := (0,fun i => if t.val i then 2 else 1)

def system (m : ℕ) (z : Domain m) : Empty ⊕ Fin m → ℝ :=
  Sum.elim Empty.elim fun i => (z.2 i - 1) * (z.2 i - 2)

theorem positive (t : Selected m) (j : Empty ⊕ Fin m) : 0 < coord j (point t) := by
  rcases j with i|i
  · exact i.elim
  simp only [coord_inr,right,point]
  split <;> norm_num

theorem injective : Function.Injective (@point m) := by
  intro t u eq
  apply Subtype.ext
  funext i
  have h := congrFun (congrArg Prod.snd eq) i
  cases ht : t.val i <;> cases hu : u.val i <;> first | rfl | norm_num [point,ht,hu] at h

theorem root (t : Selected m) : system m (point t) = 0 := by
  funext j
  rcases j with i|i
  · exact i.elim
  cases ht : t.val i <;> norm_num [point,system,ht]

theorem degree (j : Empty ⊕ Fin m) :
    (fun z => system m z j) ∈ level Empty (Fin m) (0,2) := by
  rcases j with i|i
  · exact i.elim
  have h (c : ℝ) : (right i - fun _ : Domain m => c) ∈ level Empty (Fin m) (0,1) :=
    Submodule.sub_mem _ (right_mem _) (constant _ _)
  have eq : (fun z => system m z (.inr i)) = (right i - fun _ : Domain m => 1) *
      (right i - fun _ : Domain m => 2) := by funext z; rfl
  rw [eq,show ((0,2) : Degree) = (0,1)+(0,1) by rfl]
  exact mul (h 1) (h 2)

private theorem diagonal (t : Selected m) :
    jacobian (system m) (point t) =
      Matrix.diagonal (Sum.elim Empty.elim fun i => sign (t.val i)) := by
  have smooth : Differentiable ℝ (system m) :=
    differentiable_pi.mpr fun i => (Bidegree.smooth (degree i)).differentiable one_ne_zero
  ext i j
  rcases i with i|i
  · exact i.elim
  rcases j with j|j
  · exact j.elim
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i (point t).2).comp (point t) hasFDerivAt_snd
  have diff : fderiv ℝ (fun z => system m z (.inr i)) (point t) = _ :=
    ((h.sub_const 1).mul (h.sub_const 2)).fderiv
  rw [fderiv_apply (smooth (point t))] at diff
  have act := DFunLike.congr_fun diff (direction (.inr j))
  rw [jacobian_apply,Matrix.diagonal_apply]
  refine act.trans ?_
  by_cases hi : i = j
  · subst j
    cases a : t.val i <;> norm_num [direction,point,sign,Pi.single_apply,a]
  simp [direction,Pi.single_apply,hi]

theorem determinant (t : Selected m) : (jacobian (system m) (point t)).det = 1 := by
  rw [diagonal,Matrix.det_diagonal,Fintype.prod_sum_type]
  simpa [character] using t.property

theorem simple (t : Selected m) : Function.Bijective (fderiv ℝ (system m) (point t)) := by
  have unit : IsUnit (jacobian (system m) (point t)) := by
    rw [Matrix.isUnit_iff_isUnit_det,determinant]
    exact isUnit_one
  constructor
  · intro u v eq
    rw [← jacobian_mulVec,← jacobian_mulVec (system m) _ v] at eq
    have h := Matrix.mulVec_injective_iff_isUnit.mpr unit eq
    exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit y
  exact ⟨_,(jacobian_mulVec_eq _ _ v).symm.trans hv⟩

/-- The positive diagonal criterion attains the half-degree cutoff. -/
theorem upper {d : Degree} (le : m/2 ≤ d.2) : Interpolates (@point m) d := by
  refine interpolates_of_orientation (F := system m) (D := fun _ => (0,2))
    degree (constant 1 (0,0)) ?_ injective root (fun t => by simp [determinant])
  intro a b bound
  have x := bound.1
  have y := bound.2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_empty,
    Fintype.card_fin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at x y
  by_cases h : a.2 ≤ d.2
  · exact Or.inl ⟨by omega,h⟩
  exact Or.inr ⟨by omega,by omega⟩

end
end Max.Hypotheses.PolyMax.Bidegree.Sharp
