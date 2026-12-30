import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Requests
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Kernel
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Assignment

/-! # A common direction and common thresholds for the whole sample -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Sheet

variable {n m : ℕ} {p : Fin n → Space} {x : Fin m → Space} {y : Space}

/-- Complete the requested signs only on the untested labels. -/
def completions (s : Finset (Fin n)) (b : Signs n) : Finset (Signs n) :=
  univ.filter fun u => ∀ i ∈ s, polarity (u i) = polarity (b i)

theorem completion_bound (s : Finset (Fin n)) (b : Signs n) :
    (completions s b).card ≤ 2^(n-s.card) := by
  let f (v : completions s b) := fun i : ↥sᶜ => v.val i.val
  have inj : Function.Injective f := by
    intro u v eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · have equal := ((mem_filter.mp u.property).2 i hi).trans
        ((mem_filter.mp v.property).2 i hi).symm
      cases hu : u.val i <;> cases hv : v.val i <;> first | rfl | norm_num [polarity,hu,hv] at equal
    exact congrFun eq ⟨i,mem_compl.mpr hi⟩
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

private theorem point (f : C(UnitSphere, ℝ)) : ∃ w, mean f ≤ f w := by
  have ne : (Set.univ : Set UnitSphere).Nonempty :=
    ⟨⟨pole,mem_sphere_zero_iff_norm.mpr norm_pole⟩,Set.mem_univ _⟩
  obtain ⟨w,_,top⟩ := isCompact_univ.exists_isMaxOn ne f.continuous.continuousOn
  have le : mean f ≤ mean (f w • (1:C(UnitSphere, ℝ))) := by
    apply mean_mono
    intro z
    simpa using (show f z ≤ f w from top (Set.mem_univ z))
  exact ⟨w,by simpa using le⟩

/-- Select one evaluation direction before rounding any of the signs. -/
theorem assign (off : ∀ j i, x j ≠ p i) (away : ∀ i, y ≠ p i)
    (s : Finset (Fin n)) (u : Fin m → Signs n) :
    ∃ b : Fin m → Signs n, (univ.image b).card ≤ 8^3 * (2*n+1)^3 + 1 ∧
      (∑ j, (kernel p s y (signed p (u j) (x j))).re) ≤
        ((univ.filter fun j => u j ∈ completions s (b j)).card : ℝ) := by
  let F j := likelihood s (directions p (x j) y (u j))
  obtain ⟨w,le⟩ := point (∑ j, F j)
  rw [map_sum,ContinuousMap.sum_apply] at le
  let c (i : Fin n) j := ⟪ray (x j) y (p i),(w:Space)⟫
  have bd (i j) : |c i j| ≤ 1 := by
    unfold c
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [ray_unit (off _ _) (away _),unit,one_mul]
  obtain ⟨t,h⟩ := Angular.round_signs s c (fun i j => polarity (u j i)) bd
    (fun i j => by cases u j i <;> simp [polarity])
  refine ⟨decideSigns p y w t ∘ x,request_bound off away w t,?_⟩
  have eq (j) : (kernel p s y (signed p (u j) (x j))).re = mean (F j) := by
    rw [signed_value (off j),Complex.ofReal_re]
  simp_rw [eq]
  refine le.trans ?_
  simpa only [F,likelihood_apply,directions,real_inner_smul_left,c,decideSigns,
    completions,mem_filter,mem_univ,true_and,Function.comp_apply,Angular.thresholdRequest] using h

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
