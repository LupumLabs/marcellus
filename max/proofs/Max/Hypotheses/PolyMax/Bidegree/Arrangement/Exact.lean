import Max.Hypotheses.PolyMax.Bidegree.Arrangement.Solve
import Max.Hypotheses.PolyMax.Bidegree.Arrangement.Rows

/-! # All real solutions of the product arrangement -/

namespace Max.Hypotheses.PolyMax.Bidegree.Arrangement

open Finset

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {D : ι → Degree} {t : Label D → ℝ}

/-- Mark all factors by distinct real parameters. The balanced choices
then parametrize the complete real zero set and every root is simple. -/
theorem exact_system (inj : Function.Injective t)
    (size : Fintype.card ι = Fintype.card α + Fintype.card β) :
    ∃ x : Allocation D (Fintype.card α) → Point α β, Function.Injective x ∧
      Set.range x = {z | system t z = 0} ∧
      ∀ i, system t (x i) = 0 ∧ Function.Bijective (fderiv ℝ (system t) (x i)) := by
  choose x zero ker using fun w : Allocation D (Fintype.card α) => solve inj size w.property
  have only (w : Allocation D (Fintype.card α)) :=
    separate inj size w.property (zero w)
  refine ⟨x,?_,?_,?_⟩
  · intro v w eq
    apply Subtype.ext
    funext i
    by_contra ne
    exact only w i (v.val i) ne (eq ▸ zero v i)
  · ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact hit (zero w)
    · intro hz
      have choose_one (i) : ∃ a, face t i a z = 0 := by
        have h : ∏ a, face t i a z = 0 := congrFun hz i
        obtain ⟨a,_,ha⟩ := prod_eq_zero_iff.mp h
        exact ⟨a,ha⟩
      choose w hw using choose_one
      let v : Allocation D (Fintype.card α) := ⟨w,balanced inj size hw⟩
      exact ⟨v,determine inj size v.property fun i => (zero v i).trans (hw i).symm⟩
  · intro w
    have trivial : Function.Injective (fderiv ℝ (system t) (x w)) := by
      refine (injective_iff_map_eq_zero _).mpr fun u hu => ker w u (fun i => ?_)
      exact tangent hu i (w.val i) (zero w i) (only w i)
    exact ⟨hit (zero w),trivial,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rank size)).mp trivial⟩

end
end Max.Hypotheses.PolyMax.Bidegree.Arrangement
