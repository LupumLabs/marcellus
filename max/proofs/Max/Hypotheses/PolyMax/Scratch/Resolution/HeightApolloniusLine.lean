import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusForm
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Inverting two independent equations at a common point

A second common point makes the two transformed normals independent.
All nonpivot common points then invert onto one affine line. If the
pivot is the sole common point, the line assertion is vacuous.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusLine

open HeightApolloniusForm Module Submodule
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {A B : Form} {x y : Space}

theorem recover (first : value A x = 0) (second : value A y = 0)
    (left : value B x = 0) (right : value B y = 0) (ne : y ≠ x) {s : ℝ}
    (h : normal A x = s • normal B x) : A = s • B := by
  have a : A.1 = s*B.1 := by
    have e := plane first second ne
    rw [h,real_inner_smul_left,plane left right ne] at e
    linarith
  have b : A.2.1 = s • B.2.1 := by
    rw [normal,normal,a] at h
    apply add_left_cancel (a := (2*(s*B.1)) • x)
    rw [h,smul_add,smul_smul]
    ring_nf
  have c : A.2.2 = s*B.2.2 := by
    rw [value,a,b,real_inner_smul_left] at first
    rw [value] at left
    linear_combination first - s * left
  exact Prod.ext a (Prod.ext b c)

theorem independent (sep : Distinct A B) (first : value A x = 0)
    (second : value A y = 0) (left : value B x = 0) (right : value B y = 0)
    (ne : y ≠ x) : LinearIndependent ℝ ![normal A x,normal B x] := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have e := recover left right first second ne (s := 0) (by rw [zero_smul]; exact h)
    exact sep.2.1 (e.trans (zero_smul ..))
  intro s e
  have h := recover first second left right ne (s := s) e.symm
  exact sep.2.2 ⟨s,fun zero => sep.1 (by simpa [zero] using h),h⟩

theorem direction {f : Fin 2 → Space} (li : LinearIndependent ℝ f) :
    ∃ w : Space, w ≠ 0 ∧ ∀ v, (∀ j, ⟪f j,v⟫ = 0) → ∃ s : ℝ, v = s • w := by
  let K := span ℝ (Set.range f)
  have rank : finrank ℝ Kᗮ = 1 := by
    have h := K.finrank_add_finrank_orthogonal
    have a : finrank ℝ K = 2 := (finrank_span_eq_card li).trans (Fintype.card_fin _)
    have b : finrank ℝ Space = 3 := by simp [Space]
    omega
  obtain ⟨w,wn,all⟩ := finrank_eq_one_iff'.mp rank
  refine ⟨w,fun e => wn (Submodule.coe_eq_zero.mp e),fun v h => ?_⟩
  have mem : v ∈ Kᗮ := by
    rw [mem_orthogonal']
    have sub : K ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr ((real_inner_comm (f i) v).trans (h i))
    exact fun u hu => LinearMap.mem_ker.mp (sub hu)
  obtain ⟨s,e⟩ := all ⟨v,mem⟩
  exact ⟨s,congrArg Subtype.val e.symm⟩

theorem line (sep : Distinct A B) (first : value A x = 0) (left : value B x = 0) :
    ∃ u w : Space, w ≠ 0 ∧ ∀ z, value A z = 0 → value B z = 0 → z ≠ x →
      ∃ s : ℝ, inv (z-x) = u+s • w := by
  by_cases hit : ∃ y, value A y = 0 ∧ value B y = 0 ∧ y ≠ x
  · obtain ⟨y,second,right,ne⟩ := hit
    obtain ⟨w,nz,all⟩ := direction (independent sep first second left right ne)
    refine ⟨inv (y-x),w,nz,fun z hz hu diff => ?_⟩
    obtain ⟨s,e⟩ := all (inv (z-x)-inv (y-x)) (fun j => by
      rw [inner_sub_right]
      fin_cases j
      · exact sub_eq_zero.mpr ((plane first hz diff).trans (plane first second ne).symm)
      exact sub_eq_zero.mpr ((plane left hu diff).trans (plane left right ne).symm))
    exact ⟨s,by rw [← e,add_sub_cancel]⟩
  exact ⟨0,EuclideanSpace.single 0 1,by simp,
    fun z hz hu diff => False.elim (hit ⟨z,hz,hu,diff⟩)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusLine
