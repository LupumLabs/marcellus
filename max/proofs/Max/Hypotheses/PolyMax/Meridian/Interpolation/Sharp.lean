import Max.Hypotheses.PolyMax.Meridian.Interpolation.Fill
import Max.Hypotheses.PolyMax.Meridian.Signs

/-! # Equality in the collinear sign-change inequality

For any prescribed changes of sign, the entire remaining meridian order
can be spent on arbitrary circles and the moments at infinity. This gives
equality in the original weighted count on the realized configuration.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

open Electrostatics Orders Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {F : Family ι} {n : ℕ}

theorem Realizes.off_axis_order {a q : Fin n → ℝ} (h : F.Realizes a q)
    (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) (S : Orders a q) :
    (∑ z ∈ S.roots with z.im ≠ 0, S.order z) =
      ∑ i, if (F.target i).z.im ≠ 0 then (F.target i).width else 0 := by
  classical
  obtain ⟨roots,orders,_⟩ := F.exhaust size inj inside h.prescribed h.nonzero S
  have all : S.roots = univ.image F.point := by
    ext z
    simp [roots,Set.mem_range]
  rw [sum_filter,all,sum_image F.point_injective.injOn,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have eq (j : Fin (F.target i).copies) :
      (F.point ⟨i,j⟩).im ≠ 0 ↔ (F.target i).z.im ≠ 0 := by
    rw [← (F.target i).location_height j,ne_eq,ne_eq,abs_eq_zero]
    rfl
  simp only [orders,eq]
  split <;> simp [order,Target.width]

variable (F) {a : Fin (n+1) → ℝ} (s : Fin (n+1) → ℝ)
  (off : ∀ i, 0 < (F.target i).z.im) (mono : StrictMono a)

/-- The filled prescription saturates the bound on signed arrays.
The positions in the gaps are arbitrary. -/
theorem solve_sharp {u : Fin n → ℝ} (gap : ∀ i, u i ∈ Set.Ioo (a i.castSucc) (a i.succ))
    (nz : ∀ j, s j ≠ 0) (use : F.cost = changes s) :
    ∃ q : Fin (n+1) → ℝ, q 0 = s 0 ∧ (∀ j, 0 < q j * s j) ∧
      (F.fill s off mono gap).Realizes a q ∧ ∀ S : Orders a q,
        S.infinity = F.infinity ∧
        (∑ z ∈ S.roots with z.im ≠ 0, S.order z) + S.infinity = changes q ∧
        changes q = changes s := by
  obtain ⟨q,eq,agree,h,_⟩ := F.solve_filled s off mono gap nz use
  have size : n+1 = (F.fill s off mono gap).cost + 1 := by rw [fill_cost,use,changes_add_same]
  have same_count : changes q = changes s := by
    apply congrArg Finset.card
    apply filter_congr
    intro i _
    have pos := mul_pos (agree i.castSucc) (agree i.succ)
    rw [mul_mul_mul_comm] at pos
    rcases mul_pos_iff.mp pos with h | h
    · exact iff_of_false h.1.not_gt h.2.not_gt
    · exact iff_of_true h.1 h.2
  refine ⟨q,eq,agree,h,fun S => ?_⟩
  have inn := F.fill_inside s off mono gap
  have inf : S.infinity = F.infinity :=
    ((F.fill s off mono gap).exhaust size mono.injective inn h.prescribed h.nonzero S).2.2
  refine ⟨inf,?_,same_count⟩
  rw [h.off_axis_order size mono.injective inn S,Fintype.sum_sum_type,inf,same_count,← use]
  have ne (i) := (off i).ne'
  simp [fill,ne,cost]

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation.Family
