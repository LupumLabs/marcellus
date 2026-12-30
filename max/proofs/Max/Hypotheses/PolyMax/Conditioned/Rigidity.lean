import Max.Hypotheses.PolyMax.Conditioned.Rigidity.Pair
import Max.Hypotheses.PolyMax.Conditioned.Line

/-! # The sharp zero-bit distinction between the two gain conditions

For the amplitude test, `zero_bit` bounds the number of distinct active
sites by two. In a nonempty configuration `zero_bit_nonempty` and
`zero_bit_pair` identify the midpoint of two equal charges. For the slope
test, `slope_zero_iff` allows arbitrary same-sign collinear arrays and
`slope_line` exhibits linear growth even at zero bits.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Finset

set_option autoImplicit false
noncomputable section

/-- The same rows attaining linear growth at one bit for the amplitude
test attain it at zero bits for the slope test. -/
theorem slope_line (n : ℕ) (hn : 0 < n) :
    ∃ (a : Fin n → Space) (T : Finset Space), Function.Injective a ∧ T.card = n-1 ∧
      ∀ x ∈ T, SlopeResolved a (fun _ => 1) 0 x := by
  cases n with
  | zero => omega
  | succ n =>
    let e : Space := EuclideanSpace.single 0 1
    have unit : ‖e‖ = 1 := by simp [e]
    have inj := smul_left_injective ℝ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
    have row_inj : Function.Injective (Line.row (n+1) e) := fun _ _ eq =>
      Fin.ext (Nat.cast_injective (R := ℝ) (inj eq))
    choose t gap root using (fun i : Fin n => Line.gap_resolved unit i)
    have order : StrictMono t := by
      intro i j lt
      have le : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
      exact (gap i).2.trans (le.trans_lt (gap j).1)
    have distinct : Function.Injective (fun i => t i • e) := inj.comp order.injective
    refine ⟨_,univ.image (fun i => t i • e),row_inj,?_,?_⟩
    · rw [card_image_of_injective _ distinct,card_univ,Fintype.card_fin]
      omega
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (slope_zero_iff (fun _ => one_ne_zero)).mpr
        ⟨(root i).root,Or.inl (fun _ => one_pos),e,unit,fun j =>
          ⟨t i - j.val,(sub_smul _ _ _).symm⟩⟩

end
end Max.Hypotheses.PolyMax.Conditioned
