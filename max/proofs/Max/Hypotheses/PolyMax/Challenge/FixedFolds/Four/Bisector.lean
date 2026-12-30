import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Exceptional

/-! # An exceptional pair away from the unit ratio -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace Exceptional

variable {e v w X Y P Q Z : Space} (s : Exceptional e v w X Y)

theorem norm_iff (s : Site e v w X Y) : r X Y = 1 ↔ ‖X‖ = ‖Y‖ := by
  have ic : Function.Injective (fun u : ℝ => u^3) := (Odd.strictMono_pow (by decide : Odd 3)).injective
  constructor
  · intro h
    have t : ratio X Y = 1 := ic (h.trans (one_pow 3).symm)
    simpa using (div_eq_iff (norm_ne_zero_iff.mpr s.ny)).mp t
  intro eq
  rw [r,ratio,eq,div_self (norm_ne_zero_iff.mpr s.ny),one_pow]

include s

theorem bisector (out : w ∉ ℝ ∙ e) (nk : k e w X Y ≠ 0)
    (nt : r X Y ≠ 1) (other : Exceptional e v w P Q) (mem : Z ∈ plane e w) :
    ‖Z-X‖ = ‖Z-P‖ := by
  obtain ⟨rat,coord⟩ := s.equal out other
  have t : ratio P Q = ratio X Y := (Odd.strictMono_pow (by decide : Odd 3)).injective rat
  have height := other.height
  rw [rat,coord] at height
  have a : ⟪X,e⟫ = ⟪P,e⟫ := add_right_cancel (mul_left_cancel₀ nk (s.height.trans height.symm))
  have sq := other.ratio_sq
  rw [t] at sq
  have neq : (ratio X Y)^2 - 1 ≠ 0 := by
    intro bad
    have eq : ratio X Y = 1 :=
      (sq_eq_sq₀ s.pos.le zero_le_one).mp ((sub_eq_zero.mp bad).trans (one_pow _).symm)
    exact nt (by rw [r,eq,one_pow])
  have d : ‖Y‖^2 = ‖Q‖^2 := by
    apply mul_left_cancel₀ neq
    linear_combination s.distance - other.distance - s.ratio_sq + sq + 2*a
  have dx : ‖X‖^2 = ‖P‖^2 := by rw [s.ratio_sq,sq,d]
  have dy := other.right_dot
  rw [rat,coord,← d] at dy
  have b : ⟪X,w⟫ = ⟪P,w⟫ := by
    have nz := s.ne
    have pos := s.rp
    have eq := mul_left_cancel₀ (by positivity : 3*‖e‖^2*r X Y ≠ 0)
      (s.right_dot.trans dy.symm)
    rw [show X = e+Y by rw [← s.offset]; abel,
      show P = e+Q by rw [← other.offset]; abel,inner_add_left,inner_add_left,eq]
  have same : ⟪Z,X⟫ = ⟪Z,P⟫ := by
    obtain ⟨α,β,rfl⟩ := Submodule.mem_span_pair.mp mem
    rw [real_inner_comm,real_inner_comm P,inner_add_right,inner_add_right]
    simp only [real_inner_smul_right,a,b]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,dx,same]

end Exceptional

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
