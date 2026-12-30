import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Site

/-! # The plane determined by an exceptional site -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

open Submodule Set

def plane (e w : Space) := Submodule.span ℝ ({e,w} : Set Space)

variable {e v w X Y P Q : Space}

theorem first_mem (e w : Space) : e ∈ plane e w := Submodule.subset_span (by simp)

theorem last_mem (e w : Space) : w ∈ plane e w := Submodule.subset_span (by simp)

theorem dimension (ne : e ≠ 0) (out : w ∉ ℝ ∙ e) : Module.finrank ℝ (plane e w) = 2 := by
  classical
  have sub : ℝ ∙ e < plane e w := lt_of_le_not_ge
    (Submodule.span_le.mpr (singleton_subset_iff.mpr (first_mem _ _)))
    (fun h => out (h (last_mem _ _)))
  have lo := Submodule.finrank_lt_finrank_of_lt sub
  rw [finrank_span_singleton ne] at lo
  have diff : e ≠ w := fun h => out (h ▸ Submodule.mem_span_singleton_self e)
  have hi : Module.finrank ℝ (plane e w) ≤ 2 := by
    have le := finrank_span_le_card (R := ℝ) ({e,w} : Set Space)
    convert! le using 1
    simp [diff]
  omega

structure Exceptional (e v w X Y : Space) : Prop extends Site e v w X Y where
  zero : h e v w X Y = 0

namespace Exceptional

variable (s : Exceptional e v w X Y)
include s

theorem formula : ‖e‖^2 • v = (‖e‖^2 * r X Y) • w + k e w X Y • e := by
  have g := s.left
  rw [s.zero,zero_smul] at g
  linear_combination (norm := module) -g

theorem mem {V : Submodule ℝ Space} (he : e ∈ V) (hw : w ∈ V) : v ∈ V := by
  apply (V.smul_mem_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr s.ne))).mp
  rw [s.formula]
  exact V.add_mem (V.smul_mem _ hw) (V.smul_mem _ he)

theorem common (out : w ∉ ℝ ∙ e) (other : Site e v w P Q)
    (m : h e v w P Q • P ∈ ℝ ∙ e) : r P Q = r X Y := by
  let L := ℝ ∙ e
  have he : e ∈ L := Submodule.mem_span_singleton_self _
  have sum : (‖e‖^2 * (r X Y - r P Q)) • w ∈ L := by
    rw [other.left,s.formula] at m
    have eq : (‖e‖^2 * (r X Y - r P Q)) • w =
        (‖e‖^2 * r X Y) • w + k e w X Y • e - (‖e‖^2 * r P Q) • w - k e w P Q • e +
          (k e w P Q - k e w X Y) • e := by module
    rw [eq]
    exact L.add_mem m (L.smul_mem _ he)
  by_contra ne
  exact out ((L.smul_mem_iff (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr s.ne))
    (sub_ne_zero.mpr (Ne.symm ne)))).mp sum)

theorem outside (other : Site e v w P Q) (out : P ∉ plane e w) :
    Exceptional e v w P Q := by
  refine ⟨other,?_⟩
  by_contra nz
  let V := plane e w
  have he := first_mem e w
  have hw := last_mem e w
  apply out
  apply (V.smul_mem_iff nz).mp
  rw [other.left]
  exact V.sub_mem (V.sub_mem (V.smul_mem _ (s.mem he hw)) (V.smul_mem _ hw)) (V.smul_mem _ he)

theorem equal (out : w ∉ ℝ ∙ e) (other : Exceptional e v w P Q) :
    r P Q = r X Y ∧ k e w P Q = k e w X Y := by
  have ratio := s.common out other.toSite (by rw [other.zero,zero_smul]; exact zero_mem _)
  have g := other.formula
  rw [s.formula,ratio,add_right_inj] at g
  exact ⟨ratio,(smul_left_injective ℝ s.ne g).symm⟩

theorem inside (out : w ∉ ℝ ∙ e) (other : Site e v w P Q) (diff : r P Q ≠ r X Y) :
    P ∈ plane e w := by
  by_contra bad
  exact diff (s.equal out (s.outside other bad)).1

theorem off_axis (out : w ∉ ℝ ∙ e) (other : Site e v w P Q) (diff : r P Q ≠ r X Y) :
    Q ∉ ℝ ∙ e := by
  intro bad
  apply diff
  apply s.common out other
  apply Submodule.smul_mem
  rw [show P = Q+e by rw [← other.offset]; abel]
  exact Submodule.add_mem _ bad (Submodule.mem_span_singleton_self e)

end Exceptional

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
