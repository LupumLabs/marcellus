import Max.Hypotheses.PolyMax.Bidegree.Level
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of the bidegree filtration -/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

variable [Fintype α] [Fintype β]

private theorem smooth_linear {x : ι → Form α β} (hx : ∀ i, ContDiff ℝ 1 (x i))
    (f) (hf : f ∈ linear x) : ContDiff ℝ 1 f := by
  obtain ⟨c,hc,g,hg,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (show c ∈ Submodule.span ℝ {(1 : Form α β)} by rwa [← Submodule.one_eq_span])
  refine ContDiff.add ?_ ?_
  · change ContDiff ℝ 1 (fun _ : Point α β => a • (1 : ℝ))
    exact contDiff_const
  clear hf
  induction hg using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact hx i
  | zero => exact (contDiff_const (c := (0 : ℝ)))
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul _ _ _ h => exact contDiff_const.smul h

private theorem smooth_power {x : ι → Form α β} (hx : ∀ i, ContDiff ℝ 1 (x i))
    (n : ℕ) (f) (hf : f ∈ (linear x)^n) : ContDiff ℝ 1 f := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span] at hf
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    change ContDiff ℝ 1 (fun _ : Point α β => a • (1 : ℝ))
    exact contDiff_const
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ fun _ _ a b => a.add b
    exact fun _ ha _ hb => (ih _ ha).mul (smooth_linear hx _ hb)

theorem smooth {d : Degree} {f : Form α β} (hf : f ∈ level α β d) : ContDiff ℝ 1 f := by
  refine Submodule.mul_induction_on hf ?_ fun _ _ a b => a.add b
  intro g hg h hh
  exact (smooth_power (x := left) (fun i => (contDiff_apply ℝ ℝ i).comp contDiff_fst) _ g hg).mul
    (smooth_power (x := right) (fun i => (contDiff_apply ℝ ℝ i).comp contDiff_snd) _ h hh)

end
end Max.Hypotheses.PolyMax.Bidegree
