import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPeak

/-! # One zero of the tangent cubic

An explicit path in the tangent plane joins opposite vectors without
passing through the origin. The odd cubic vanishes somewhere along it.
Reflecting that direction onto coordinate 2 fixes the extremal axis.
This works also when the tangent cubic vanishes identically.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicNodal

open Electrostatics BranchBinarySlice BranchHarmonicCubic BranchHarmonicPeak
open HeightMomentFrame NormedSpace Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x w : Space} {A : ℝ}

structure Node (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) : Prop where
  one : ‖w‖ = 1
  perp : ⟪basis 1,w⟫ = 0
  zero : cubic p q x w = 0

private def path (t : ℝ) := (1-2*t) • basis 0 + (t*(1-t)) • basis 2

private theorem tangent (t : ℝ) : ⟪basis 1,path t⟫ = 0 := by
  simp only [path,inner_add_right,real_inner_smul_right,
    orthogonal (by decide : (1:Fin 3) ≠ 0),orthogonal (by decide : (1:Fin 3) ≠ 2)]
  ring

private theorem away (t : ℝ) : path t ≠ 0 := by
  intro bad
  have a := congrArg (fun v : Space => ⟪basis 0,v⟫) bad
  have b := congrArg (fun v : Space => ⟪basis 2,v⟫) bad
  simp only [path,inner_add_right,real_inner_smul_right,inner_zero_right,
    orthogonal (by decide : (0:Fin 3) ≠ 2),orthogonal (by decide : (2:Fin 3) ≠ 0),
    real_inner_self_eq_norm_sq,unit] at a b
  have eq : t = 1/2 := by linarith only [a]
  rw [eq] at b
  norm_num at b

theorem find (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    ∃ w, Node p q x w := by
  let F (t : ℝ) := cubic p q x (path t)
  have ct : Continuous F := (BranchHarmonicCubic.continuity p q x).comp
    (show Continuous path by unfold path; fun_prop)
  have neg : F 1 = -F 0 := by
    have a : path 1 = (-1:ℝ) • basis 0 := by norm_num [path]
    have b : path 0 = basis 0 := by norm_num [path]
    unfold F
    rw [a,b,BranchHarmonicCubic.scale]
    ring
  have ex : (0:ℝ) ∈ F '' univ := by
    rcases le_total (F 0) 0 with low|high
    · exact isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1) ct.continuousOn
        (show (0:ℝ) ∈ Icc (F 0) (F 1) from ⟨low,by linarith⟩)
    exact isPreconnected_univ.intermediate_value (mem_univ 1) (mem_univ 0) ct.continuousOn
      (show (0:ℝ) ∈ Icc (F 1) (F 0) from ⟨by linarith,high⟩)
  obtain ⟨t,_,hit⟩ := ex
  refine ⟨NormedSpace.normalize (path t),norm_normalize (away t),?_,?_⟩
  · rw [NormedSpace.normalize,real_inner_smul_right,tangent,mul_zero]
  change cubic p q x (path t) = 0 at hit
  rw [NormedSpace.normalize,BranchHarmonicCubic.scale,hit,mul_zero]

theorem align (node : Node p q x w) :
    ∃ U : Frame, U (basis 1) = basis 1 ∧ U w = basis 2 := by
  refine ⟨Submodule.reflection (ℝ ∙ (w-basis 2))ᗮ,?_,
    Submodule.reflection_sub (node.one.trans (unit 2).symm)⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,node.perp,
    orthogonal (by decide : (1:Fin 3) ≠ 2),sub_zero]

theorem aligned (off : ∀ i, x ≠ p i) (top : Top p q x A) :
    ∃ U : Frame, Top (U ∘ p) q (U x) A ∧ cubic (U ∘ p) q (U x) (basis 2) = 0 := by
  obtain ⟨w,node⟩ := find p q x
  obtain ⟨U,fix,hit⟩ := align node
  exact ⟨U,top.transport off U fix,by rw [← hit,move U off,node.zero]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicNodal
