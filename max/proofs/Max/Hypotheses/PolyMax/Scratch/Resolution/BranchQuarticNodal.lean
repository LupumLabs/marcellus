import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPeak
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticChoice

/-! # The tangent cubic has a nodal line

The first odd coefficient vanishes by stationarity. The second is
a homogeneous odd polynomial on the unit tangent circle. Its zero
is enough to start the three-line comparison, including when that
polynomial vanishes on the whole circle.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticNodal

open BranchQuarticTensor BranchQuarticLine BranchQuarticPeak BranchQuarticChoice
open HeightMomentFrame BranchBinarySlice Set
open BranchHarmonicCubic (unit)
open BranchHarmonicPeak (orthogonal)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {u : Fin n → Space} {b : Fin n → ℝ} {w : Space}

def middle (u : Fin n → Space) (b : Fin n → ℝ) (w : Space) :=
  form u b (basis 1) (basis 1) w w

def odd (u : Fin n → Space) (b : Fin n → ℝ) (w : Space) :=
  form u b (basis 1) w w w

structure Node (u : Fin n → Space) (b : Fin n → ℝ) (w : Space) : Prop where
  one : ‖w‖ = 1
  perp : ⟪basis 1,w⟫ = 0
  zero : odd u b w = 0

def ray (s t : ℝ) := s • basis 0 + t • basis 2

theorem along {s t : ℝ} (eq : s^2+t^2 = 1) :
    ‖ray s t‖ = 1 ∧ ⟪basis 1,ray s t⟫ = 0 := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [ray,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      orthogonal (by decide : (0:Fin 3) ≠ 2),norm_smul,norm_smul,unit,unit,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    linarith only [eq]
  rw [ray,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    orthogonal (by decide : (1:Fin 3) ≠ 0),orthogonal (by decide : (1:Fin 3) ≠ 2)]
  ring

theorem find (u : Fin n → Space) (b : Fin n → ℝ) : ∃ w, Node u b w := by
  let c (t : ℝ) := ray (Real.sin t) (Real.cos t)
  let F (t : ℝ) := odd u b (c t)
  have ct : Continuous F := (continuous_form u b (basis 1)).comp
    (show Continuous c by unfold c ray; fun_prop)
  have neg : F Real.pi = -F 0 := by
    simp only [F,c,ray,odd,triple,Real.sin_zero,Real.cos_zero,Real.sin_pi,Real.cos_pi]
    ring
  have ex : (0:ℝ) ∈ F '' univ := by
    rcases le_total (F 0) 0 with low|high
    · exact isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ _) ct.continuousOn
        (show (0:ℝ) ∈ Icc (F 0) (F Real.pi) from ⟨low,by linarith⟩)
    exact isPreconnected_univ.intermediate_value (mem_univ _) (mem_univ 0) ct.continuousOn
      (show (0:ℝ) ∈ Icc (F Real.pi) (F 0) from ⟨by linarith,high⟩)
  obtain ⟨t,_,zero⟩ := ex
  have h := along (Real.sin_sq_add_cos_sq t)
  exact ⟨c t,h.1,h.2,zero⟩

theorem Node.align (nd : Node u b w) :
    ∃ U : Frame, U (basis 1) = basis 1 ∧ U w = basis 2 := by
  refine ⟨Submodule.reflection (ℝ ∙ (w-basis 2))ᗮ,?_,
    Submodule.reflection_sub (nd.one.trans (unit 2).symm)⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,nd.perp,
    orthogonal (by decide : (1:Fin 3) ≠ 2),sub_zero]

theorem Node.bounds (nd : Node u b w) (peak : Peak u b) :
    Bounds (middle u b w) (quart u b w) := by
  refine ⟨(peak.bound w).trans_eq (by rw [nd.one,one_pow]),?_⟩
  have eq : ‖basis 1 + w‖^2 = 2 := by
    rw [norm_add_sq_real,unit,nd.one,nd.perp]
    norm_num
  have h := peak.bound ((1:ℝ) • basis 1 + (1:ℝ) • w)
  rw [line,peak.value,peak.stationary nd.one nd.perp,show form u b (basis 1) w w w = 0
    from nd.zero,one_smul,one_smul,
    show ‖basis 1+w‖^4 = 4 by linarith [congrArg (·^2) eq]] at h
  norm_num [middle] at h ⊢
  exact h

theorem transport (nd : Node u b w) (peak : Peak u b) :
    ∃ U : Frame, Peak (U ∘ u) b ∧ odd (U ∘ u) b (basis 2) = 0 ∧
      middle (U ∘ u) b (basis 2) = middle u b w ∧ quart (U ∘ u) b (basis 2) = quart u b w := by
  obtain ⟨U,fix,hit⟩ := nd.align
  refine ⟨U,peak.transport U fix,?_,?_,?_⟩
  · rw [odd,← fix,← hit,move]
    exact nd.zero
  · rw [middle,← fix,← hit,move]
    rfl
  rw [← hit,rotate]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticNodal
