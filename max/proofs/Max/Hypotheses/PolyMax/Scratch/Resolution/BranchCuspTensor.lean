import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspKernel

/-! # Operator norms for iterated spatial derivatives

These scoped instances are the usual continuous linear map structures.
Naming the target spaces and fixing the existing instances explicitly
avoids expensive instance search on the deeply nested map types.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspTensor

set_option autoImplicit false
noncomputable section

abbrev Bilinear := Space →L[ℝ] Space →L[ℝ] Space
abbrev Trilinear := Space →L[ℝ] Bilinear

private theorem complete {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : CompleteSpace (Space →L[ℝ] E) := inferInstance

scoped instance triNorm : NormedAddCommGroup Trilinear :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Space) (F := Bilinear) (σ₁₂ := RingHom.id ℝ)

scoped instance triSpace : NormedSpace ℝ Trilinear :=
  ContinuousLinearMap.toNormedSpace (E := Space) (F := Bilinear) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

scoped instance triComplete : CompleteSpace Trilinear := complete (E := Bilinear)

abbrev Quadrilinear := Space →L[ℝ] Trilinear

scoped instance quadNorm : NormedAddCommGroup Quadrilinear :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Space) (F := Trilinear) (σ₁₂ := RingHom.id ℝ)

scoped instance quadSpace : NormedSpace ℝ Quadrilinear :=
  ContinuousLinearMap.toNormedSpace (E := Space) (F := Trilinear) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspTensor
