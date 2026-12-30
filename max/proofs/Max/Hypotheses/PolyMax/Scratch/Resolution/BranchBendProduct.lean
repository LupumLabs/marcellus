import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCorrected

/-! # The first surviving term of the transverse bilinear correction

For a horizontal field U vanishing through d, the order 2d+1
derivative of ⟪U′, B U⟫ receives a single contribution. No other
derivatives of U enter that term.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendProduct

open BranchBendOrder Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {d k : ℕ} {f g : ℝ → Space} (B : Space →L[ℝ] Space)

theorem compose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space →L[ℝ] E) (h : AnalyticAt ℝ f 0) (k : ℕ) :
    iteratedDeriv k (A ∘ f) 0 = A (iteratedDeriv k f 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_left (h.contDiffAt (n := k)) le_rfl]
  rfl

private def coord (i : Fin 3) := innerSL ℝ (EuclideanSpace.single i 1 : Space)

private theorem eval (i : Fin 3) (v : Space) : coord i v = v i := by
  simp [coord,EuclideanSpace.inner_single_left]

private theorem inner (v w : Space) :
    ⟪v,w⟫ = ∑ i, coord i v * coord i w := by
  simp [eval,PiLp.inner_apply,mul_comm]

theorem product (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (k : ℕ) :
    iteratedDeriv k (fun t => ⟪f t,g t⟫) 0 =
      ∑ j ∈ range (k+1), (k.choose j:ℝ) *
        ⟪iteratedDeriv j f 0,iteratedDeriv (k-j) g 0⟫ := by
  have a (i) : ContDiffAt ℝ k (coord i ∘ f) 0 :=
    (coord i).contDiff.contDiffAt.comp 0 hf.contDiffAt
  have b (i) : ContDiffAt ℝ k (coord i ∘ g) 0 :=
    (coord i).contDiff.contDiffAt.comp 0 hg.contDiffAt
  have s (i) (_ : i ∈ univ) : ContDiffAt ℝ k (fun t => coord i (f t)*coord i (g t)) 0 :=
    (a i).mul (b i)
  simp_rw [inner]
  rw [iteratedDeriv_fun_sum s]
  have aux (i : Fin 3) :
      iteratedDeriv k (fun t => coord i (f t)*coord i (g t)) 0 =
        ∑ j ∈ range (k+1), (k.choose j:ℝ) * coord i (iteratedDeriv j f 0) *
          coord i (iteratedDeriv (k-j) g 0) := by
    have h := iteratedDeriv_fun_mul (a i) (b i)
    simp_rw [compose _ hf,compose _ hg] at h
    exact h
  simp_rw [aux,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc ..

theorem leading (an : AnalyticAt ℝ f 0) (low : Quiet f (d+1)) :
    iteratedDeriv (2*d+1) (fun t => ⟪deriv f t,B (f t)⟫) 0 =
      ((2*d+1).choose d:ℝ) * ⟪iteratedDeriv (d+1) f 0,B (iteratedDeriv (d+1) f 0)⟫ := by
  have g : AnalyticAt ℝ (B ∘ f) 0 :=
    (B.contDiff.contDiffAt.comp 0 an.contDiffAt).analyticAt
  change iteratedDeriv (2*d+1) (fun t => ⟪deriv f t,(B ∘ f) t⟫) 0 = _
  rw [product an.deriv g,sum_eq_single d]
  · rw [← iteratedDeriv_succ',show 2*d+1-d = d+1 by omega,compose _ an]
  · intro j _ jne
    rcases lt_or_gt_of_ne jne with l|l
    · rw [← iteratedDeriv_succ',low (j+1) (by omega),inner_zero_left,mul_zero]
    rw [compose _ an,low (2*d+1-j) (by omega),map_zero,inner_zero_right,mul_zero]
  · intro bad
    exact (bad (mem_range.mpr (by omega))).elim

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendProduct
