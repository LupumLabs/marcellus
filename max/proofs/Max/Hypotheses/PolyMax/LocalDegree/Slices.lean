import Max.Hypotheses.PolyMax.LocalDegree.Form
import Max.Hypotheses.PolyMax.LocalDegree.Integral

/-! # The integral of a closed form is constant on parallel slices -/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set
open MeasureTheory

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {L : Set E}
  {n : ℕ} {ω : ℝ × E → (ℝ × E) [⋀^Fin n]→L[ℝ] ℝ}

/-- Spatial coordinate vectors on a time slice. -/
def spatial (e : Fin n → E) (i : Fin n) : ℝ × E := (0,e i)

/-- Only the spatial support must be bounded. No boundary regularity is required. -/
theorem slices (e : Fin n → E) (compact : IsCompact L)
    (outside : ∀ t x, x ∉ L → ω (t,x) = 0) (diff : Differentiable ℝ ω)
    (reg : ∀ v, ContDiff ℝ 1 (fun p => ω p v)) (closed : ∀ p, extDeriv ω p = 0)
    (a b : ℝ) :
    (∫ x, ω (a,x) (spatial e) ∂μ) = ∫ x, ω (b,x) (spatial e) ∂μ := by
  let v : Fin (n+1) → ℝ × E := Fin.cons (1,0) (spatial e)
  have van (w : Fin n → ℝ × E) (t : ℝ) (x : E) (hx : x ∉ L) : ω (t,x) w = 0 := by
    rw [outside t x hx]
    rfl
  let g := fun t => ∫ x, ω (t,x) (spatial e) ∂μ
  have h (t : ℝ) : HasDerivAt g 0 t := by
    obtain ⟨hg,D⟩ := time_deriv μ (reg (spatial e)) compact (van _) t
    let s := fun (i : Fin n) (x : E) =>
      (-1 : ℝ) ^ i.succ.val * fderiv ℝ (fun p => ω p (i.succ.removeNth v)) (t,x) (0,e i)
    have sp (i : Fin n) : Integrable (s i) μ ∧ ∫ x, s i x ∂μ = 0 := by
      obtain ⟨hi,he⟩ := space_deriv μ (reg (i.succ.removeNth v)) compact (van _) t (e i)
      refine ⟨hi.const_mul _, ?_⟩
      unfold s
      rw [integral_const_mul, he, mul_zero]
    have eq (x : E) : fderiv ℝ (fun p => ω p (spatial e)) (t,x) (1,0) +
        ∑ i, s i x = 0 := by
      have hx := extDeriv_apply (diff (t,x)) v
      rw [closed, Fin.sum_univ_succ] at hx
      have zero : (0 : (ℝ × E) [⋀^Fin (n+1)]→L[ℝ] ℝ) v = 0 := rfl
      rw [zero] at hx
      simpa only [v, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, pow_zero, one_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        s, spatial] using hx.symm
    have int := congrArg (fun f : E → ℝ => ∫ x, f x ∂μ) (funext eq)
    rw [integral_add hg (integrable_finsetSum _ fun i _ => (sp i).1),
      integral_finsetSum _ (fun i _ => (sp i).1), integral_zero] at int
    simp only [fun i => (sp i).2, Finset.sum_const_zero, add_zero] at int
    rwa [int] at D
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) a b

end
end Max.Hypotheses.PolyMax.LocalDegree
